import os
import math
import re
import tkinter as tk
from tkinter import ttk, messagebox, filedialog
import tkinter.font as tkfont

import matplotlib
matplotlib.use("TkAgg")
from matplotlib.figure import Figure
from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg
from matplotlib.ticker import FuncFormatter, MaxNLocator
from mpl_toolkits.mplot3d import Axes3D

import pandas as pd
import numpy as np
nan = float('nan')  # utilisé pour les tables préchargées

from dataclasses import dataclass
from typing import List, Optional


def enable_canvas_mousewheel(canvas: tk.Canvas):

    def _y_scroll(units: int):
        try:
            canvas.yview_scroll(units, "units")
        except Exception:
            pass

    def _x_scroll(units: int):
        try:
            canvas.xview_scroll(units, "units")
        except Exception:
            pass

    def _on_mousewheel(event):
        is_shift = bool(event.state & 0x0001)

        # Windows / macOS : event.delta (sur macOS souvent petit)
        if hasattr(event, "delta") and event.delta:
            delta = int(event.delta)
            # Normalisation : Windows en pas de 120, macOS peut être 1..50
            if abs(delta) >= 120:
                units = -int(delta / 120)
            else:
                units = -1 if delta > 0 else 1
            (_x_scroll if is_shift else _y_scroll)(units)
            return "break"
        return None

    def _on_linux_up(event):
        _y_scroll(-1)
        return "break"

    def _on_linux_down(event):
        _y_scroll(1)
        return "break"

    def _bind(_evt=None):
        canvas.bind_all("<MouseWheel>", _on_mousewheel)
        canvas.bind_all("<Shift-MouseWheel>", _on_mousewheel)
        canvas.bind_all("<Button-4>", _on_linux_up)
        canvas.bind_all("<Button-5>", _on_linux_down)

    def _unbind(_evt=None):
        canvas.unbind_all("<MouseWheel>")
        canvas.unbind_all("<Shift-MouseWheel>")
        canvas.unbind_all("<Button-4>")
        canvas.unbind_all("<Button-5>")

    canvas.bind("<Enter>", _bind)
    canvas.bind("<Leave>", _unbind)

def fmt_eur(x):
    if x is None:
        return "—"
    try:
        return f"{x:,.2f} €".replace(",", " ").replace(".", ",")
    except Exception:
        return "—"


def fmt_num(x, nd=4):
    """Format numérique (sans symbole monétaire), style français."""
    if x is None:
        return "—"
    try:
        return f"{float(x):,.{int(nd)}f}".replace(",", " ").replace(".", ",")
    except Exception:
        return "—"


_SUBSCRIPT_MAP = {
    "0":"₀","1":"₁","2":"₂","3":"₃","4":"₄","5":"₅","6":"₆","7":"₇","8":"₈","9":"₉",
    "+":"₊","-":"₋","=":"₌","(":"₍",")":"₎",
    "a":"ₐ","e":"ₑ","h":"ₕ","i":"ᵢ","j":"ⱼ","k":"ₖ","l":"ₗ","m":"ₘ","n":"ₙ","o":"ₒ","p":"ₚ","r":"ᵣ","s":"ₛ","t":"ₜ","u":"ᵤ","v":"ᵥ","x":"ₓ",
}

def _sub(s: str) -> str:
    """Convertit une petite expression en indices Unicode quand c'est
    possible."""
    s = str(s)
    return "".join(_SUBSCRIPT_MAP.get(ch, ch)
    for ch in s)
def _l(age) -> str:
    return f"l{_sub(age)}"

def _p(age) -> str:
    return f"p{_sub(age)}"

def _q(age) -> str:
    return f"q{_sub(age)}"

def _np(n, age) -> str:
    return f"{_sub(n)}p{_sub(age)}"

def _nq(n, age) -> str:
    return f"{_sub(n)}q{_sub(age)}"

def _mbar_q(m, age) -> str:
    return f"{_sub(m)}|q{_sub(age)}"

def _mbar_nq(m, n, age) -> str:
    return f"{_sub(m)}|{_sub(n)}q{_sub(age)}"


FORMULAE = [
    ("px", f"{_p('x')} = {_l('x+1')} / {_l('x')}", ("x",)),
    ("qx", f"{_q('x')} = ({_l('x')} − {_l('x+1')}) / {_l('x')}", ("x",)),
    ("npx_lx", f"{_np('n','x')} = {_l('x+n')} / {_l('x')}", ("x","n")),
    ("nqx", f"{_nq('n','x')} = 1 − {_np('n','x')}", ("x","n")),
    ("npx_prod", f"{_np('n','x')} = ∏ₖ₌₀…ₙ₋₁ {_p('x+k')}", ("x","n")),
    ("mnp_relation", f"{_np('m+n','x')} = {_np('m','x')} · {_np('n','x+m')}", ("x","m","n")),
    ("mbar_q", f"{_mbar_q('m','x')} = {_np('m','x')} · {_q('x+m')}", ("x","m")),
    ("mbar_nq", f"{_mbar_nq('m','n','x')} = {_np('m','x')} · {_nq('n','x+m')}", ("x","m","n")),
    ("mbar_q_diff", f"{_mbar_q('m','x')} = {_np('m','x')} − {_np('m+1','x')}", ("x","m")),
    ("mbar_nq_diff", f"{_mbar_nq('m','n','x')} = {_np('m','x')} − {_np('m+n','x')}", ("x","m","n")),
]

class MortalityTable:

    def __init__(self, ages, lx, qx, name=""):
        self.name = name
        self.ages = list(map(int, ages))
        self.lx = [float(v) for v in lx]
        self.qx = [float('nan') if (v is None or (isinstance(v, float) and math.isnan(v))) else float(v) for v in qx]


        self._fill_qx_from_lx_if_needed()
        self._build_maps()

    # ==============================================================================

    # Sous-module : Cartes / visualisations (Portefeuille)

    # ==============================================================================

    def _build_maps(self):
        self._age_to_idx = {age: i for i, age in enumerate(self.ages)}
        self.alpha = self.ages[0] if self.ages else None
        self.omega = self.ages[-1] if self.ages else None

    def _assert_age_in_table(self, x, label="Âge"):
        """Vérifie que l'âge x existe dans la table.

        On lève une erreur explicite au lieu de retourner silencieusement 0
        quand x est au-delà de l'âge terminal (omega).
        """
        x = int(x)
        if x not in self._age_to_idx:
            if self.alpha is not None and self.omega is not None:
                raise ValueError(f"{label} {x} hors table ({self.alpha}–{self.omega}).")
            raise ValueError(f"{label} {x} hors table.")
        return x

    def _fill_qx_from_lx_if_needed(self):
        for i in range(len(self.qx)):
            if self.qx[i] is None or (isinstance(self.qx[i], float) and math.isnan(self.qx[i])):
                if i < len(self.lx) - 1 and self.lx[i] > 0:
                    self.qx[i] = max(0.0, min(1.0, (self.lx[i] - self.lx[i + 1]) / self.lx[i]))
                else:
                    self.qx[i] = 1.0

        self.qx = [max(0.0, min(1.0, float(v))) for v in self.qx]

    @staticmethod
    def _read_sheet_guess_header(path, sheet_name):
        df = pd.read_excel(path, sheet_name=sheet_name, header=None)
        header_row = None
        for r in range(min(30, len(df))):
            row = df.iloc[r].astype(str).str.lower().tolist()
            if any("age" in c for c in row) and any(c.strip() == "lx" for c in row):
                header_row = r
                break
        if header_row is None:
            header_row = 1
        df2 = pd.read_excel(path, sheet_name=sheet_name, header=header_row)
        return df2

    @staticmethod
    def load_from_excel(path, sheet_name):
        df = MortalityTable._read_sheet_guess_header(path, sheet_name)
        cols = {str(c).strip().lower(): c for c in df.columns}
        age_col = None
        for k in cols:
            if k.startswith("age"):
                age_col = cols[k]
                break
        lx_col = cols.get("lx")
        qx_col = cols.get("qx")
        if age_col is None or lx_col is None:
            raise ValueError(f"Colonnes introuvables dans {sheet_name}. Attendu: age, lx, (qx). Colonnes: {list(df.columns)}")

        ages = df[age_col].dropna()
        lx = df[lx_col].dropna()
        n = min(len(ages), len(lx))
        ages = ages.iloc[:n].astype(int).tolist()
        lx = lx.iloc[:n].astype(float).tolist()

        if qx_col is not None:
            qx_series = df[qx_col].iloc[:n]
            qx = [None if pd.isna(v) else float(v) for v in qx_series.tolist()]
        else:
            qx = [None] * n

        return MortalityTable(ages, lx, qx, name=sheet_name)

    def lx_at(self, x):
        x = self._assert_age_in_table(x)
        i = self._age_to_idx[x]
        return self.lx[i]

    def qx_at(self, x):
        x = self._assert_age_in_table(x)
        i = self._age_to_idx[x]
        return self.qx[i]

    def px_at(self, x):
        return 1.0 - self.qx_at(x)

    def npx(self, x, n):
        x = self._assert_age_in_table(x)
        n = int(n)
        if n < 0:
            raise ValueError("n doit être >= 0")
        if n == 0:
            return 1.0
        # Si l'horizon dépasse omega, la probabilité de survivre jusqu'à x+n est nulle.
        if self.omega is not None and x + n > self.omega:
            return 0.0
        return self.lx_at(x + n) / self.lx_at(x)

    def nqx(self, x, n):
        x = int(x); n = int(n)
        return 1.0 - self.npx(x, n)

    def m_deferred_q(self, x, m):
        x = self._assert_age_in_table(x)
        m = int(m)
        if self.omega is not None and x + m > self.omega:
            return 0.0
        return self.npx(x, m) * self.qx_at(x + m)

    def m_deferred_n_q(self, x, m, n):
        x = int(x); m = int(m); n = int(n)
        if n < 0 or m < 0:
            raise ValueError("m,n >= 0")
        return self.npx(x, m) * self.nqx(x + m, n)

    def term_single_premium(self, x, n, i, capital=1.0):
        x = self._assert_age_in_table(x)
        n = int(n)
        if n <= 0:
            return 0.0
        v = 1.0 / (1.0 + float(i))
        pv = 0.0
        for t in range(n):
            if self.omega is not None and x + t > self.omega:
                break
            tp = self.npx(x, t)
            q = self.qx_at(x + t)
            pv += (v ** (t + 1)) * tp * q
        return float(capital) * pv


# ------------------------------
# Tarification & Provisionnement
# ------------------------------



# --- Tables de mortalité intégrées (fallback) ---
# Permet d'avoir une table "préchargée" même si le fichier Excel n'est pas à côté du .py.
# L'utilisateur peut toujours charger un autre fichier via le bouton "Charger".
_EMBEDDED_TH00_02 = {
    "name": "TH00-02 (intégrée)",
    "ages": [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110],
    "lx": [100000.0, 99511.0, 99473.0, 99446.0, 99424.0, 99406.0, 99390.0, 99376.0, 99363.0, 99350.0, 99338.0, 99325.0, 99312.0, 99296.0, 99276.0, 99250.0, 99213.0, 99163.0, 99097.0, 99015.0, 98921.0, 98820.0, 98716.0, 98612.0, 98509.0, 98406.0, 98303.0, 98198.0, 98091.0, 97982.0, 97870.0, 97756.0, 97639.0, 97517.0, 97388.0, 97249.0, 97100.0, 96939.0, 96765.0, 96576.0, 96369.0, 96141.0, 95887.0, 95606.0, 95295.0, 94952.0, 94575.0, 94164.0, 93720.0, 93244.0, 92736.0, 92196.0, 91621.0, 91009.0, 90358.0, 89665.0, 88929.0, 88151.0, 87329.0, 86460.0, 85538.0, 84558.0, 83514.0, 82399.0, 81206.0, 79926.0, 78552.0, 77078.0, 75501.0, 73816.0, 72019.0, 70105.0, 68070.0, 65914.0, 63637.0, 61239.0, 58718.0, 56072.0, 53303.0, 50411.0, 47390.0, 44234.0, 40946.0, 37546.0, 34072.0, 30575.0, 27104.0, 23707.0, 20435.0, 17338.0, 14464.0, 11852.0, 9526.0, 7498.0, 5769.0, 4331.0, 3166.0, 2249.0, 1549.0, 1032.0, 663.0, 410.0, 244.0, 139.0, 75.0, 39.0, 19.0, 9.0, 4.0, 2.0, 1.0],
    "qx": [0.00489, 0.0003818673312498116, 0.00027143043841042295, 0.0002212255897673109, 0.00018104280656581912, 0.00016095607910991287, 0.00014085924137237146, 0.0001308162936725165, 0.00013083340881414612, 0.00012078510317060895, 0.00013086633513861764, 0.00013088346337780015, 0.00016110842597067828, 0.0002014179825974863, 0.0002618961279664773, 0.00037279596977329973, 0.0005039662141050064, 0.0006655708278289281, 0.0008274720728175424, 0.0009493511084179164, 0.0010210167709586437, 0.0010524185387573365, 0.0010535272904088496, 0.0010444976270636433, 0.001045589743069161, 0.0010466841452756947, 0.0010681260999155671, 0.0010896352267866962, 0.0011112130572631536, 0.0011430670939560328, 0.0011648104628588945, 0.0011968574818936946, 0.0012495007118057335, 0.0013228462729575356, 0.001427280568447858, 0.0015321494308424765, 0.0016580844490216272, 0.0017949432117104571, 0.0019531855526275, 0.002143389662027833, 0.0023659060486255954, 0.0026419529649161127, 0.0029305328146672647, 0.003252933916281405, 0.003599349388740228, 0.003970427163198248, 0.004345757335448057, 0.004715177774945839, 0.0050789586000853605, 0.00544807172579469, 0.005822981366459627, 0.006236713089504967, 0.006679691337138865, 0.007153138700568076, 0.007669492463312601, 0.008208331009870073, 0.008748552215812614, 0.009324908395820808, 0.009950875425116513, 0.010663890816562572, 0.011456896350160162, 0.012346555027318526, 0.013351054912948726, 0.01447833104770689, 0.01576238208999335, 0.01719090158396517, 0.01876463998370506, 0.02045979397493448, 0.022317585197547053, 0.024344315595534842, 0.02657632013774143, 0.029027886741316598, 0.03167327750844719, 0.0345450131990169, 0.03768248031805396, 0.04116657685461879, 0.04506284273987533, 0.04938293622485376, 0.05425585801924845, 0.05992739679831783, 0.06659632833931209, 0.07433196183930912, 0.08303619401162507, 0.09252650082565386, 0.10263559521014323, 0.11352412101390025, 0.12533205430932703, 0.13801830682920657, 0.15155370687545877, 0.16576306379051794, 0.18058628318584072, 0.19625379682753966, 0.21289103506193577, 0.23059482528674313, 0.24926330386548795, 0.26899099515123526, 0.2896399241945673, 0.31124944419742107, 0.3337637185280826, 0.35755813953488375, 0.3815987933634992, 0.40487804878048783, 0.430327868852459, 0.460431654676259, 0.48, 0.5128205128205128, 0.5263157894736842, 0.5555555555555556, 0.5, 0.5, 1.0],
}

_EMBEDDED_TF00_02 = {
    "name": "TF00-02 (intégrée)",
    "ages": [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112],
    "lx": [100000.0, 100000.0, 100000.0, 100000.0, 100000.0, 100000.0, 100000.0, 100000.0, 100000.0, 100000.0, 100000.0, 100000.0, 100000.0, 100000.0, 100000.0, 100000.0, 100000.0, 99987.94345480303, 99976.8916217058, 99966.84450070832, 99956.79737971084, 99946.75025871336, 99935.69842561614, 99924.64659251891, 99912.59004732194, 99899.52879002522, 99883.45339642925, 99863.35915443429, 99839.24606404034, 99810.10941314766, 99776.95391385598, 99741.7889903648, 99706.62406687363, 99672.4638554822, 99637.262739119, 99602.0616227558, 99562.80858715266, 99520.53608727234, 99474.23763502247, 99422.90674231066, 99365.53692104452, 99302.12817122405, 99232.68049284925, 99157.19388592012, 99073.65537425189, 98981.05846975216, 98879.40317242093, 98766.67650607343, 98642.87847070965, 98507.00257823722, 98358.04234056374, 98195.9977576892, 98004.4194199854, 97798.72478371394, 97579.92215591538, 97348.01153658972, 97104.0012327775, 96846.88293743819, 96573.63172945012, 96282.23099473222, 95970.66411920339, 95638.93110286363, 95264.47575839046, 94869.7795844863, 94452.81849820806, 94010.5563751411, 93537.93300792766, 93029.88818921, 92482.37375310193, 91837.62400822365, 91136.85335344283, 90372.93185477189, 89538.72957822321, 88625.07946581276, 87620.77733556001, 86517.67469147914, 85305.5859135879, 83972.28825790752, 82501.48473246639, 80663.43120117331, 78624.84384764193, 76364.94196490453, 73862.94484599344, 71093.91564254739, 68033.95654155355, 64662.28683604419, 60970.59424323226, 56968.23008125321, 52685.32637521021, 48171.75682182574, 43502.33196618351, 38775.76016638011, 33634.170688786915, 28741.86323779578, 24153.183658068767, 19508.78143864653, 15400.161585067572, 11857.408133916677, 8887.683951047367, 6469.500438899084, 4562.745548692113, 3110.116353598297, 2042.8493414238467, 1289.3158536335638, 779.3198048629541, 449.82797560104336, 246.40258536108107, 127.49901219265242, 63.03321951097423, 28.651463414079196, 12.893158536335637, 5.730292682815838, 1.4325731707039595],
    "qx": [nan, nan, nan, nan, nan, nan, nan, nan, nan, nan, nan, nan, nan, nan, nan, nan, 0.00012056545196974185, 0.00011053165727147926, 0.00010049443260843664, 0.00010050453275443037, 0.00010051463493084907, 0.0001105772130521356, 0.00011058944172439447, 0.00012065637065637444, 0.00013072684123728337, 0.00016091560981988014, 0.00020117688477594556, 0.00024146083807033303, 0.00029183564621469954, 0.00033218578244852164, 0.0003524353281173015, 0.0003525595825694653, 0.00034260724110481833, 0.0003531679162084008, 0.00035329268785078073, 0.00039409862570737486, 0.0004245812314877951, 0.0004652150608320001, 0.0005160219764653185, 0.0005770282035188754, 0.0006381362370220945, 0.0006993574020392507, 0.0007607030925116518, 0.0008424856371423814, 0.0009346269111596507, 0.0010270176830073606, 0.0011400419372569932, 0.001253439315194234, 0.0013774526309344307, 0.0015121791727971327, 0.0016474970324588762, 0.0019509790834504855, 0.002098830210808898, 0.0022372748548864425, 0.0023766223030502872, 0.0025065771756468077, 0.002647865093869315, 0.0028214765380170843, 0.0030173943911962963, 0.00323597482432539, 0.003456608531204046, 0.003915302483571566, 0.004143162188864458, 0.004395088595171849, 0.004682360252440234, 0.005027343581793913, 0.005431430889910654, 0.005885360573523486, 0.0069715959778406545, 0.007630539905061878, 0.00838213599177421, 0.009230665193967907, 0.010203965554506415, 0.011332030801057385, 0.012589509904212875, 0.014009724396934337, 0.015629664123413548, 0.017515344120715134, 0.02227903579254924, 0.025272757719011274, 0.028742847325924102, 0.032763687819745244, 0.0374887463425613, 0.04304108267687761, 0.04955863037966955, 0.057091896582199125, 0.06564417177914111, 0.07518056467498364, 0.08567033487161275, 0.09693283292351493, 0.10865099837584791, 0.13259803174796628, 0.1454564614141698, 0.15965143045050967, 0.1922894424673784, 0.21060361286532528, 0.23004651162790707, 0.25045306270387824, 0.27208252740167627, 0.29472984942426933, 0.31836734693877555, 0.3431598341777983, 0.36886395511921455, 0.39555555555555555, 0.4227941176470588, 0.45222929936305734, 0.4825581395348837, 0.5056179775280898, 0.5454545454545454, 0.55, 0.5555555555555556, 0.7500000000000001, 1.0],
}

def _embedded_tables():
    """Construit les tables intégrées (H/F)."""
    th = MortalityTable(_EMBEDDED_TH00_02["ages"], _EMBEDDED_TH00_02["lx"], _EMBEDDED_TH00_02["qx"], name=_EMBEDDED_TH00_02["name"])
    tf = MortalityTable(_EMBEDDED_TF00_02["ages"], _EMBEDDED_TF00_02["lx"], _EMBEDDED_TF00_02["qx"], name=_EMBEDDED_TF00_02["name"])
    return th, tf

@dataclass
class PolicyInput:
    product: str
    sex: str
    age: int
    prem_years: int
    term_years: int
    interest: float  # decimal (e.g. 0.02)
    capital: float
    issue_year: int


def _v(i: float) -> float:
    return 1.0 / (1.0 + float(i))



def _excel_pv_financial_due(i: float, nper: int) -> float:
    """Réplique Excel: PV(rate, nper, pmt=1, fv=0, type=1).
    Excel retourne un PV négatif si pmt>0.
    """
    nper = max(0, int(nper))
    if nper == 0:
        return 0.0
    v = 1.0 / (1.0 + float(i))
    s = 0.0
    for k in range(nper):
        s += v ** k
    return -s  # convention Excel


def _premium_adjusted_excel_back(p0: float, remaining_old_res: float, i: float, m_remaining: int) -> float:
    """Logique Equilibrium_Back_ATDD:
    Spread = RemainingOldRes / PV(i, m_remaining, 1,,1)
    P1 = P0 + Spread
    """
    pv = _excel_pv_financial_due(i, m_remaining)
    if abs(pv) < 1e-15:
        return float(p0)
    spread = float(remaining_old_res) / pv
    return float(p0) + spread


def annuity_due(table: MortalityTable, x: int, m: int, i: float) -> float:
    """Ânuité-due temporaire: sum_{t=0}^{m-1} v^t * tpx"""
    x = int(x); m = int(m)
    if m <= 0:
        return 0.0
    v = _v(i)
    pv = 0.0
    for t in range(m):
        if table.omega is not None and x + t > table.omega:
            break
        pv += (v ** t) * table.npx(x, t)
    return pv


def pv_term_insurance(table: MortalityTable, x: int, n: int, i: float, capital: float) -> float:
    return table.term_single_premium(x, n, i, capital)


def pv_pure_endowment(table: MortalityTable, x: int, n: int, i: float, capital: float) -> float:
    x = int(x); n = int(n)
    if n <= 0:
        return 0.0
    if table.omega is not None and x + n > table.omega:
        return 0.0
    v = _v(i)
    return float(capital) * (v ** n) * table.npx(x, n)


def pv_whole_life(table: MortalityTable, x: int, i: float, capital: float, horizon: Optional[int] = None) -> float:
    """Assurance vie entière (versement en fin d'année du décès).
    On coupe à horizon (années) si fourni pour éviter des boucles très longues.
    """
    x = int(x)
    if table.omega is None:
        raise ValueError("Table sans âge terminal (omega) – impossible de tarifer en vie entière.")
    max_n = table.omega - x
    if max_n <= 0:
        return 0.0
    if horizon is not None:
        max_n = max(0, min(max_n, int(horizon)))
    v = _v(i)
    pv = 0.0
    for t in range(max_n):
        if x + t > table.omega:
            break
        pv += (v ** (t + 1)) * table.npx(x, t) * table.qx_at(x + t)
    return float(capital) * pv


def pv_life_annuity_immediate(table: MortalityTable, x: int, i: float, rent: float, horizon: Optional[int] = None) -> float:
    """Rente viagère immédiate (paiements en fin d'année).
    Horizon optionnel pour limiter l'affichage/les calculs.
    """
    x = int(x)
    if table.omega is None:
        raise ValueError("Table sans âge terminal (omega) – impossible de tarifer la rente.")
    max_n = table.omega - x
    if max_n <= 0:
        return 0.0
    if horizon is not None:
        max_n = max(0, min(max_n, int(horizon)))
    v = _v(i)
    pv = 0.0
    for t in range(1, max_n + 1):
        if x + t > table.omega:
            break
        pv += (v ** t) * table.npx(x, t)
    return float(rent) * pv


def net_premium(pol: PolicyInput, table: MortalityTable, horizon: Optional[int] = None) -> float:
    """Prime annuelle nette (niveau), payée en début d'année pendant prem_years."""
    x = pol.age
    i = pol.interest
    m = max(0, int(pol.prem_years))
    n = max(0, int(pol.term_years))

    if pol.product == "Temporaire Décès":
        pv_ben = pv_term_insurance(table, x, n, i, pol.capital)
    elif pol.product == "Capital Différé":
        pv_ben = pv_pure_endowment(table, x, n, i, pol.capital)
    elif pol.product == "Mixte":
        pv_ben = pv_term_insurance(table, x, n, i, pol.capital) + pv_pure_endowment(table, x, n, i, pol.capital)
    elif pol.product == "Vie Entière":
        pv_ben = pv_whole_life(table, x, i, pol.capital, horizon=horizon)
    elif pol.product == "Rentes":
        pv_ben = pv_life_annuity_immediate(table, x, i, pol.capital, horizon=horizon)
    else:
        raise ValueError(f"Produit inconnu: {pol.product}")

    a = annuity_due(table, x, m, i)
    if a <= 0:
        raise ValueError("Ânuité de primes nulle – vérifiez âge/durée/taux.")
    return pv_ben / a


def reserve_series(pol: PolicyInput, table: MortalityTable, horizon: int) -> List[float]:
    """Réserves prospectives V_t au temps t (t=0..horizon).
    Convention: temps t en début d'année t (juste après encaissement de la prime).
    """
    x = pol.age
    i = pol.interest
    m = max(0, int(pol.prem_years))
    n = max(0, int(pol.term_years))

    # Choix de l'horizon "naturel" si pas temporaire
    if pol.product in ("Vie Entière", "Rentes"):
        if table.omega is None:
            raise ValueError("Table sans omega.")
        nat_h = max(0, table.omega - x)
        horizon = max(0, min(int(horizon), nat_h))
    else:
        horizon = max(0, min(int(horizon), n))

    P = net_premium(pol, table, horizon=horizon)
    v = _v(i)

    V = []
    for t in range(horizon + 1):
        age_t = x + t

        # PV future benefits from time t
        if pol.product == "Temporaire Décès":
            rem = max(0, n - t)
            pv_ben_t = pv_term_insurance(table, age_t, rem, i, pol.capital)
        elif pol.product == "Capital Différé":
            rem = max(0, n - t)
            pv_ben_t = pv_pure_endowment(table, age_t, rem, i, pol.capital)
        elif pol.product == "Mixte":
            rem = max(0, n - t)
            pv_ben_t = pv_term_insurance(table, age_t, rem, i, pol.capital) + pv_pure_endowment(table, age_t, rem, i, pol.capital)
        elif pol.product == "Vie Entière":
            rem = None
            pv_ben_t = pv_whole_life(table, age_t, i, pol.capital, horizon=(horizon - t))
        elif pol.product == "Rentes":
            pv_ben_t = pv_life_annuity_immediate(table, age_t, i, pol.capital, horizon=(horizon - t))
        else:
            raise ValueError(f"Produit inconnu: {pol.product}")

        # PV future premiums from time t (premiums in advance)
        rem_prem = max(0, m - t)
        pv_prem_t = annuity_due(table, age_t, rem_prem, i)

        V.append(pv_ben_t - P * pv_prem_t)

    return V





def reserve_series_switch(pol: PolicyInput, tab_base: MortalityTable, tab_stress: MortalityTable, t0: int,
                          P: float, horizon: int) -> List[float]:
    """Réserves prospectives V_t (t=0..horizon) avec bascule de table à t0.
    Calcul prospectif : V_t = PV(Benefices futurs|t) - P * PV(Primes futures|t).
    """
    x0 = int(pol.age)
    m0 = max(0, int(pol.prem_years))
    n0 = max(0, int(pol.term_years))

    # Harmonisation horizon (Vie entière / Rentes)
    if pol.product in ("Vie Entière", "Rentes"):
        if tab_base.omega is None or tab_stress.omega is None:
            raise ValueError("Table sans omega.")
        nat_h = max(0, min(tab_base.omega, tab_stress.omega) - x0)
        horizon = max(0, min(int(horizon), nat_h))
    else:
        horizon = max(0, min(int(horizon), n0))

    V: List[float] = []
    for t in range(horizon + 1):
        # contrat vu à partir de t
        p_shift = PolicyInput(
            product=pol.product,
            sex=pol.sex,
            age=int(x0 + t),
            prem_years=max(0, m0 - t),
            term_years=max(0, n0 - t),
            interest=float(pol.interest),
            capital=float(pol.capital),
            issue_year=int(pol.issue_year) + int(t),
        )
        t0_shift = max(0, int(t0) - int(t))
        pv_ben_t = _pv_benefits_switch(p_shift, tab_base, tab_stress, t0_shift, horizon=max(0, int(horizon) - int(t)))
        pv_prem_unit_t = _pv_premiums_due_switch(p_shift, tab_base, tab_stress, t0_shift, P=1.0)
        V.append(float(pv_ben_t) - float(P) * float(pv_prem_unit_t))
    return V


def _pv_benefits_switch(p: 'PolicyInput', tab_base: MortalityTable, tab_stress: MortalityTable, t0: int,
                        horizon: Optional[int] = None) -> float:
    """Valeur actuelle des prestations à t=0 avec bascule de table à l'instant t0.
    - Avant t0: tab_base
    - À partir de t0: tab_stress
    Convention: décès en fin d'année (v^{t+1}), capital différé en fin d'année n (v^n),
    rente viagère immédiate: paiements en fin d'année (premier paiement à t=1).
    """
    x = int(p.age)
    i = float(p.interest)
    n = max(0, int(p.term_years))
    v = _v(i)

    # Harmonisation horizon (Vie entière / Rentes)
    if p.product in ("Vie Entière", "Rentes"):
        if tab_base.omega is None or tab_stress.omega is None:
            raise ValueError("Table sans omega.")
        max_n = min(tab_base.omega, tab_stress.omega) - x
        if horizon is not None:
            max_n = max(0, min(max_n, int(horizon)))
    else:
        max_n = n

    def _tab_for(t: int) -> MortalityTable:
        return tab_base if t < int(t0) else tab_stress

    surv = 1.0
    pv = 0.0

    if p.product == "Temporaire Décès":
        for t in range(max_n):
            tab = _tab_for(t)
            q = float(tab.qx_at(x + t))
            pv += float(p.capital) * surv * q * (v ** (t + 1))
            surv *= (1.0 - q)
        return pv

    if p.product == "Capital Différé":
        for t in range(max_n):
            tab = _tab_for(t)
            q = float(tab.qx_at(x + t))
            surv *= (1.0 - q)
        # prestation si survie à n
        return float(p.capital) * surv * (v ** max_n)

    if p.product == "Mixte":
        # décès temporaire + capital différé
        pv_td = 0.0
        surv = 1.0
        for t in range(max_n):
            tab = _tab_for(t)
            q = float(tab.qx_at(x + t))
            pv_td += float(p.capital) * surv * q * (v ** (t + 1))
            surv *= (1.0 - q)
        pv_cd = float(p.capital) * surv * (v ** max_n)
        return pv_td + pv_cd

    if p.product == "Vie Entière":
        for t in range(max_n):
            tab = _tab_for(t)
            q = float(tab.qx_at(x + t))
            pv += float(p.capital) * surv * q * (v ** (t + 1))
            surv *= (1.0 - q)
        return pv

    if p.product == "Rentes":
        # Paiements en fin d'année: paiement à t+1 si survie à t+1
        for t in range(max_n):
            tab = _tab_for(t)
            q = float(tab.qx_at(x + t))
            surv_next = surv * (1.0 - q)
            pv += float(p.capital) * surv_next * (v ** (t + 1))
            surv = surv_next
        return pv

    raise ValueError(f"Produit inconnu: {p.product}")

def _pv_premiums_due_switch(p: 'PolicyInput', tab_base: MortalityTable, tab_stress: MortalityTable, t0: int,
                            P: float) -> float:
    """VA des primes payables d'avance avec bascule de table à t0.
    Prime à t si survie à t (surv au début de l'année t), actualisation v^t.
    """
    x = int(p.age)
    i = float(p.interest)
    m = max(0, int(p.prem_years))
    v = _v(i)

    def _tab_for(t: int) -> MortalityTable:
        return tab_base if t < int(t0) else tab_stress

    surv = 1.0
    pv = 0.0
    for t in range(m):
        pv += float(P) * surv * (v ** t)
        tab = _tab_for(t)
        q = float(tab.qx_at(x + t))
        surv *= (1.0 - q)
    return pv
def natural_premium_series_term(pol: PolicyInput, table: MortalityTable, horizon: int) -> List[float]:
    """Prime naturelle (approximative) année par année pour temporaire décès.
    On prend ici l'espérance de sinistre non actualisée : C * q_{x+t}.
    """
    x = pol.age
    n = max(0, int(pol.term_years))
    h = min(int(horizon), n)
    series = []
    for t in range(h):
        age = x + t
        series.append(float(pol.capital) * table.qx_at(age))
    return series


def embed_plot(frame, fig):
    for child in frame.winfo_children():
        child.destroy()
    canvas = FigureCanvasTkAgg(fig, master=frame)
    canvas.draw()
    canvas.get_tk_widget().pack(fill="both", expand=True)


class Page36NqxApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("PFE Equilibre technique des sociétés d'assurance vie")
        self.geometry("1250x750")


        self.th_table = None
        self.tf_table = None
        self.table = None
        self.table_name_var = tk.StringVar(value="(aucune table chargée)")
        self.sexe_var = tk.StringVar(value="Homme")
        self.table_path = None
        self._load_default_tables()

        # ---- État (Portefeuille)
        self.portfolio = []


        # ---- Variables (Tarification)
        self.product_var = tk.StringVar(value="Temporaire Décès")
        self.product_var.trace_add("write", lambda *_: self._refresh_product_labels())
        self.age_var = tk.StringVar(value="40")
        self.prem_years_var = tk.StringVar(value="20")
        self.term_years_var = tk.StringVar(value="20")
        self.interest_var = tk.StringVar(value="2")  # %
        self.capital_var = tk.StringVar(value="10000")
        self.issue_year_var = tk.StringVar(value="2016")        # ---- Variables (Stress test)
        # Choc de mortalité (%) : qx_stress = qx * (1 + s)
        # ex: 10 = +10% de mortalité ; -10 = -10%
        self.mort_shock_var = tk.StringVar(value="0")

        # Année (calendaire) à partir de laquelle le stress s'applique
        # (inclus). Par défaut: année d'émission.
        self.stress_start_year_var = tk.StringVar(value="2016")

        # ==============================================================================

        # Définition des onglets (Notebook principal)

        # ==============================================================================

        self.nb = ttk.Notebook(self)
        self.nb.pack(fill="both", expand=True)

        # Ordre demandé : Stress test après Tarification
        self.tab_p36 = ttk.Frame(self.nb)
        self.tab_nqx = ttk.Frame(self.nb)
        self.tab_pricing = ttk.Frame(self.nb)
        self.tab_equilibre = ttk.Frame(self.nb)
        self.tab_stress = ttk.Frame(self.nb)
        self.tab_retour = ttk.Frame(self.nb)
        self.tab_portefeuille = ttk.Frame(self.nb)

        self.nb.add(self.tab_p36, text="Formules actuarielles")
        self.nb.add(self.tab_nqx, text="nq(x) et prime unique")
        self.nb.add(self.tab_pricing, text="Tarification et provisionnement")
        self.nb.add(self.tab_equilibre, text="Équilibre technique")
        self.nb.add(self.tab_stress, text="Stress test")
        self.nb.add(self.tab_retour, text="Retour à l'équilibre")
        self.nb.add(self.tab_portefeuille, text="Portefeuille")

        self._build_page36_tab()
        self._build_nqx_tab()
        self._build_pricing_tab()
        self._build_equilibre_tab()
        self._build_stress_tab()
        self._build_retour_tab()
        self._build_portefeuille_tab()

    # --- Utilitaires de parsing (robustes aux virgules / espaces) ---
    def _parse_int(self, raw, field_name="valeur"):
        """Parse un entier depuis un champ Tk.
        Accepte les espaces, et lève ValueError avec un message lisible en cas d'erreur.
        """
        s = str(raw).strip()
        if s == "":
            raise ValueError(f"{field_name} manquante")
        if not re.fullmatch(r"[+-]?\d+", s):
            raise ValueError(f"{field_name} doit être un entier")
        return int(s)

    def _parse_float(self, raw, field_name="valeur"):
        """Parse un float depuis un champ Tk.
        Accepte virgule décimale, espaces, et lève ValueError avec un message lisible.
        """
        s = str(raw).strip().replace(" ", "")
        if s == "":
            raise ValueError(f"{field_name} manquante")
        s = s.replace(",", ".")
        if not re.fullmatch(r"[+-]?(\d+(\.\d*)?|\.\d+)", s):
            raise ValueError(f"{field_name} doit être un nombre")
        return float(s)



    def _fmt_eur(self, x: float, decimals: int = 2) -> str:
        """Format monétaire en style FR: espace pour les milliers, virgule décimale, et symbole €."""
        try:
            s = f"{float(x):,.{decimals}f}"
        except Exception:
            return f"{x} €"
        # US -> FR: 12,345.67  =>  12 345,67
        s = s.replace(",", "X").replace(".", ",").replace("X", " ")
        return f"{s} €"

    def _fmt_number_fr(self, x: float, decimals: int = 2) -> str:
        """Format nombre en style FR: espace pour les milliers, virgule décimale, sans symbole."""
        try:
            s = f"{float(x):,.{decimals}f}"
        except Exception:
            return str(x)
        s = s.replace(",", "X").replace(".", ",").replace("X", " ")
        return s


    def _load_default_tables(self):
        """Charge les tables TH/TF par défaut.

        1) Si un fichier Excel (TH00-02 / TF00-02) est présent à côté du .py,
           on le charge automatiquement.
        2) Sinon, on utilise une table **intégrée** (pré-remplie), pour éviter
           d'avoir à cliquer sur "Charger" à chaque lancement.
        """
        here = os.path.dirname(__file__)
        candidates = [
            os.path.join(here, "TH00-02_TF00-02 2.xlsx"),
            os.path.join(here, "TH00-02_TF00-02.xlsx"),
        ]
        for p in candidates:
            if os.path.exists(p) and self._load_tables_from_excel(p):
                return

        # Fallback: tables intégrées
        try:
            th, tf = _embedded_tables()
            self.th_table = th
            self.tf_table = tf
            self.table_path = None  # pas de fichier
            self._set_table_by_sexe()
            return
        except Exception:
            # On laisse l'état "aucune table chargée" si vraiment tout échoue.
            return

    def _load_tables_from_excel(self, path: str) -> bool:
        """Charge *les deux* tables (Homme/Femme) quand c'est possible.
        Retourne True si au moins une table a pu être chargée.
        """
        try:
            th_sheet = self._sheet_for_sexe(path, "Homme")
            tf_sheet = self._sheet_for_sexe(path, "Femme")

            th = None
            tf = None
            try:
                th = MortalityTable.load_from_excel(path, th_sheet)
            except Exception:
                pass
            try:
                tf = MortalityTable.load_from_excel(path, tf_sheet)
            except Exception:
                pass

            if th is None and tf is None:
                return False

            self.th_table = th or tf
            self.tf_table = tf or th
            self.table_path = path
            self._set_table_by_sexe()
            return True
        except Exception:
            return False

    def _set_table_by_sexe(self):
        """Bascule la table active selon le sexe, sans recharger le fichier."""
        sexe = self.sexe_var.get()
        if str(sexe).lower().startswith("h"):
            self.table = self.th_table
        else:
            self.table = self.tf_table

        if self.table is None:
            self.table_name_var.set("(aucune table chargée)")
            return

        fname = os.path.basename(self.table_path) if self.table_path else ""
        extra = f" — {fname}" if fname else ""
        self.table_name_var.set(f"{self.table.name} ({self.sexe_var.get()}){extra}")

    def _choose_table(self):
        path = filedialog.askopenfilename(
            title="Choisir un fichier Excel d'une table de mortalité (TH00-02 / TF00-02)",
            filetypes=[("Excel", "*.xlsx *.xls")]
        )
        if not path:
            return
        ok = self._load_tables_from_excel(path)
        if ok:
            messagebox.showinfo("Table chargée", f"Table chargée: {self.table_name_var.get()}")
        else:
            messagebox.showerror("Erreur", "Impossible de charger les feuilles TH/TF depuis ce fichier.")

    def _sheet_for_sexe(self, path, sexe_label):
        try:
            xls = pd.ExcelFile(path)
            sheets = list(xls.sheet_names)
        except Exception:
            return "TH00-02" if str(sexe_label).lower().startswith("h") else "TF00-02"

        def _pick(funcs):
            for f in funcs:
                for s in sheets:
                    if f(str(s)):
                        return s
            return None

        if str(sexe_label).lower().startswith("h"):
            chosen = _pick([
                lambda s: s.strip().upper() == "TH00-02",
                lambda s: s.strip().upper().startswith("TH00-02"),
                lambda s: s.strip().upper().startswith("TH"),
            ])
        else:
            chosen = _pick([
                lambda s: s.strip().upper() == "TF00-02",
                lambda s: s.strip().upper().startswith("TF00-02"),
                lambda s: s.strip().upper().startswith("TF"),
            ])

        return chosen or (sheets[0] if sheets else ("TH00-02" if str(sexe_label).lower().startswith("h") else "TF00-02"))


    def _reload_table_for_sexe(self):
        # Ne relit pas le fichier : on bascule juste entre TH/TF déjà chargées.
        self._set_table_by_sexe()


    def _require_table(self):
        if self.table is None:
            raise RuntimeError("Aucune table chargée. Clique sur 'Charger table'.")


    # ==============================================================================


    # ONGLET : Formules actuarielles


    # ==============================================================================


    def _build_page36_tab(self):
        top = ttk.Frame(self.tab_p36, padding=10)
        top.pack(fill="x")

        ttk.Label(top, text="Table de mortalité: ").pack(side="left")
        ttk.Label(top, textvariable=self.table_name_var, foreground="#333").pack(side="left", padx=6)
        ttk.Label(top, text="Sexe:").pack(side="left", padx=(12, 2))
        sexe_cb = ttk.Combobox(top, textvariable=self.sexe_var, values=["Homme", "Femme"], state="readonly", width=8)
        sexe_cb.pack(side="left")
        sexe_cb.bind("<<ComboboxSelected>>", lambda e: self._set_table_by_sexe())
        ttk.Button(top, text="Charger table", command=self._choose_table).pack(side="right")

        body = ttk.Frame(self.tab_p36, padding=10)
        body.pack(fill="both", expand=True)

        left = ttk.Frame(body)
        left.pack(side="left", fill="y")

        right = ttk.Frame(body)
        right.pack(side="left", fill="both", expand=True, padx=(12, 0))


        ttk.Label(left, text="Choisir une formule", font=("Arial", 11, "bold")).pack(anchor="w", pady=(0, 6))

        self.formula_var = tk.StringVar(value=FORMULAE[0][1])
        self.formula_key_by_label = {label: key for key, label, _ in FORMULAE}
        self.formula_needs_by_key = {key: needs for key, _, needs in FORMULAE}

        formulas = [label for _, label, _ in FORMULAE]
        cb = ttk.Combobox(left, textvariable=self.formula_var, values=formulas, width=40, state="readonly")
        cb.pack(fill="x")
        cb.bind("<<ComboboxSelected>>", lambda e: self._update_page36_inputs())


        in_frame = ttk.LabelFrame(left, text="Entrées", padding=10)
        in_frame.pack(fill="x", pady=10)

        self.x_var = tk.StringVar(value="40")
        self.n_var = tk.StringVar(value="10")
        self.m_var = tk.StringVar(value="5")

        def row(label, var, r):
            ttk.Label(in_frame, text=label).grid(row=r, column=0, sticky="w", pady=3)
            ttk.Entry(in_frame, textvariable=var, width=10).grid(row=r, column=1, sticky="w", pady=3)

        row("Âge x", self.x_var, 0)
        row("Durée n", self.n_var, 1)
        row("Différé m", self.m_var, 2)

        self.inputs_hint = ttk.Label(in_frame, text="", foreground="#555")
        self.inputs_hint.grid(row=3, column=0, columnspan=2, sticky="w", pady=(8, 0))

        ttk.Button(left, text="Calculer", command=self._compute_page36).pack(fill="x")

        out = ttk.LabelFrame(right, text="Résultat", padding=10)
        out.pack(fill="x")

        self.page36_result = tk.StringVar(value="—")
        ttk.Label(out, textvariable=self.page36_result, font=("Arial", 12, "bold")).pack(anchor="w")

        self.page36_detail = tk.Text(right, height=8, wrap="word")
        self.page36_detail.pack(fill="x", pady=(10, 10))
        self.page36_detail.insert("end", "Choisir une formule, saisir x/n/m, puis cliquer sur Calculer.\n")

        plot_frame = ttk.LabelFrame(right, text="Schéma / Courbe", padding=6)
        plot_frame.pack(fill="both", expand=True)

        self.page36_plot_frame = plot_frame

        self._update_page36_inputs()

    def _update_page36_inputs(self):
        label = self.formula_var.get()
        key = getattr(self, "formula_key_by_label", {}).get(label, "")
        needs = getattr(self, "formula_needs_by_key", {}).get(key, ("x",))

        if "m" in needs and "n" in needs:
            self.inputs_hint.config(text="Utilise x, m et n.")
        elif "m" in needs:
            self.inputs_hint.config(text="Utilise x et m.")
        elif "n" in needs:
            self.inputs_hint.config(text="Utilise x et n.")
        else:
            self.inputs_hint.config(text="Utilise x.")

    def _compute_page36(self):
        try:
            self._require_table()
            x = int(float(self.x_var.get()))
            n = int(float(self.n_var.get()))
            m = int(float(self.m_var.get()))
            # Validation âge: doit exister dans la table chargée
            self.table.lx_at(x)

            label = self.formula_var.get()
            key = getattr(self, "formula_key_by_label", {}).get(label, "")
            if not key:
                raise ValueError("Formule non reconnue.")

            lines = []
            val = None

            if key == "px":
                val = self.table.px_at(x)
                lines.append(f"{_p(x)} = {_l(x+1)}/{_l(x)} = {val:.6f}")
                lines.append(f"Interprétation: probabilité de survivre de {x} à {x+1}.")
                self._plot_px_qx(x, one_year=True)

            elif key == "qx":
                val = self.table.qx_at(x)
                lines.append(f"{_q(x)} = ({_l(x)} − {_l(x+1)})/{_l(x)} = {val:.6f}")
                lines.append(f"Interprétation: probabilité de décéder entre {x} et {x+1}.")
                self._plot_px_qx(x, one_year=False)

            elif key == "npx_lx":
                val = self.table.npx(x, n)
                lines.append(f"{_np(n, x)} = {_l(x+n)}/{_l(x)} = {val:.6f}")
                lines.append(f"Interprétation: probabilité de survivre de {x} à {x+n}.")
                self._plot_survival_segment(x, n)

            elif key == "nqx":
                val = self.table.nqx(x, n)
                npx = self.table.npx(x, n)
                lines.append(f"{_nq(n, x)} = 1 − {_np(n, x)} = {val:.6f}")
                lines.append(f"avec {_np(n, x)} = {npx:.6f}.")
                lines.append(f"Interprétation: probabilité de décéder dans [{x},{x+n}].")
                self._plot_survival_segment(x, n, show_death=True)

            elif key == "npx_prod":
                prod = 1.0
                ps = []
                for k in range(n):
                    pk = self.table.px_at(x + k)
                    ps.append(pk)
                    prod *= pk
                val = prod
                lines.append(f"{_np(n, x)} = ∏ {_p('x+k')} = {val:.6f}  (k=0…{n-1})")
                lines.append("Détail " + _p("x+k") + ": " + ", ".join(f"{p:.4f}" for p in ps[:10]) + ("…" if len(ps) > 10 else ""))
                self._plot_p_sequence(x, n)

            elif key == "mnp_relation":
                val = self.table.npx(x, m + n)
                check = self.table.npx(x, m) * self.table.npx(x + m, n)
                lines.append(f"{_np(m+n, x)} = {val:.6f}")
                lines.append(f"{_np(m, x)} · {_np(n, x+m)} = {check:.6f} (vérif)")
                self._plot_survival_segment(x, m + n)

            elif key == "mbar_q":
                val = self.table.m_deferred_q(x, m)
                lines.append(f"{_mbar_q(m, x)} = {_np(m, x)} · {_q(x+m)} = {val:.6f}")
                self._plot_deferred_death(x, m, n=1)

            elif key == "mbar_nq":
                val = self.table.m_deferred_n_q(x, m, n)
                lines.append(f"{_mbar_nq(m, n, x)} = {_np(m, x)} · {_nq(n, x+m)} = {val:.6f}")
                self._plot_deferred_death(x, m, n=n)

            elif key == "mbar_q_diff":
                val = self.table.npx(x, m) - self.table.npx(x, m + 1)
                lines.append(f"{_mbar_q(m, x)} = {_np(m, x)} − {_np(m+1, x)} = {val:.6f}")
                self._plot_deferred_death(x, m, n=1)

            elif key == "mbar_nq_diff":
                val = self.table.npx(x, m) - self.table.npx(x, m + n)
                lines.append(f"{_mbar_nq(m, n, x)} = {_np(m, x)} − {_np(m+n, x)} = {val:.6f}")
                self._plot_deferred_death(x, m, n=n)

            else:
                raise ValueError("Formule non reconnue.")

            self.page36_result.set(f"Valeur = {val:.6f}" if val is not None else "—")
            self.page36_detail.delete("1.0", "end")
            self.page36_detail.insert("end", "\n".join(lines))

        except Exception as e:
            messagebox.showerror("Erreur", str(e))

    def _plot_px_qx(self, x, one_year=True):
        px = self.table.px_at(x)
        qx = self.table.qx_at(x)
        fig = Figure(figsize=(5.2, 3.1), dpi=100)
        ax = fig.add_subplot(111)
        ax.bar([f"{_p(x)} (survie)", f"{_q(x)} (décès)"], [px, qx])
        ax.set_ylim(0, 1)
        ax.set_title(f"Décomposition à l'âge x={x} ({_p(x)} + {_q(x)} = 1)")
        fig.tight_layout()
        embed_plot(self.page36_plot_frame, fig)

    def _plot_survival_segment(self, x, n, show_death=False):
        xs = list(range(x, x + n + 1))
        ls = [self.table.lx_at(a) for a in xs]
        fig = Figure(figsize=(5.2, 3.1), dpi=100)
        ax = fig.add_subplot(111)
        ax.plot(xs, ls, marker="o")
        ax.set_title(f"Survie lₓ de {x} à {x+n}")
        ax.set_xlabel("Âge x")
        ax.set_ylabel("lₓ")
        if show_death:
            ax2 = ax.twinx()
            qs = [self.table.qx_at(a) for a in range(x, x + n)]
            ax2.plot(list(range(x, x+n)), qs, linestyle="--")
            ax2.set_ylabel("qₓ")
        fig.tight_layout()
        embed_plot(self.page36_plot_frame, fig)

    def _plot_p_sequence(self, x, n):
        xs = list(range(x, x + n))
        ps = [self.table.px_at(a) for a in xs]
        fig = Figure(figsize=(5.2, 3.1), dpi=100)
        ax = fig.add_subplot(111)
        ax.plot(xs, ps, marker="o")
        ax.set_ylim(0, 1)
        ax.set_title(f"Séquence {_p('x+k')} (k=0…{n-1})")
        ax.set_xlabel("Âge x")
        ax.set_ylabel("pₓ₊ₖ")
        fig.tight_layout()
        embed_plot(self.page36_plot_frame, fig)

    def _plot_deferred_death(self, x, m, n=1):
        xs = list(range(x, x + m + n + 1))
        ls = [self.table.lx_at(a) for a in xs]
        fig = Figure(figsize=(5.2, 3.1), dpi=100)
        ax = fig.add_subplot(111)
        ax.plot(xs, ls, marker="o")
        ax.axvline(x + m, linestyle="--")
        ax.axvspan(x + m, x + m + n, alpha=0.2)
        ax.set_title(f"Survivre jusqu'à {x+m} puis décès dans [{x+m},{x+m+n}]")
        ax.set_xlabel("Âge x")
        ax.set_ylabel("lₓ")
        fig.tight_layout()
        embed_plot(self.page36_plot_frame, fig)

    # ==============================================================================

    # ONGLET : nq(x) et prime unique

    # ==============================================================================

    def _build_nqx_tab(self):
        top = ttk.Frame(self.tab_nqx, padding=10)
        top.pack(fill="x")

        ttk.Label(top, text="Table de mortalité: ").pack(side="left")
        ttk.Label(top, textvariable=self.table_name_var, foreground="#333").pack(side="left", padx=6)
        ttk.Label(top, text="Sexe:").pack(side="left", padx=(12, 2))
        sexe_cb = ttk.Combobox(top, textvariable=self.sexe_var, values=["Homme", "Femme"], state="readonly", width=8)
        sexe_cb.pack(side="left")
        sexe_cb.bind("<<ComboboxSelected>>", lambda e: self._set_table_by_sexe())
        ttk.Button(top, text="Charger table", command=self._choose_table).pack(side="right")

        body = ttk.Frame(self.tab_nqx, padding=10)
        body.pack(fill="both", expand=True)

        controls = ttk.Frame(body)
        controls.pack(side="left", fill="y")

        view = ttk.Frame(body)
        view.pack(side="left", fill="both", expand=True, padx=(12, 0))

        ttk.Label(controls, text="Mode", font=("Arial", 11, "bold")).pack(anchor="w")
        self.mode_var = tk.StringVar(value="1D")
        cb = ttk.Combobox(controls, textvariable=self.mode_var, values=["1D", "2D (n fixé, x variable)", "2D (x fixé, n variable)", "3D"], state="readonly", width=26)
        cb.pack(fill="x", pady=(0, 6))

        ttk.Label(controls, text="Paramètres", font=("Arial", 10, "bold")).pack(anchor="w", pady=(6, 4))
        self.nqx_x = tk.StringVar(value="40")
        self.nqx_n = tk.StringVar(value="10")
        self.nqx_i = tk.StringVar(value="2")
        self.nqx_capital = tk.StringVar(value="100000")

        def ent(label, var):
            row = ttk.Frame(controls)
            row.pack(fill="x", pady=2)
            ttk.Label(row, text=label, width=14).pack(side="left")
            ttk.Entry(row, textvariable=var, width=12).pack(side="left")

        ent("Âge x", self.nqx_x)
        ent("Durée n", self.nqx_n)
        ent("Taux i (%)", self.nqx_i)
        ent("Capital", self.nqx_capital)

        ttk.Separator(controls, orient="horizontal").pack(fill="x", pady=10)

        ttk.Label(controls, text="Plages (2D/3D)", font=("Arial", 10, "bold")).pack(anchor="w", pady=(10, 4))
        self.xmin_var = tk.StringVar(value="30")
        self.xmax_var = tk.StringVar(value="70")
        self.nmin_var = tk.StringVar(value="1")
        self.nmax_var = tk.StringVar(value="30")
        ent("x min", self.xmin_var)
        ent("x max", self.xmax_var)
        ent("n min", self.nmin_var)
        ent("n max", self.nmax_var)

        ttk.Button(controls, text="Calculer", command=self._compute_nqx).pack(fill="x", pady=(6, 4))
        ttk.Button(controls, text="Exporter CSV (3D)", command=self._export_3d_csv).pack(fill="x")

        self.nqx_text = tk.Text(view, height=14, wrap="none")
        self.nqx_text.pack(fill="x")
        self.nqx_text.insert("end", "Choisir un mode puis cliquer sur Calculer.\n")

        plot_box = ttk.LabelFrame(view, text="Courbes", padding=6)
        plot_box.pack(fill="both", expand=True, pady=(10, 0))

        self.nqx_plot_frame = plot_box

    def _compute_nqx(self):
        try:
            self._require_table()
            mode = self.mode_var.get()
            x = int(float(self.nqx_x.get()))
            n = int(float(self.nqx_n.get()))
            i = float(self.nqx_i.get()) / 100.0
            C = float(self.nqx_capital.get())

            xmin = int(float(self.xmin_var.get()))
            xmax = int(float(self.xmax_var.get()))
            nmin = int(float(self.nmin_var.get()))
            nmax = int(float(self.nmax_var.get()))
            if xmin > xmax:
                raise ValueError("x min doit être ≤ x max.")
            if nmin > nmax:
                raise ValueError("n min doit être ≤ n max.")
            # Vérification cohérence avec la table de mortalité chargée
            tmin = getattr(self.table, "alpha", None)
            tmax = getattr(self.table, "omega", None)
            if tmin is not None and tmax is not None:
                if xmin < tmin or xmax > tmax:
                    raise ValueError(f"Les âges x doivent être dans [{tmin}, {tmax}] pour la table chargée.")
                if x < tmin or x > tmax:
                    raise ValueError(f"x={x} hors table ({tmin}–{tmax}).")

            if mode in ("2D (x fixé, n variable)", "3D") and not (xmin <= x <= xmax):
                messagebox.showerror("Erreur", f"x doit être dans [{xmin}, {xmax}] pour ce mode (x={x}).")
                return
            if mode in ("2D (n fixé, x variable)", "3D") and not (nmin <= n <= nmax):
                messagebox.showerror("Erreur", f"n doit être dans [{nmin}, {nmax}] pour ce mode (n={n}).")
                return

            self.nqx_text.delete("1.0", "end")

            if mode == "1D":
                val_nqx = self.table.nqx(x, n)
                prem = self.table.term_single_premium(x, n, i, C)
                self.nqx_text.insert("end", f"Mode 1D\n")
                self.nqx_text.insert("end", f"{_nq(n, x)} = {val_nqx:.6f}\n")
                self.nqx_text.insert("end", f"Prime unique (temporaire décès) U = {prem:.2f}\n")

                ages = list(range(x, x + n + 1))
                prem_curve = [self.table.term_single_premium(a, n, i, C) for a in ages]
                fig = Figure(figsize=(5.6, 3.2), dpi=100)
                ax = fig.add_subplot(111)
                ax.plot(ages, prem_curve, marker="o")
                ax.set_title(f"Prime unique en fonction de l'âge (n={n}, i={i})")
                ax.set_xlabel("Âge x")
                ax.set_ylabel("Prime unique")
                fig.tight_layout()
                embed_plot(self.nqx_plot_frame, fig)

            elif mode == "2D (n fixé, x variable)":
                xmin = int(float(self.xmin_var.get()))
                xmax = int(float(self.xmax_var.get()))
                xs = list(range(xmin, xmax + 1))
                rows = []
                for xx in xs:
                    rows.append((xx, self.table.nqx(xx, n), self.table.term_single_premium(xx, n, i, C)))
                self.nqx_text.insert("end", f"Mode 2D: n fixé = {n}\n")
                self.nqx_text.insert("end", "x\t nqx\t prime\n")
                for xx, nq, pr in rows:
                    self.nqx_text.insert("end", f"{xx}\t{nq:.6f}\t{pr:.2f}\n")

                fig = Figure(figsize=(5.6, 3.2), dpi=100)
                ax = fig.add_subplot(111)
                ax.plot([r[0] for r in rows], [r[2] for r in rows], marker="o")
                ax.set_title(f"Prime unique en fonction de l'âge (n={n})")
                ax.set_xlabel("Âge x")
                ax.set_ylabel("Prime unique")
                fig.tight_layout()
                embed_plot(self.nqx_plot_frame, fig)

            elif mode == "2D (x fixé, n variable)":
                nmin = int(float(self.nmin_var.get()))
                nmax = int(float(self.nmax_var.get()))
                ns = list(range(nmin, nmax + 1))
                rows = []
                for nn in ns:
                    rows.append((nn, self.table.nqx(x, nn), self.table.term_single_premium(x, nn, i, C)))
                self.nqx_text.insert("end", f"Mode 2D: x fixé = {x}\n")
                self.nqx_text.insert("end", "n\t nqx\t prime\n")
                for nn, nq, pr in rows:
                    self.nqx_text.insert("end", f"{nn}\t{nq:.6f}\t{pr:.2f}\n")

                fig = Figure(figsize=(5.6, 3.2), dpi=100)
                ax = fig.add_subplot(111)
                ax.plot([r[0] for r in rows], [r[2] for r in rows], marker="o")
                ax.set_title(f"Prime unique en fonction de la durée n (x={x})")
                ax.set_xlabel("n")
                ax.set_ylabel("Prime unique")
                fig.tight_layout()
                embed_plot(self.nqx_plot_frame, fig)

            else:
                xmin = int(float(self.xmin_var.get()))
                xmax = int(float(self.xmax_var.get()))
                nmin = int(float(self.nmin_var.get()))
                nmax = int(float(self.nmax_var.get()))

                rows = []
                for xx in range(xmin, xmax + 1):
                    for nn in range(nmin, nmax + 1):
                        rows.append((xx, nn, self.table.nqx(xx, nn), self.table.term_single_premium(xx, nn, i, C)))

                self._last_3d_rows = rows
                self.nqx_text.insert("end", f"Mode 3D: x∈[{xmin},{xmax}], n∈[{nmin},{nmax}]\n")
                self.nqx_text.insert("end", "x\tn\t nqx\t prime\n")
                for xx, nn, nq, pr in rows[:200]:
                    self.nqx_text.insert("end", f"{xx}\t{nn}\t{nq:.6f}\t{pr:.2f}\n")
                if len(rows) > 200:
                    self.nqx_text.insert("end", f"... ({len(rows)-200} lignes non affichées)\n")

                x_vals = np.arange(xmin, xmax + 1)
                n_vals = np.arange(nmin, nmax + 1)

                z_map = {(xx, nn): pr for (xx, nn, _nq, pr) in rows}
                Z = np.array([[z_map[(int(xx), int(nn))] for nn in n_vals] for xx in x_vals], dtype=float)
                X, N = np.meshgrid(x_vals, n_vals, indexing="ij")

                fig = Figure(figsize=(6.8, 4.4), dpi=100)
                ax = fig.add_subplot(111, projection="3d")
                surf = ax.plot_surface(X, N, Z, rstride=1, cstride=1, linewidth=0, antialiased=True, cmap="viridis")

                ax.set_title(f"Prime unique U(x,n) (i={i}, Capital={C})")
                ax.set_xlabel("Âge x")
                ax.set_ylabel("Durée n")
                ax.set_zlabel("Prime unique")
                ax.view_init(elev=25, azim=-135)

                fig.colorbar(surf, ax=ax, shrink=0.6, pad=0.08)
                embed_plot(self.nqx_plot_frame, fig)

        except Exception as e:
            messagebox.showerror("Erreur", str(e))

    def _export_3d_csv(self):
        rows = getattr(self, "_last_3d_rows", None)
        if not rows:
            messagebox.showinfo("Info", "Aucun résultat 3D à exporter. Lancer d'abord un calcul en mode 3D.")
            return
        f = filedialog.asksaveasfilename(
            title="Exporter CSV",
            defaultextension=".csv",
            filetypes=[("CSV", "*.csv")]
        )
        if not f:
            return
        try:

            df = pd.DataFrame(rows, columns=["Âge x", "Durée n", "nq(x)", "Prime"])
            df["Âge x"] = df["Âge x"].astype(int)
            df["Durée n"] = df["Durée n"].astype(int)
            df["nq(x)"] = df["nq(x)"].astype(float).round(6)
            df["Prime"] = df["Prime"].astype(float).round(2)

            df.to_csv(
                f,
                index=False,
                sep=';',
                decimal=',',
                encoding='utf-8-sig'
            )
            messagebox.showinfo("OK", f"Exporté: {f}")
        except Exception as e:
            messagebox.showerror("Erreur", str(e))


    # ------------------------------
    # Onglet: Tarification & Provisionnement
    # ------------------------------
    def _add_labeled_entry(self, parent, label, var, suffix=""):
        row = ttk.Frame(parent)
        row.pack(fill="x", pady=2)
        ttk.Label(row, text=label).pack(side="left")
        ent = ttk.Entry(row, textvariable=var, width=10)
        ent.pack(side="left", padx=6)
        if suffix:
            ttk.Label(row, text=suffix).pack(side="left")

    def _clear_pricing_outputs(self):
        if hasattr(self, "reserve_tv"):
            for i in self.reserve_tv.get_children():
                self.reserve_tv.delete(i)
        if hasattr(self, "ax_pricing"):
            self.ax_pricing.clear()
            self.ax_pricing.set_title("Réserves, prime annuelle et prime naturelle")
            self.canvas_pricing.draw()

    def _on_product_change(self):
        # Active/désactive "Durée du contrat" selon le produit
        p = self.product_var.get()
        term_needed = p in ("Temporaire Décès", "Capital Différé", "Mixte")
        state = "normal" if term_needed else "disabled"
        if hasattr(self, "term_entry"):
            self.term_entry.configure(state=state)
        # Neutralise la valeur quand elle n'est pas utilisée, pour éviter
        # des erreurs de saisie résiduelles (ex: texte non numérique).
        if not term_needed:
            self.term_years_var.set("")
        self._refresh_product_labels()

    def _refresh_product_labels(self):
        prod = self.product_var.get()
        if hasattr(self, "eq_box"):
            try:
                self.eq_box.configure(text=f"BILAN COMPTABLE — {prod}")
            except Exception:
                pass
        if hasattr(self, "stress_bilan1_lf"):
            try:
                self.stress_bilan1_lf.configure(text=f"BILAN COMPTABLE — {prod} (stress — prime ajustée)")
            except Exception:
                pass
        if hasattr(self, "stress_bilan2_lf"):
            try:
                self.stress_bilan2_lf.configure(text=f"BILAN COMPTABLE — {prod} (stress — primes figées)")
            except Exception:
                pass
        if hasattr(self, "retour_adj_lf"):
            try:
                self.retour_adj_lf.configure(text=f"BILAN COMPTABLE — {prod} (retour à l'équilibre — prime ajustée)")
            except Exception:
                pass

    def _current_input(self) -> PolicyInput:
        product = self.product_var.get()
        sex = self.sexe_var.get()  # "Homme"/"Femme"

        age = self._parse_int(self.age_var.get())
        prem_years = self._parse_int(self.prem_years_var.get())

        term_raw = str(self.term_years_var.get()).strip()
        term_years = 0 if term_raw == "" else self._parse_int(term_raw)

        interest_pct = self._parse_float(self.interest_var.get())
        interest = interest_pct / 100.0

        capital = self._parse_float(self.capital_var.get())
        issue_year = self._parse_int(self.issue_year_var.get())

        # Si l'année de début de stress n'a pas été renseignée, on l'aligne sur l'année d'émission
        try:
            cur = str(self.stress_start_year_var.get()).strip()
            if cur == "" or cur == "2016":
                self.stress_start_year_var.set(str(issue_year))
        except Exception:
            pass

        # --- Contrôles de cohérence (onglet Tarification)
        if self.table is None:
            raise ValueError("Aucune table de mortalité chargée.")
        if self.table.omega is not None:
            if age >= self.table.omega:
                raise ValueError(f"Âge invalide: doit être < ω={self.table.omega}.")
            if product in ("Temporaire Décès", "Capital Différé", "Mixte") and age + term_years > self.table.omega:
                raise ValueError("Âge + durée du contrat dépasse l'âge terminal ω de la table.")
        if age < 0:
            raise ValueError("Âge invalide.")
        if prem_years <= 0:
            raise ValueError("Durée de paiement des primes doit être > 0.")
        if product in ("Temporaire Décès", "Capital Différé", "Mixte"):
            if term_years <= 0:
                raise ValueError("Durée du contrat doit être > 0 pour ce produit.")
            if prem_years > term_years:
                raise ValueError("Durée de paiement des primes ne peut pas dépasser la durée du contrat.")
        if interest <= -1.0:
            raise ValueError("Taux d'intérêt invalide (doit être > -100%).")
        if capital <= 0:
            raise ValueError("Capital / rente doit être > 0.")
        if not (1800 <= issue_year <= 2200):
            raise ValueError("Année de souscription invalide.")

        return PolicyInput(
            product=product,
            sex=sex,
            age=age,
            prem_years=prem_years,
            term_years=term_years,
            interest=interest,
            capital=capital,
            issue_year=issue_year,
        )

    # ==============================================================================

    # ONGLET : Tarification

    # ==============================================================================

    def _build_pricing_tab(self):
        left = ttk.Frame(self.tab_pricing, padding=10)
        left.pack(side="left", fill="y")

        right = ttk.Frame(self.tab_pricing, padding=10)
        right.pack(side="left", fill="both", expand=True)

        # --- Type de contrat
        grp_type = ttk.LabelFrame(left, text="Type de contrat", padding=10)
        grp_type.pack(fill="x", pady=5)

        products = ["Temporaire Décès", "Capital Différé", "Rentes", "Vie Entière", "Mixte"]
        for p in products:
            ttk.Radiobutton(
                grp_type, text=p, variable=self.product_var, value=p, command=self._on_product_change
            ).pack(anchor="w")

        # --- Sexe + table
        sex_frame = ttk.Frame(left)
        sex_frame.pack(fill="x", pady=(10, 0))
        ttk.Label(sex_frame, text="Sexe:").pack(side="left")

        self.sex_combo = ttk.Combobox(
            sex_frame, state="readonly", width=10, textvariable=self.sexe_var, values=["Homme", "Femme"]
        )
        self.sex_combo.pack(side="left", padx=6)
        self.sex_combo.bind("<<ComboboxSelected>>", lambda e: self._set_table_by_sexe())

        ttk.Button(sex_frame, text="Charger table", command=self._choose_table).pack(side="left", padx=(6, 0))

        # --- Détails du contrat
        grp = ttk.LabelFrame(left, text="Détails du contrat", padding=10)
        grp.pack(fill="x", pady=10)

        self._add_labeled_entry(grp, "Âge du client :", self.age_var, "ans")
        self._add_labeled_entry(grp, "Durée de paiement des primes :", self.prem_years_var, "ans")


        row = ttk.Frame(grp)
        row.pack(fill="x", pady=2)
        ttk.Label(row, text="Durée du contrat :").pack(side="left")
        self.term_entry = ttk.Entry(row, textvariable=self.term_years_var, width=10)
        self.term_entry.pack(side="left", padx=6)
        ttk.Label(row, text="ans").pack(side="left")

        self._add_labeled_entry(grp, "Taux d'intérêt :", self.interest_var, "%")
        self._add_labeled_entry(grp, "Capital / rente :", self.capital_var, "")
        self._add_labeled_entry(grp, "Année de souscription :", self.issue_year_var, "")

        btns = ttk.Frame(left)
        btns.pack(fill="x", pady=5)
        ttk.Button(btns, text="Valider", command=self.on_validate).pack(side="left")
        ttk.Button(btns, text="Ajouter au portefeuille", command=self.on_add_to_portefeuille).pack(side="left", padx=8)

        # ---- Zone droite : résultats
        top = ttk.Frame(right)
        top.pack(fill="both", expand=True)

        tv_frame = ttk.LabelFrame(top, text="Réserves", padding=6)
        tv_frame.pack(side="left", fill="y")

        self.reserve_tv = ttk.Treeview(tv_frame, columns=("annee", "reserve"), show="headings", height=22)
        self.reserve_tv.heading("annee", text="Année")
        self.reserve_tv.heading("reserve", text="Réserves (PRC)")
        self.reserve_tv.column("annee", width=70, anchor="center")
        self.reserve_tv.column("reserve", width=140, anchor="e")
        self.reserve_tv.pack(side="left", fill="y")

        sb = ttk.Scrollbar(tv_frame, orient="vertical", command=self.reserve_tv.yview)
        self.reserve_tv.configure(yscroll=sb.set)
        sb.pack(side="right", fill="y")

        plot_frame = ttk.LabelFrame(top, text="Courbes", padding=6)
        plot_frame.pack(side="left", fill="both", expand=True, padx=(10, 0))

        self.fig_pricing = Figure(figsize=(5.0, 3.6), dpi=100)
        # Marges pour éviter que les graduations soient coupées dans Tk
        self.fig_pricing.subplots_adjust(left=0.20, right=0.97, bottom=0.26, top=0.88)
        self.ax_pricing = self.fig_pricing.add_subplot(111)
        self.canvas_pricing = FigureCanvasTkAgg(self.fig_pricing, master=plot_frame)
        self.canvas_pricing.get_tk_widget().pack(fill="both", expand=True)

        self._on_product_change()
        self._clear_pricing_outputs()

    # ==============================================================================

    # ONGLET : Équilibre

    # ==============================================================================

    def _build_equilibre_tab(self):
        """Onglet Équilibre technique — bilan comptable 'pro' (un tableau par année).

        Le prof veut un rendu type cours : un vrai tableau ACTIF / PASSIF par année,
        pas une liste Treeview.
        """
        root = ttk.Frame(self.tab_equilibre, padding=10)
        root.pack(fill="both", expand=True)

        main = ttk.Panedwindow(root, orient="vertical")
        main.pack(fill="both", expand=True, pady=(10, 0))

        # --- (Haut) Bilans comptables par année (scroll) ---
        top_area = ttk.Frame(main)
        main.add(top_area, weight=3)

        box = ttk.LabelFrame(top_area, text=f"BILAN COMPTABLE — {self.product_var.get()}", padding=8)
        self.eq_box = box
        box.pack(fill="both", expand=True)

        # Canvas scrollable (un tableau par année)
        self.eq_canvas = tk.Canvas(box, highlightthickness=0)
        self.eq_scroll = ttk.Scrollbar(box, orient="vertical", command=self.eq_canvas.yview)
        self.eq_canvas.configure(yscrollcommand=self.eq_scroll.set)

        self.eq_inner = ttk.Frame(self.eq_canvas)
        self.eq_inner_id = self.eq_canvas.create_window((0, 0), window=self.eq_inner, anchor="nw")

        def _on_inner_config(event=None):
            self.eq_canvas.configure(scrollregion=self.eq_canvas.bbox("all"))

        def _on_canvas_config(event):
            # Ajuste la largeur du frame interne à la largeur visible
            self.eq_canvas.itemconfigure(self.eq_inner_id, width=event.width)

        self.eq_inner.bind("<Configure>", _on_inner_config)
        self.eq_canvas.bind("<Configure>", _on_canvas_config)

        # Scroll à la molette/trackpad (sans cliquer sur la barre)
        enable_canvas_mousewheel(self.eq_canvas)

        self.eq_canvas.grid(row=0, column=0, sticky="nsew")
        self.eq_scroll.grid(row=0, column=1, sticky="ns")
        box.columnconfigure(0, weight=1)
        box.rowconfigure(0, weight=1)


def _clear_equilibre_outputs(self):
        # Efface les tableaux annuels
        if hasattr(self, "eq_inner"):
            for w in list(self.eq_inner.winfo_children()):
                try:
                    w.destroy()
                except Exception:
                    pass

        # Efface le graphe
        if hasattr(self, "ax_eq"):
            self.ax_eq.clear()
            self.ax_eq.set_title("Équilibre technique — contrôle Actif/Passif")
            self.ax_eq.set_xlabel("Année")
            self.ax_eq.set_ylabel("Montant (€)")
            self.ax_eq.grid(True, axis="y", alpha=0.25)
            try:
                self.eq_canvas_plot.draw()
            except Exception:
                pass


def _update_equilibre_outputs(self, pol, table, P, V):
        """Met à jour les bilans comptables (un tableau par année) + le graphique."""
        self._clear_equilibre_outputs()

        # Si produit non géré ici
        if pol.product not in ("Temporaire Décès", "Vie Entière", "Mixte"):
            year0 = pol.issue_year
            fr = ttk.LabelFrame(self.eq_inner, text=f"Année {year0}", padding=8)
            fr.pack(fill="x", expand=False, pady=(0, 10))
            ttk.Label(fr, text="Produit non supporté dans cet onglet.").pack(anchor="w")
            return

        i_rate = float(pol.interest)
        v = 1.0 / (1.0 + i_rate)
        C = float(pol.capital)
        prem_years = int(pol.prem_years)

        years = []
        actif_total_list = []
        passif_total_list = []
        ecart_list = []

        # Styles "cours"
        header_bg = "#f3d27a"   # jaune doux
        year_bg   = "#f2f2f2"   # gris clair
        cell_bg   = "#ffffff"
        bold_font = ("Helvetica", 11, "bold")
        norm_font = ("Helvetica", 11)

        def cell(parent, r, c, text, bg=cell_bg, font=norm_font, anchor="w", span=1):
            lb = tk.Label(parent, text=text, bg=bg, font=font, anchor=anchor, padx=8, pady=6,
                          relief="solid", bd=1)
            lb.grid(row=r, column=c, columnspan=span, sticky="nsew")
            return lb

        def year_table(year, P_tp1, V_t, interets, actif_total, sinistres, reserve_fermeture, passif_total, ecart):
            # Conteneur
            wrap = tk.Frame(self.eq_inner, bg=cell_bg)
            wrap.pack(fill="x", expand=False, pady=(0, 14))

            title = tk.Label(wrap, text=f"Année {year}", bg=year_bg, font=("Helvetica", 12, "bold"),
                             anchor="w", padx=10, pady=6, relief="solid", bd=1)
            title.pack(fill="x")

            tbl = tk.Frame(wrap, bg=cell_bg)
            tbl.pack(fill="x")

            # 4 colonnes : lib_actif, val_actif, lib_passif, val_passif
            for j, w in enumerate((220, 170, 220, 170)):
                tbl.grid_columnconfigure(j, weight=1, minsize=w)

            # En-tête
            cell(tbl, 0, 0, "ACTIF", bg=header_bg, font=bold_font, anchor="center", span=2)
            cell(tbl, 0, 2, "PASSIF", bg=header_bg, font=bold_font, anchor="center", span=2)

            # Lignes (comme l'email)
            cell(tbl, 1, 0, "Prime  Pₜ₊₁", font=bold_font)
            cell(tbl, 1, 1, self._fmt_eur(P_tp1, decimals=4), anchor="e")
            cell(tbl, 1, 2, "Sinistres  Cₜ₊₁·qₓ₊ₜ", font=bold_font)
            cell(tbl, 1, 3, self._fmt_eur(sinistres, decimals=4), anchor="e")

            cell(tbl, 2, 0, "Réserves d'ouverture  Vₜ", font=bold_font)
            cell(tbl, 2, 1, self._fmt_eur(V_t, decimals=4), anchor="e")
            cell(tbl, 2, 2, "Réserves de fermeture  Vₜ₊₁·pₓ₊ₜ", font=bold_font)
            cell(tbl, 2, 3, self._fmt_eur(reserve_fermeture, decimals=4), anchor="e")

            cell(tbl, 3, 0, "Intérêts  i·(Pₜ₊₁+Vₜ)", font=bold_font)
            cell(tbl, 3, 1, self._fmt_eur(interets, decimals=4), anchor="e")
            cell(tbl, 3, 2, "", bg=cell_bg)
            cell(tbl, 3, 3, "", bg=cell_bg)

            # Totaux
            cell(tbl, 4, 0, "Total actif  (Pₜ₊₁+Vₜ)/v", bg=header_bg, font=bold_font)
            cell(tbl, 4, 1, self._fmt_eur(actif_total, decimals=4), bg=header_bg, font=bold_font, anchor="e")
            cell(tbl, 4, 2, "Total passif  (Vₜ₊₁·pₓ₊ₜ + Cₜ₊₁·qₓ₊ₜ)", bg=header_bg, font=bold_font)
            cell(tbl, 4, 3, self._fmt_eur(passif_total, decimals=4), bg=header_bg, font=bold_font, anchor="e")

            # Écart
            cell(tbl, 5, 0, "Écart (Actif − Passif)", font=bold_font, span=3)
            cell(tbl, 5, 3, self._fmt_eur(ecart, decimals=4), anchor="e")

        for t in range(len(V) - 1):
            year = pol.issue_year + t
            age_t = pol.age + t

            q = float(table.qx_at(age_t))
            p = 1.0 - q

            P_tp1 = float(P) if t < prem_years else 0.0
            V_t = float(V[t])
            V_t1 = float(V[t + 1])

            interets = (P_tp1 + V_t) * i_rate
            actif_total = (P_tp1 + V_t) / v

            sinistres = C * q
            reserve_fermeture = V_t1 * p
            passif_total = sinistres + reserve_fermeture

            ecart = actif_total - passif_total

            years.append(year)
            actif_total_list.append(actif_total)
            passif_total_list.append(passif_total)
            ecart_list.append(ecart)

            year_table(year, P_tp1, V_t, interets, actif_total, sinistres, reserve_fermeture, passif_total, ecart)

        # ---- Graphique : Actif total vs Passif total + écart ----
        if hasattr(self, "ax_eq"):
            self.ax_eq.clear()
            self.ax_eq.set_title("Équilibre technique — contrôle Actif/Passif")
            self.ax_eq.set_xlabel("Année")
            self.ax_eq.set_ylabel("Montant (€)")
            self.ax_eq.grid(True, axis="y", alpha=0.25)

            if years:
                self.ax_eq.plot(years, actif_total_list, label="Total Asset")
                self.ax_eq.plot(years, passif_total_list, label="Total Liability")
                self.ax_eq.bar(years, ecart_list, alpha=0.25, label="Actif − Passif")

                self.ax_eq.legend(loc="best")
                self.ax_eq.yaxis.set_major_formatter(FuncFormatter(lambda x, pos: f"{x:,.0f}".replace(",", " ")))
                self.ax_eq.xaxis.set_major_locator(MaxNLocator(integer=True))

            self.fig_eq.subplots_adjust(left=0.10, right=0.97, bottom=0.28, top=0.88)
            try:
                self.eq_canvas_plot.draw()
            except Exception:
                pass



# ==============================================================================



# ONGLET : Stress test



# ==============================================================================



def _build_stress_tab(self):

        # Padding global réduit pour gagner de la place (objectif : agrandir le bilan comptable)
        root = ttk.Frame(self.tab_stress, padding=6)
        root.pack(fill="both", expand=True)

        # Entête : table courante + sexe + chargement
        top = ttk.Frame(root)
        top.pack(fill="x", pady=(0, 6))
        ttk.Label(top, text="Table de mortalité: ").pack(side="left")
        ttk.Label(top, textvariable=self.table_name_var, foreground="#333").pack(side="left", padx=6)
        ttk.Label(top, text="Sexe:").pack(side="left", padx=(12, 2))
        sexe_cb = ttk.Combobox(top, textvariable=self.sexe_var, values=["Homme", "Femme"], state="readonly", width=8)
        sexe_cb.pack(side="left")
        sexe_cb.bind("<<ComboboxSelected>>", lambda e: self._set_table_by_sexe())
        ttk.Button(top, text="Charger table", command=self._choose_table).pack(side="right")

        # Paramètres (2 paramètres demandés)
        params = ttk.LabelFrame(root, text="Paramètres", padding=6)
        params.pack(fill="x")

        grid = ttk.Frame(params)
        grid.pack(fill="x")

        # Mettre les 2 entrées sur la même ligne pour gagner de la place
        row = ttk.Frame(grid)
        row.pack(fill="x", pady=2)

        ttk.Label(row, text="Choc mortalité (%) :").pack(side="left")
        ent_shock = ttk.Entry(row, textvariable=self.mort_shock_var, width=8)
        ent_shock.pack(side="left", padx=(6, 4))
        ttk.Label(row, text="ex: 10 ou -10").pack(side="left")

        ttk.Label(row, text="   Année début stress :").pack(side="left", padx=(18, 0))
        ent_year = ttk.Entry(row, textvariable=self.stress_start_year_var, width=8)
        ent_year.pack(side="left", padx=(6, 4))
        ttk.Label(row, text="ex: 2026").pack(side="left")

        btns = ttk.Frame(params)
        btns.pack(fill="x", pady=(4, 0))
        ttk.Button(btns, text="Calculer stress", command=self.on_stress).pack(side="left")

                # --- Bas : 2 visualisations (chacune avec bilan comptable + graphique) ---
        lower = ttk.Frame(root)
        lower.pack(fill="both", expand=True, pady=(6, 0))
        lower.rowconfigure(0, weight=1)
        lower.columnconfigure(0, weight=1)

        # Notebook des 2 visualisations
        # ==============================================================================
        # Notebook secondaire : Visualisations du stress test
        # ==============================================================================
        self.stress_nb = ttk.Notebook(lower)
        self.stress_nb.grid(row=0, column=0, sticky="nsew")

        # --- Visualisation 1 : Simplifiée (équilibrée, prime ajustée) ---
        # Padding léger pour maximiser la place verticale du tableau
        self.stress_tab_eq = ttk.Frame(self.stress_nb, padding=2)
        self.stress_nb.add(self.stress_tab_eq, text="Simplifié (équilibré)")

        # KPI en "barre" ultra-compacte (sans LabelFrame) pour laisser un maximum de hauteur au bilan comptable
        kpis1 = ttk.Frame(self.stress_tab_eq)
        kpis1.pack(fill="x", pady=(0, 2))

        self.stress_eq_prem_var = tk.StringVar(value="—")
        self.stress_eq_pv_prem_var = tk.StringVar(value="—")
        self.stress_eq_pv_ben_var = tk.StringVar(value="—")
        self.stress_eq_res_var = tk.StringVar(value="—")
        self.stress_eq_vt0_var = tk.StringVar(value="—")
        self.stress_eq_delta_var = tk.StringVar(value="—")

        krow = ttk.Frame(kpis1)
        krow.pack(fill="x")

        # Affichage sur 2 lignes (comme demandé) pour éviter que la barre KPI soit coupée.
        # Ligne 1 : Titre + 3 premiers blocs
        line1 = ttk.Frame(krow)
        line1.pack(fill="x")
        ttk.Label(line1, text="Bilan technique :").grid(row=0, column=0, sticky="w", padx=(0, 12))

        blocks_line1 = [
            ("Prime (ajustée à partir de t₀)", self.stress_eq_prem_var),
            ("PV Primes (à partir de t₀)", self.stress_eq_pv_prem_var),
            ("PV Prestations (à partir de t₀)", self.stress_eq_pv_ben_var),
        ]
        base_col = 1
        for j, (lab, var) in enumerate(blocks_line1):
            c_lab = base_col + j * 2
            c_val = base_col + j * 2 + 1
            line1.columnconfigure(c_lab, weight=0)
            line1.columnconfigure(c_val, weight=1, uniform="kpis")
            ttk.Label(line1, text=f"{lab} :").grid(row=0, column=c_lab, sticky="w", padx=(0, 6))
            ttk.Label(line1, textvariable=var).grid(row=0, column=c_val, sticky="w", padx=(0, 18))

        # Ligne 2 : 2 derniers blocs
        line2 = ttk.Frame(krow)
        line2.pack(fill="x", pady=(2, 0))
        ttk.Label(line2, text="").grid(row=0, column=0, sticky="w", padx=(0, 12))

        blocks_line2 = [
            ("Vₜ₀ (ancienne réserve)", self.stress_eq_vt0_var),
            ("Δ = Vₜ₀ + PV Primes − PV Prest.", self.stress_eq_delta_var),
        ]
        base_col2 = 1
        for j, (lab, var) in enumerate(blocks_line2):
            c_lab = base_col2 + j * 2
            c_val = base_col2 + j * 2 + 1
            line2.columnconfigure(c_lab, weight=0)
            line2.columnconfigure(c_val, weight=1, uniform="kpis")
            ttk.Label(line2, text=f"{lab} :").grid(row=0, column=c_lab, sticky="w", padx=(0, 6))
            ttk.Label(line2, textvariable=var).grid(row=0, column=c_val, sticky="w", padx=(0, 18))


        bilan1 = ttk.LabelFrame(
            self.stress_tab_eq,
            text=f"BILAN COMPTABLE — {self.product_var.get()} (stress — prime ajustée)",
            padding=2,
        )
        self.stress_bilan1_lf = bilan1
        # Remplit l'espace disponible : évite un tableau "trop étroit" dans l'onglet Stress test
        bilan1.pack(fill="both", expand=True, pady=(4, 0))

        # Canvas scrollable : un bilan comptable par année (même style que l'onglet Équilibre technique)
        self.stress_eq_canvas = tk.Canvas(bilan1, highlightthickness=0)
        self.stress_eq_scroll = ttk.Scrollbar(bilan1, orient="vertical", command=self.stress_eq_canvas.yview)
        self.stress_eq_canvas.configure(yscrollcommand=self.stress_eq_scroll.set)

        self.stress_eq_inner = ttk.Frame(self.stress_eq_canvas)
        self.stress_eq_inner_id = self.stress_eq_canvas.create_window((0, 0), window=self.stress_eq_inner, anchor="nw")

        def _on_inner_config_stress_eq(event=None):
            self.stress_eq_canvas.configure(scrollregion=self.stress_eq_canvas.bbox("all"))

        def _on_canvas_config_stress_eq(event):
            self.stress_eq_canvas.itemconfigure(self.stress_eq_inner_id, width=event.width)

        self.stress_eq_inner.bind("<Configure>", _on_inner_config_stress_eq)
        self.stress_eq_canvas.bind("<Configure>", _on_canvas_config_stress_eq)

        # Scroll à la molette/trackpad
        enable_canvas_mousewheel(self.stress_eq_canvas)

        self.stress_eq_canvas.pack(side="left", fill="both", expand=True)
        self.stress_eq_scroll.pack(side="right", fill="y")

        # --- Visualisation 2 : Réaliste (primes figées, pertes) ---
        self.stress_tab_real = ttk.Frame(self.stress_nb, padding=2)
        self.stress_nb.add(self.stress_tab_real, text="Réaliste (primes figées)")

        kpis2 = ttk.Frame(self.stress_tab_real)
        kpis2.pack(fill="x", pady=(0, 2))

        self.stress_real_prem_var = tk.StringVar(value="—")
        self.stress_real_pv_prem_var = tk.StringVar(value="—")
        self.stress_real_pv_ben_var = tk.StringVar(value="—")
        self.stress_real_res_var = tk.StringVar(value="—")

        krow2 = ttk.Frame(kpis2)
        krow2.pack(fill="x")
        ttk.Label(krow2, text="Bilan technique :").grid(row=0, column=0, sticky="w", padx=(0, 12))
        blocks2 = [
            ("Prime", self.stress_real_prem_var),
            ("PV Primes", self.stress_real_pv_prem_var),
            ("PV Prestations", self.stress_real_pv_ben_var),
            ("Perte/Gain", self.stress_real_res_var),
        ]
        base_col2 = 1
        for j, (lab, var) in enumerate(blocks2):
            c_lab = base_col2 + j * 2
            c_val = base_col2 + j * 2 + 1
            krow2.columnconfigure(c_lab, weight=0)
            krow2.columnconfigure(c_val, weight=1, uniform="kpis")
            ttk.Label(krow2, text=f"{lab} :").grid(row=0, column=c_lab, sticky="w", padx=(0, 6))
            ttk.Label(krow2, textvariable=var).grid(row=0, column=c_val, sticky="w", padx=(0, 18))


        bilan2 = ttk.LabelFrame(
            self.stress_tab_real,
            text=f"BILAN COMPTABLE — {self.product_var.get()} (stress — primes figées)",
            padding=2,
        )
        self.stress_bilan2_lf = bilan2
        # Remplit l'espace disponible : évite un tableau "trop étroit" dans l'onglet Stress test
        bilan2.pack(fill="both", expand=True, pady=(4, 0))

        # Canvas scrollable : un bilan comptable par année (même style que l'onglet Équilibre technique)
        self.stress_real_canvas = tk.Canvas(bilan2, highlightthickness=0)
        self.stress_real_scroll = ttk.Scrollbar(bilan2, orient="vertical", command=self.stress_real_canvas.yview)
        self.stress_real_canvas.configure(yscrollcommand=self.stress_real_scroll.set)

        self.stress_real_inner = ttk.Frame(self.stress_real_canvas)
        self.stress_real_inner_id = self.stress_real_canvas.create_window((0, 0), window=self.stress_real_inner, anchor="nw")

        def _on_inner_config_stress_real(event=None):
            self.stress_real_canvas.configure(scrollregion=self.stress_real_canvas.bbox("all"))

        def _on_canvas_config_stress_real(event):
            self.stress_real_canvas.itemconfigure(self.stress_real_inner_id, width=event.width)

        self.stress_real_inner.bind("<Configure>", _on_inner_config_stress_real)
        self.stress_real_canvas.bind("<Configure>", _on_canvas_config_stress_real)

        # Scroll à la molette/trackpad
        enable_canvas_mousewheel(self.stress_real_canvas)

        self.stress_real_canvas.pack(side="left", fill="both", expand=True)
        self.stress_real_scroll.pack(side="right", fill="y")

        self._clear_stress_outputs()






def on_stress(self):
    try:
        self._require_table()
        pol = self._current_input()
        if hasattr(self, 'retour_adj_lf'):
            try:
                self.retour_adj_lf.configure(text=f"BILAN COMPTABLE — {pol.product} (retour à l'équilibre — prime ajustée)")
            except Exception:
                pass
        if hasattr(self, 'stress_bilan1_lf'):
            try:
                self.stress_bilan1_lf.configure(text=f"BILAN COMPTABLE — {pol.product} (stress — prime ajustée)")
            except Exception:
                pass
        if hasattr(self, 'stress_bilan2_lf'):
            try:
                self.stress_bilan2_lf.configure(text=f"BILAN COMPTABLE — {pol.product} (stress — primes figées)")
            except Exception:
                pass
        table = self.table

        # Horizon
        if pol.product in ("Vie Entière", "Rentes"):
            if table.omega is None:
                raise ValueError("Table sans omega.")
            horizon = min(60, max(5, table.omega - pol.age))
        else:
            horizon = max(0, pol.term_years)

        mort_shock_pct = float(self.mort_shock_var.get())
        mort_shock = mort_shock_pct / 100.0
        stress_start_year = self._parse_int(self.stress_start_year_var.get(), "année début stress")

        # Contrôle : l'année de début de stress doit tomber dans l'horizon projeté
        # (sinon le stress ne s'applique jamais et l'affichage devient trompeur)
        start_year = int(pol.issue_year)
        end_year = start_year + int(horizon) - 1 if int(horizon) > 0 else start_year
        if int(stress_start_year) < start_year or int(stress_start_year) > end_year:
            raise ValueError(
                f"Année début stress ({stress_start_year}) hors période du contrat "
                f"({start_year}–{end_year})."
            )

        # Base
        prem_base = net_premium(pol, table, horizon=horizon)
        V_base = reserve_series(pol, table, horizon=horizon)

        # Stress table (style Excel) : choc appliqué dès la 1ère année de projection
        # qx_stress = qx * (1 + s) sur toute la période (pas de "bascule" sur un âge)
        k = 1.0 + mort_shock
        stressed_table = self._make_stressed_table(table, k, age_switch=None)

        # Année à partir de laquelle on applique un stress *sur les réserves* (V_t)
        # (en pratique : on majore V_t à partir de t0, ce qui peut créer un déséquilibre Actif/Passif
        # si les primes restent figées — exactement l'effet recherché dans le stress des réserves)
        t0 = max(0, int(stress_start_year) - int(pol.issue_year))


        stressed_pol = PolicyInput(
            product=pol.product,
            sex=pol.sex,
            age=pol.age,
            prem_years=pol.prem_years,
            term_years=pol.term_years,
            interest=float(pol.interest),
            capital=pol.capital,
            issue_year=pol.issue_year,
        )

        # --- Visualisation 1 (simplifiée — équilibrée) ---
        # Interprétation Excel : au moment du stress (t0), la prime se met à jour automatiquement
        # de façon à conserver l'équilibre (Actif−Passif = 0) sur toutes les années, y compris la dernière.
        # La mise à jour intervient à partir de t0 (pas avant).
        remaining_old_res = float(V_base[t0]) if (0 <= t0 < len(V_base)) else float(V_base[-1] if V_base else 0.0)

        def _pv_benefits_from_t0(p: PolicyInput, tab: MortalityTable, t0_: int, horizon_: int) -> float:
            """PV des prestations au temps t0 (conditionnellement à la survie jusqu'à t0)."""
            x0 = int(p.age) + int(t0_)
            i0 = float(p.interest)
            v0 = _v(i0)
            C0 = float(p.capital)

            if p.product in ("Temporaire Décès", "Vie Entière"):
                n_rem = max(0, int(horizon_) - int(t0_))
                pv = 0.0
                surv = 1.0
                for s in range(n_rem):
                    q = float(tab.qx_at(x0 + s))
                    pv += C0 * surv * q * (v0 ** (s + 1))  # décès fin d'année
                    surv *= (1.0 - q)
                return pv

            if p.product == "Mixte":
                n_total = max(0, int(horizon_))
                n_rem = max(0, n_total - int(t0_))
                pv = 0.0
                surv = 1.0
                # Composante décès
                for s in range(max(0, n_rem - 1)):
                    q = float(tab.qx_at(x0 + s))
                    pv += C0 * surv * q * (v0 ** (s + 1))
                    surv *= (1.0 - q)
                # Capital en cas de survie à l'échéance
                if n_rem > 0:
                    pv += C0 * surv * (v0 ** n_rem)
                return pv

            # Produit non géré ici
            return 0.0

        def _pv_prem_unit_from_t0(p: PolicyInput, tab: MortalityTable, t0_: int) -> float:
            """PV au temps t0 d'une prime unitaire payée d'avance sur les années restantes."""
            x0 = int(p.age) + int(t0_)
            i0 = float(p.interest)
            v0 = _v(i0)
            m0 = max(0, int(p.prem_years) - int(t0_))
            pv = 0.0
            surv = 1.0
            for s in range(m0):
                pv += 1.0 * surv * (v0 ** s)  # prime d'avance
                q = float(tab.qx_at(x0 + s))
                surv *= (1.0 - q)
            return pv

        pv_ben_t0 = _pv_benefits_from_t0(stressed_pol, stressed_table, t0, int(horizon))
        pv_prem_unit_t0 = _pv_prem_unit_from_t0(stressed_pol, stressed_table, t0)

        if pv_prem_unit_t0 <= 0:
            prem_adj = float(prem_base)
        else:
            # Prime ajustée appliquée uniquement à partir de t0
            prem_adj = (pv_ben_t0 - remaining_old_res) / pv_prem_unit_t0

        # Réserves: avant t0 on garde la trajectoire base, puis on projette sous stress avec la prime ajustée.
        V_adj = list(V_base[:t0 + 1]) if len(V_base) >= (t0 + 1) else list(V_base)
        V_t = float(V_adj[t0]) if (0 <= t0 < len(V_adj)) else remaining_old_res
        i_rate = float(stressed_pol.interest)
        for t in range(int(t0), int(horizon)):
            age_t = int(stressed_pol.age) + int(t)
            q = float(stressed_table.qx_at(age_t))
            p_surv = 1.0 - q
            # Prime ajustée seulement après t0 (et uniquement pendant la période de paiement)
            P_tp1 = float(prem_adj) if (int(t) >= int(t0) and int(t) < int(stressed_pol.prem_years)) else 0.0
            if p_surv <= 0:
                V_next = 0.0
            else:
                V_next = ((P_tp1 + V_t) * (1.0 + i_rate) - float(stressed_pol.capital) * q) / p_surv
            V_adj.append(V_next)
            V_t = V_next

        # --- Visualisation 2 (réaliste — primes figées) ---
        # Excel: le bilan est à l'équilibre sur toutes les années SAUF la dernière (déficit observé),
        # car en dernière année la réserve terminale doit être 0 (contrat échu) alors que la prime n'a pas été ajustée.
        V_real = list(V_base[:t0 + 1]) if len(V_base) >= (t0 + 1) else list(V_base)
        V_t = float(V_real[t0]) if (0 <= t0 < len(V_real)) else remaining_old_res
        for t in range(int(t0), int(horizon)):
            age_t = int(stressed_pol.age) + int(t)
            q = float(stressed_table.qx_at(age_t))
            p_surv = 1.0 - q
            P_tp1 = float(prem_base) if int(t) < int(stressed_pol.prem_years) else 0.0
            if p_surv <= 0:
                V_next = 0.0
            else:
                V_next = ((P_tp1 + V_t) * (1.0 + i_rate) - float(stressed_pol.capital) * q) / p_surv
            V_real.append(V_next)
            V_t = V_next




        def _pv_premiums_0(p: PolicyInput, tab: MortalityTable, P: float) -> float:
            x = int(p.age)
            i = float(p.interest)
            m = max(0, int(p.prem_years))
            return float(P) * float(annuity_due(tab, x, m, i))

        # PV (au temps t0) — cohérent avec l'affichage Excel (bilans affichés à partir de l'année de stress)
        pv_ben_eq = float(pv_ben_t0)
        pv_prem_adj = float(prem_adj) * float(pv_prem_unit_t0)

        # Mode "Réaliste (primes figées)" : mêmes prestations futures (au temps t0) mais primes non ajustées
        pv_ben_real = float(pv_ben_t0)
        pv_prem_fixed = float(prem_base) * float(pv_prem_unit_t0)

        self.stress_eq_prem_var.set(fmt_eur(prem_adj))
        self.stress_eq_pv_prem_var.set(fmt_eur(pv_prem_adj))
        self.stress_eq_pv_ben_var.set(fmt_eur(pv_ben_eq))
        self.stress_eq_vt0_var.set(fmt_eur(remaining_old_res))
        # Cohérence Excel : Vₜ₀ + PV(Primes) = PV(Prestations)  ⇔  Δ ≈ 0
        self.stress_eq_delta_var.set(fmt_eur(remaining_old_res + pv_prem_adj - pv_ben_eq))

        self.stress_real_prem_var.set(fmt_eur(prem_base))
        self.stress_real_pv_prem_var.set(fmt_eur(pv_prem_fixed))
        self.stress_real_pv_ben_var.set(fmt_eur(pv_ben_real))
        self.stress_real_res_var.set(fmt_eur(pv_prem_fixed - pv_ben_real))


        # --- Bilans comptables : même forme que le nouveau tableau de l'onglet Équilibre technique (un bloc par année) ---
        def _render_bilans(parent, p: PolicyInput, tab: MortalityTable, P_annuel: float, V_series, q_func=None, terminal_zero_last=False, start_t: int = 0):
            # Nettoyage
            for w in list(parent.winfo_children()):
                try:
                    w.destroy()
                except Exception:
                    pass

            # Si produit non géré ici
            if p.product not in ("Temporaire Décès", "Vie Entière", "Mixte"):
                fr = ttk.LabelFrame(parent, text=f"Année {p.issue_year}", padding=8)
                fr.pack(fill="x", expand=False, pady=(0, 10))
                ttk.Label(fr, text=f"BILAN COMPTABLE — {self.product_var.get()} (Bilan comptable non applicable pour ce produit.)").pack(anchor="w")
                return

            i_rate = float(p.interest)
            v = 1.0 / (1.0 + i_rate)
            C = float(p.capital)
            prem_years = int(p.prem_years)

            # Styles (identiques à l'onglet Équilibre technique)
            header_bg = "#f3d27a"
            year_bg   = "#f2f2f2"
            cell_bg   = "#ffffff"
            bold_font = ("Helvetica", 11, "bold")
            norm_font = ("Helvetica", 11)

            def cell(parent2, r, c, text2, bg=cell_bg, font=norm_font, anchor="w", span=1):
                lb = tk.Label(parent2, text=text2, bg=bg, font=font, anchor=anchor, padx=8, pady=6,
                              relief="solid", bd=1)
                lb.grid(row=r, column=c, columnspan=span, sticky="nsew")
                return lb

            def year_table(year, P_tp1, V_t, interets, actif_total, sinistres, reserve_fermeture, passif_total, ecart):
                wrap = tk.Frame(parent, bg=cell_bg)
                wrap.pack(fill="x", expand=False, pady=(0, 14))

                title = tk.Label(wrap, text=f"Année {year}", bg=year_bg, font=("Helvetica", 12, "bold"),
                                 anchor="w", padx=10, pady=6, relief="solid", bd=1)
                title.pack(fill="x")

                tbl = tk.Frame(wrap, bg=cell_bg)
                tbl.pack(fill="x")

                # Colonnes plus larges pour une meilleure lisibilité (surtout sur écrans > 13")
                # et répartition uniforme quand la fenêtre s'agrandit.
                for j, w in enumerate((320, 240, 320, 240)):
                    tbl.grid_columnconfigure(j, weight=1, minsize=w, uniform="bilan")

                cell(tbl, 0, 0, "ACTIF", bg=header_bg, font=bold_font, anchor="center", span=2)
                cell(tbl, 0, 2, "PASSIF", bg=header_bg, font=bold_font, anchor="center", span=2)

                cell(tbl, 1, 0, "Prime  Pₜ₊₁", font=bold_font)
                cell(tbl, 1, 1, self._fmt_eur(P_tp1, decimals=4), anchor="e")
                cell(tbl, 1, 2, "Sinistres  Cₜ₊₁·qₓ₊ₜ", font=bold_font)
                cell(tbl, 1, 3, self._fmt_eur(sinistres, decimals=4), anchor="e")

                cell(tbl, 2, 0, "Réserves d'ouverture  Vₜ", font=bold_font)
                cell(tbl, 2, 1, self._fmt_eur(V_t, decimals=4), anchor="e")
                cell(tbl, 2, 2, "Réserves de fermeture  Vₜ₊₁·pₓ₊ₜ", font=bold_font)
                cell(tbl, 2, 3, self._fmt_eur(reserve_fermeture, decimals=4), anchor="e")

                cell(tbl, 3, 0, "Intérêts  i·(Pₜ₊₁+Vₜ)", font=bold_font)
                cell(tbl, 3, 1, self._fmt_eur(interets, decimals=4), anchor="e")
                cell(tbl, 3, 2, "", bg=cell_bg)
                cell(tbl, 3, 3, "", bg=cell_bg)

                cell(tbl, 4, 0, "Total actif  (Pₜ₊₁+Vₜ)/v", bg=header_bg, font=bold_font)
                cell(tbl, 4, 1, self._fmt_eur(actif_total, decimals=4), bg=header_bg, font=bold_font, anchor="e")
                cell(tbl, 4, 2, "Total passif  (Vₜ₊₁·pₓ₊ₜ + Cₜ₊₁·qₓ₊ₜ)", bg=header_bg, font=bold_font)
                cell(tbl, 4, 3, self._fmt_eur(passif_total, decimals=4), bg=header_bg, font=bold_font, anchor="e")

                cell(tbl, 5, 0, "Écart (Actif − Passif)", font=bold_font, span=3)
                cell(tbl, 5, 3, self._fmt_eur(ecart, decimals=4), anchor="e")

            # Horizon (nombre de pas annuels) : V_series contient V_0, ..., V_H
            # donc il y a H années affichables (t=0,...,H-1).
            H = max(0, len(V_series) - 1)

            for t in range(max(0,int(start_t)), H):
                year = int(p.issue_year) + t
                age_t = int(p.age) + t

                q = float(q_func(t, age_t)) if q_func is not None else float(tab.qx_at(age_t))
                pr = 1.0 - q

                P_tp1 = float(P_annuel) if t < prem_years else 0.0
                V_t = float(V_series[t])
                V_t1 = float(V_series[t + 1])

                # Convention d'affichage (comme dans Excel) : on force la réserve finale à 0
                # sur la dernière année affichée.
                if bool(terminal_zero_last) and int(t) == int(H) - 1:
                    V_t1 = 0.0

                interets = (P_tp1 + V_t) * i_rate
                actif_total = (P_tp1 + V_t) / v

                sinistres = C * q
                reserve_fermeture = 0.0 if (terminal_zero_last and t == (len(V_series) - 2)) else (V_t1 * pr)
                passif_total = sinistres + reserve_fermeture

                ecart = actif_total - passif_total

                year_table(year, P_tp1, V_t, interets, actif_total, sinistres, reserve_fermeture, passif_total, ecart)

        if hasattr(self, "stress_eq_inner"):
            _render_bilans(self.stress_eq_inner, stressed_pol, stressed_table, prem_adj, V_adj, start_t=int(t0), terminal_zero_last=False)
        if hasattr(self, "stress_real_inner"):
            _render_bilans(self.stress_real_inner, stressed_pol, stressed_table, prem_base, V_real,
                          q_func=(lambda t, age_t: float(table.qx_at(age_t)) if t < t0 else float(stressed_table.qx_at(age_t))),
                          terminal_zero_last=True, start_t=int(t0))



        # Cache du scénario "réaliste" pour le module Retour à l'équilibre
        # (permet de repartir du bilan comptable du stress test réaliste)
        self._stress_real_cache = {
            "computed_at": __import__("time").time(),
            "signature": (
                stressed_pol.product, stressed_pol.sex, int(stressed_pol.age),
                int(stressed_pol.prem_years), int(stressed_pol.term_years),
                float(stressed_pol.interest), float(stressed_pol.capital), int(stressed_pol.issue_year),
                int(horizon), float(mort_shock_pct), int(stress_start_year)
            ),
            "V_real": list(V_real),
            "t0": int(t0),
            "horizon": int(horizon),
            "prem_base": float(prem_base),
            "mort_shock_pct": float(mort_shock_pct),
            "stress_start_year": int(stress_start_year),
        }

# (Graphiques supprimés dans Stress test : on affiche uniquement les bilans comptables)

        self.nb.select(self.tab_stress)

    except Exception as e:
        messagebox.showerror("Erreur", str(e))





def on_validate(self):
    """Valide les paramètres de tarification, calcule prime/réserves et met à jour tableau + graphique."""
    try:
        pol = self._current_input()
        table = self.table

        # Horizon de calcul/affichage
        if pol.product in ("Vie Entière", "Rentes"):
            if table.omega is None:
                raise ValueError("Table sans omega.")
            horizon = max(0, min(60, table.omega - pol.age))
            if horizon == 0:
                raise ValueError("Horizon nul (âge trop élevé par rapport à ω).")
        else:
            horizon = max(0, pol.term_years)
            if horizon == 0:
                raise ValueError("Durée du contrat nulle : veuillez saisir une durée > 0.")

        P = net_premium(pol, table, horizon=horizon)
        V = reserve_series(pol, table, horizon=horizon)

        # mémoriser le scénario de base pour le stress test
        self._last_pol = pol
        self._last_horizon = horizon
        self._last_V = V
        self._clear_stress_outputs()

        # Tableau des réserves
        for i in self.reserve_tv.get_children():
            self.reserve_tv.delete(i)

        for t, vt in enumerate(V):
            year = pol.issue_year + t
            self.reserve_tv.insert("", "end", values=(year, self._fmt_eur(vt, decimals=4)))

        # Mise à jour de l'onglet Équilibre technique
        if hasattr(self, "eq_box"):
            try:
                self.eq_box.configure(text=f"BILAN COMPTABLE — {pol.product}")
            except Exception:
                pass
        if hasattr(self, "_update_equilibre_outputs"):
            self._update_equilibre_outputs(pol, table, P, V)

        years = [pol.issue_year + t for t in range(len(V))]

        # Graphique
        self.ax_pricing.clear()
        self.ax_pricing.plot(years, V, label="Réserves (PRC)")
        prem_series = [P if t < pol.prem_years else np.nan for t in range(len(years))]
        self.ax_pricing.plot(years, prem_series, label="Prime annuelle (nette)")

        if pol.product == "Temporaire Décès" and len(V) >= 2:
            nat = natural_premium_series_term(pol, table, horizon=len(V) - 1)
            self.ax_pricing.plot(years[:-1], nat, label="Prime naturelle (esp.)")

        self.ax_pricing.set_title("Réserves, prime annuelle et prime naturelle")
        self.ax_pricing.set_xlabel("Année")
        self.ax_pricing.set_ylabel("Montant en euros")

        # Axe X: afficher des années entières (pas de virgules)
        self.ax_pricing.xaxis.set_major_locator(MaxNLocator(integer=True))
        self.ax_pricing.xaxis.set_major_formatter(FuncFormatter(lambda x, pos: f"{int(round(x))}"))

        # Axe Y: nombres en style FR (sans symbole €)
        self.ax_pricing.yaxis.set_major_formatter(FuncFormatter(lambda y, pos: self._fmt_number_fr(y)))

        self.ax_pricing.tick_params(axis="x", rotation=45)
        self.ax_pricing.legend(loc="best")

        # Marges (appliquées à chaque tracé) pour éviter toute découpe dans Tk
        self.fig_pricing.subplots_adjust(left=0.20, right=0.97, bottom=0.26, top=0.88)
        self.canvas_pricing.draw()

    except Exception as e:
        messagebox.showerror("Erreur", str(e))





def render_bilans_like(self, parent, pol: PolicyInput, table: MortalityTable, V_series, q_func, premium_func, terminal_zero_last: bool = False, start_t: int = 0):
    """Rendu des bilans comptables année par année (même convention que l'onglet Équilibre technique).

    - premium_func(t)->P_tp1 (prime de l'année t, 0 si hors paiement)
    - q_func(t, age_t)->q_{x+t}
    - V_series: liste [V_0, ..., V_H]
    """
    # Nettoyage
    for w in list(parent.winfo_children()):
        try:
            w.destroy()
        except Exception:
            pass

    if pol.product not in ("Temporaire Décès", "Vie Entière", "Mixte"):
        year0 = int(pol.issue_year)
        fr = ttk.LabelFrame(parent, text=f"Année {year0}", padding=8)
        fr.pack(fill="x", expand=False, pady=(0, 10))
        ttk.Label(fr, text="Produit non supporté dans ce bilan comptable.").pack(anchor="w")
        return

    i_rate = float(pol.interest)
    v = 1.0 / (1.0 + i_rate)
    C = float(pol.capital)

    header_bg = "#f3d27a"
    year_bg   = "#f2f2f2"
    cell_bg   = "#ffffff"
    bold_font = ("Helvetica", 11, "bold")
    norm_font = ("Helvetica", 11)

    def cell(parent2, r, c, text, bg=cell_bg, font=norm_font, anchor="w", span=1):
        lb = tk.Label(parent2, text=text, bg=bg, font=font, anchor=anchor, padx=8, pady=6,
                      relief="solid", bd=1)
        lb.grid(row=r, column=c, columnspan=span, sticky="nsew")
        return lb

    def year_table(year, P_tp1, V_t, interets, actif_total, sinistres, reserve_fermeture, passif_total, ecart):
        wrap = tk.Frame(parent, bg=cell_bg)
        wrap.pack(fill="x", expand=False, pady=(0, 14))

        title = tk.Label(
            wrap, text=f"Année {year}", bg=year_bg, font=("Helvetica", 12, "bold"),
            anchor="w", padx=10, pady=6, relief="solid", bd=1
        )
        title.pack(fill="x")

        tbl = tk.Frame(wrap, bg=cell_bg)
        tbl.pack(fill="x")

        # même largeur de colonnes que l'onglet Équilibre technique
        for j, w in enumerate((220, 170, 220, 170)):
            tbl.grid_columnconfigure(j, weight=1, minsize=w)

        cell(tbl, 0, 0, "ACTIF", bg=header_bg, font=bold_font, anchor="center", span=2)
        cell(tbl, 0, 2, "PASSIF", bg=header_bg, font=bold_font, anchor="center", span=2)

        cell(tbl, 1, 0, "Prime  Pₜ₊₁", font=bold_font)
        cell(tbl, 1, 1, self._fmt_eur(P_tp1, decimals=4), anchor="e")
        cell(tbl, 1, 2, "Sinistres  Cₜ₊₁·qₓ₊ₜ", font=bold_font)
        cell(tbl, 1, 3, self._fmt_eur(sinistres, decimals=4), anchor="e")

        cell(tbl, 2, 0, "Réserves d'ouverture  Vₜ", font=bold_font)
        cell(tbl, 2, 1, self._fmt_eur(V_t, decimals=4), anchor="e")
        cell(tbl, 2, 2, "Réserves de fermeture  Vₜ₊₁·pₓ₊ₜ", font=bold_font)
        cell(tbl, 2, 3, self._fmt_eur(reserve_fermeture, decimals=4), anchor="e")

        cell(tbl, 3, 0, "Intérêts  i·(Pₜ₊₁+Vₜ)", font=bold_font)
        cell(tbl, 3, 1, self._fmt_eur(interets, decimals=4), anchor="e")
        cell(tbl, 3, 2, "", bg=cell_bg)
        cell(tbl, 3, 3, "", bg=cell_bg)

        cell(tbl, 4, 0, "Total actif  (Pₜ₊₁+Vₜ)/v", bg=header_bg, font=bold_font)
        cell(tbl, 4, 1, self._fmt_eur(actif_total, decimals=4), bg=header_bg, font=bold_font, anchor="e")
        cell(tbl, 4, 2, "Total passif  (Vₜ₊₁·pₓ₊ₜ + Cₜ₊₁·qₓ₊ₜ)", bg=header_bg, font=bold_font)
        cell(tbl, 4, 3, self._fmt_eur(passif_total, decimals=4), bg=header_bg, font=bold_font, anchor="e")

        cell(tbl, 5, 0, "Écart (Actif − Passif)", font=bold_font, span=3)
        cell(tbl, 5, 3, self._fmt_eur(ecart, decimals=4), anchor="e")

    H = max(0, len(V_series) - 1)
    start_t = max(0, min(int(start_t), H))
    for t in range(start_t, H):
        year = int(pol.issue_year) + t
        age_t = int(pol.age) + t

        q = float(q_func(t, age_t)) if q_func is not None else float(table.qx_at(age_t))
        pr = 1.0 - q

        P_tp1 = float(premium_func(t)) if premium_func is not None else 0.0
        V_t = float(V_series[t])
        V_t1 = float(V_series[t + 1])

        if bool(terminal_zero_last) and int(t) == int(H) - 1:

            V_t1 = 0.0

        interets = (P_tp1 + V_t) * i_rate
        actif_total = (P_tp1 + V_t) / v
        sinistres = C * q
        reserve_fermeture = V_t1 * pr
        passif_total = sinistres + reserve_fermeture
        ecart = actif_total - passif_total

        year_table(year, P_tp1, V_t, interets, actif_total, sinistres, reserve_fermeture, passif_total, ecart)


# ==============================================================================


# ONGLET : Retour à l'équilibre


# ==============================================================================


def _build_retour_tab(self):
    """Onglet : Retour à l'équilibre.

    Objectif :
    - Le stress (mortalité) commence à une année choisie (année calendaire).
    - On conserve la prime initiale avant le stress, puis on calcule une
      nouvelle prime (constante) à partir de l'année de stress afin de
      rétablir l'équivalence prospective à cette date.
    """
    root = ttk.Frame(self.tab_retour, padding=10)
    root.pack(fill="both", expand=True)

    # Entête : table courante + sexe + chargement
    top = ttk.Frame(root)
    top.pack(fill="x", pady=(0, 8))
    ttk.Label(top, text="Table de mortalité: ").pack(side="left")
    ttk.Label(top, textvariable=self.table_name_var, foreground="#333").pack(side="left", padx=6)
    ttk.Label(top, text="Sexe:").pack(side="left", padx=(12, 2))
    sexe_cb = ttk.Combobox(top, textvariable=self.sexe_var, values=["Homme", "Femme"], state="readonly", width=8)
    sexe_cb.pack(side="left")
    sexe_cb.bind("<<ComboboxSelected>>", lambda e: self._set_table_by_sexe())
    ttk.Button(top, text="Charger table", command=self._choose_table).pack(side="right")

    upper = ttk.Frame(root)
    upper.pack(fill="x")

    params = ttk.LabelFrame(upper, text="Paramètres", padding=10)
    params.pack(side="left", fill="x", expand=True)

    grid = ttk.Frame(params)
    grid.pack(fill="x")
    self._add_labeled_entry(grid, "Choc mortalité (%) :", self.mort_shock_var, "ex: 10 ou -10")
    self._add_labeled_entry(grid, "Année début stress :", self.stress_start_year_var, "ex: 2026")

    btns = ttk.Frame(params)
    btns.pack(fill="x", pady=(8, 0))
    ttk.Button(btns, text="Calculer prime d'équilibre", command=self.on_retour_equilibre).pack(side="left")
    # Indication de la source de calcul (cache du stress test réaliste)
    self.retour_source_var = tk.StringVar(value="Source : —")
    ttk.Label(btns, textvariable=self.retour_source_var, foreground="#555").pack(side="left", padx=(12, 0))

    res = ttk.LabelFrame(upper, text="Résultats", padding=10)
    res.pack(side="left", fill="x", padx=(10, 0))

    self.retour_prem_avant_var = tk.StringVar(value="—")
    self.retour_prem_apres_var = tk.StringVar(value="—")
    self.retour_prem_delta_var = tk.StringVar(value="—")
    self.retour_perte_init_var = tk.StringVar(value="—")
    self.retour_t0_var = tk.StringVar(value="—")
    # Détails Excel (Equilibrium_Back_ATDD)
    self.retour_loss_terminal_var = tk.StringVar(value="—")
    self.retour_pv_remaining_var = tk.StringVar(value="—")
    self.retour_spread_var = tk.StringVar(value="—")

    line = ttk.Frame(res)
    line.pack(fill="x")
    ttk.Label(line, text="Année de bascule (t₀) :").grid(row=0, column=0, sticky="w")
    ttk.Label(line, textvariable=self.retour_t0_var).grid(row=0, column=1, sticky="w", padx=8)

    ttk.Label(line, text="Prime annuelle avant stress :").grid(row=1, column=0, sticky="w")
    ttk.Label(line, textvariable=self.retour_prem_avant_var).grid(row=1, column=1, sticky="w", padx=8)

    ttk.Label(line, text="Prime annuelle après stress :").grid(row=1, column=2, sticky="w", padx=(20, 0))
    ttk.Label(line, textvariable=self.retour_prem_apres_var).grid(row=1, column=3, sticky="w", padx=8)

    # Surprime sur la ligne suivante (sinon coupé sur petites largeurs)
    ttk.Label(line, text="Surprime (après − avant) :").grid(row=2, column=2, sticky="w", padx=(20, 0))
    ttk.Label(line, textvariable=self.retour_prem_delta_var).grid(row=2, column=3, sticky="w", padx=8)

    ttk.Label(line, text="Perte initiale (Actif−Passif) :").grid(row=2, column=0, sticky="w")
    ttk.Label(line, textvariable=self.retour_perte_init_var).grid(row=2, column=1, sticky="w", padx=8)

    # Détails (comme Excel Equilibrium_Back_ATDD)
    ttk.Label(line, text="Perte terminale (déficit final) :").grid(row=3, column=0, sticky="w")
    ttk.Label(line, textvariable=self.retour_loss_terminal_var).grid(row=3, column=1, sticky="w", padx=8)
    ttk.Label(line, text="PV primes restantes (annuité d’avance) :").grid(row=3, column=2, sticky="w", padx=(20, 0))
    ttk.Label(line, textvariable=self.retour_pv_remaining_var).grid(row=3, column=3, sticky="w", padx=8)
    ttk.Label(line, text="Spread (surprime unitaire) :").grid(row=4, column=2, sticky="w", padx=(20, 0))
    ttk.Label(line, textvariable=self.retour_spread_var).grid(row=4, column=3, sticky="w", padx=8)

    # Bas : grands tableaux (même forme que Équilibre technique / Stress test)
    lower = ttk.Frame(root)
    lower.pack(fill="both", expand=True, pady=(10, 0))
    lower.rowconfigure(0, weight=1)
    lower.columnconfigure(0, weight=1)

    table_box = ttk.Frame(lower, padding=6)
    table_box.grid(row=0, column=0, sticky="nsew")
    table_box.rowconfigure(0, weight=1)
    table_box.columnconfigure(0, weight=1)

    # Un seul bilan : retour à l'équilibre (prime ajustée)
    self.retour_tab_adj = ttk.Frame(table_box, padding=2)
    self.retour_tab_adj.grid(row=0, column=0, sticky="nsew")
    self.retour_tab_adj.rowconfigure(0, weight=1)
    self.retour_tab_adj.columnconfigure(0, weight=1)

    def _mk_scroll_bilan(container, title: str, prefix: str):
        lf = ttk.LabelFrame(container, text=title, padding=2)
        lf.grid(row=0, column=0, sticky="nsew")

        canvas = tk.Canvas(lf, highlightthickness=0)
        scroll = ttk.Scrollbar(lf, orient="vertical", command=canvas.yview)
        canvas.configure(yscrollcommand=scroll.set)

        inner = ttk.Frame(canvas)
        inner_id = canvas.create_window((0, 0), window=inner, anchor="nw")

        def _on_inner_config(_evt=None):
            canvas.configure(scrollregion=canvas.bbox("all"))

        def _on_canvas_config(evt):
            canvas.itemconfigure(inner_id, width=evt.width)

        inner.bind("<Configure>", _on_inner_config)
        canvas.bind("<Configure>", _on_canvas_config)

        enable_canvas_mousewheel(canvas)

        canvas.grid(row=0, column=0, sticky="nsew")
        scroll.grid(row=0, column=1, sticky="ns")
        lf.columnconfigure(0, weight=1)
        lf.rowconfigure(0, weight=1)

        setattr(self, f"{prefix}_canvas", canvas)
        setattr(self, f"{prefix}_inner", inner)
        setattr(self, f"{prefix}_lf", lf)

    _mk_scroll_bilan(
        self.retour_tab_adj,
        f"BILAN COMPTABLE — {self.product_var.get()} (retour à l'équilibre — prime ajustée)",
        "retour_adj",
    )


def on_retour_equilibre(self):
    try:
        self._require_table()
        pol = self._current_input()
        table = self.table

        # Horizon
        if pol.product in ("Vie Entière", "Rentes"):
            if table.omega is None:
                raise ValueError("Table sans omega.")
            horizon = min(60, max(5, table.omega - pol.age))
        else:
            horizon = max(0, pol.term_years)

        mort_shock_pct = float(self.mort_shock_var.get())
        mort_shock = mort_shock_pct / 100.0
        stress_start_year = self._parse_int(self.stress_start_year_var.get(), "année début stress")

        # Contrôle : l'année de début de stress doit tomber dans l'horizon projeté
        # (sinon le stress ne s'applique jamais et l'affichage devient trompeur)
        start_year = int(pol.issue_year)
        end_year = start_year + int(horizon) - 1 if int(horizon) > 0 else start_year
        if int(stress_start_year) < start_year or int(stress_start_year) > end_year:
            raise ValueError(
                f"Année début stress ({stress_start_year}) hors période du contrat "
                f"({start_year}–{end_year})."
            )

        t0 = max(0, int(stress_start_year) - int(pol.issue_year))
        age_switch = int(pol.age) + t0

        k = 1.0 + mort_shock
        table_switch = self._make_stressed_table(table, k, age_switch=age_switch)

        # Prime initiale (avant stress)
        P0 = net_premium(pol, table, horizon=horizon)

        # Réserve de départ au temps t0 : on doit repartir du BILAN COMPTABLE "Stress test réaliste"
        # Si le Stress test réaliste a été lancé, on réutilise la trajectoire V_real déjà calculée.
        # Sinon, on la recalcule (prime figée à P0) avec la même logique comptable que l'onglet Stress.
        V_real_cache = None
        cache = getattr(self, "_stress_real_cache", None)
        # Vérifie que le cache correspond au scénario courant.
        expected_signature = (
            pol.product, pol.sex, int(pol.age),
            int(pol.prem_years), int(pol.term_years),
            float(pol.interest), float(pol.capital), int(pol.issue_year),
            int(horizon), float(mort_shock_pct), int(stress_start_year)
        )

        cache_ok = False
        if isinstance(cache, dict) and cache.get("signature") == expected_signature:
            cache_ok = True

        if not cache_ok:
            # Avertissement : on continue en recalculant (fallback) mais on indique clairement que ce n'est pas basé sur le cache.
            try:
                messagebox.showwarning(
                    "Avertissement",
                    "Le stress test réaliste n'a pas été lancé (ou ne correspond pas aux paramètres actuels).\n"
                    "Le calcul du retour à l'équilibre va être refait sans le cache. "
                    "Pour une cohérence parfaite, lance d'abord : Stress test → tableau réaliste."
                )
            except Exception:
                pass
            if hasattr(self, "retour_source_var"):
                self.retour_source_var.set("Source : recalcul (cache indisponible)")
        else:
            if hasattr(self, "retour_source_var"):
                self.retour_source_var.set("Source : Stress test réaliste")

        if isinstance(cache, dict):
            try:
                if int(cache.get("horizon", -999)) == int(horizon) and int(cache.get("t0", -999)) == int(t0):
                    Vcand = cache.get("V_real")
                    if isinstance(Vcand, (list, tuple)) and len(Vcand) >= int(horizon) + 1:
                        V_real_cache = list(Vcand)
            except Exception:
                V_real_cache = None

        if V_real_cache is None:
            V_base0 = reserve_series(pol, table, horizon=horizon)
            V_real_cache = [float(V_base0[0]) if len(V_base0) else 0.0]
            for t in range(max(0, horizon)):
                age_t = int(pol.age) + t
                q = float(table.qx_at(age_t)) if t < t0 else float(table_switch.qx_at(age_t))
                pr = 1.0 - q
                P_tp1 = float(P0) if t < int(pol.prem_years) else 0.0

                V_t = float(V_real_cache[t])
                actif_total = (P_tp1 + V_t) * (1.0 + float(pol.interest))
                sinistres = float(pol.capital) * q
                reserve_clot = actif_total - sinistres
                V_next = reserve_clot / pr if pr > 1e-12 else 0.0
                V_real_cache.append(float(V_next))

        if t0 > horizon:
            t0 = horizon
        V_t0 = float(V_real_cache[t0])

        # Réserve requise à t0 sous choc (prime inchangée) — pour quantifier l'impact initial
        V_stress_oldP = self._reserve_series_with_p(pol, table_switch, horizon=horizon, P_override=P0)
        V_req_t0 = float(V_stress_oldP[t0])
        perte_init = V_t0 - V_req_t0  # <0 => pertes

        if hasattr(self, 'retour_perte_init_var'):
            self.retour_perte_init_var.set(fmt_eur(perte_init))

        self.retour_t0_var.set(f"{stress_start_year} (t₀={t0})")


        # Calcul de la nouvelle prime à partir de t0 — logique Excel (Equilibrium_Back_ATDD)
        # 1) On mesure la perte terminale du scénario "Réaliste (primes figées)" :
        #    déficit observé uniquement à la DERNIÈRE année lorsque l'on impose V_T = 0.
        # 2) On répartit cette perte sur les primes restantes via une annuité financière d'avance :
        #       Spread = Loss / sum_{k=0..rem_prem-1} v^k
        #       P1 = P0 + Spread   (appliquée uniquement à partir de t0)
        rem_prem = max(0, int(pol.prem_years) - t0)
        v = 1.0 / (1.0 + float(pol.interest))

        # Perte terminale (en unité "bilan" : Total actif - Total passif), calculée en forçant V_T = 0
        if horizon <= 0:
            loss_terminal = 0.0
        else:
            t_last = int(horizon) - 1
            age_last = int(pol.age) + t_last
            q_last = float(table.qx_at(age_last)) if t_last < t0 else float(table_switch.qx_at(age_last))
            P_last = float(P0) if t_last < int(pol.prem_years) else 0.0
            V_last = float(V_real_cache[t_last]) if t_last < len(V_real_cache) else 0.0
            total_actif_last = (P_last + V_last) / v
            total_passif_last = float(pol.capital) * q_last  # V_T forcé à 0
            diff_last = total_actif_last - total_passif_last
            loss_terminal = max(0.0, -float(diff_last))  # perte positive

        # PV financier des primes restantes (annuité-due) — cohérent avec PV(i,n,1,,1) de l'Excel (en valeur positive)
        pv_remaining = sum((v ** k) for k in range(int(rem_prem))) if rem_prem > 0 else 0.0

        spread = (loss_terminal / pv_remaining) if pv_remaining > 1e-15 else 0.0
        P1 = float(P0) + float(spread) if rem_prem > 0 else 0.0

        self.retour_prem_avant_var.set(fmt_eur(P0))
        self.retour_prem_apres_var.set(fmt_eur(P1))
        self.retour_prem_delta_var.set(fmt_eur(P1 - P0))

        # Détails Excel
        if hasattr(self, "retour_loss_terminal_var"):
            self.retour_loss_terminal_var.set(fmt_eur(loss_terminal))
        if hasattr(self, "retour_pv_remaining_var"):
            self.retour_pv_remaining_var.set(fmt_num(pv_remaining, nd=4))
        if hasattr(self, "retour_spread_var"):
            self.retour_spread_var.set(fmt_eur(spread))

        # Séries de réserves pour visualisation
        # Trajectoire de provisions (réserves) avec retour à l'équilibre — logique Excel :
        # - la prime bascule de P0 à P1 à partir de t0 (prime ajustée)
        # - la condition terminale du contrat impose V_T = 0 (contrat échu)
        # => les "réserves de fermeture" sont nulles à la dernière année, comme dans l'Excel.
        V_retour = [0.0 for _ in range(int(horizon) + 1)]
        V_retour[int(horizon)] = 0.0
        i = float(pol.interest)
        one_plus_i = 1.0 + i
        C = float(pol.capital)

        for t in range(int(horizon) - 1, -1, -1):
            age_t = int(pol.age) + t
            q = float(table.qx_at(age_t)) if t < t0 else float(table_switch.qx_at(age_t))
            p = 1.0 - q

            # Prime : avant t0 => P0 ; à partir de t0 => P1 (dans la limite des années de paiement).
            if t < int(pol.prem_years):
                P_tp1 = float(P0) if t < t0 else float(P1)
            else:
                P_tp1 = 0.0

            # Récurrence actuarielle (décès en fin d'année) avec condition terminale V_{t+1} connue :
            # (P_tp1 + V_t)*(1+i) = C*q + V_{t+1}*p  =>  V_t = (C*q + V_{t+1}*p)/(1+i) - P_tp1
            V_retour[t] = (C * q + float(V_retour[t + 1]) * p) / one_plus_i - P_tp1


        # Tableaux (bilans comptables) : même forme et mêmes libellés que Équilibre technique / Stress test
        years = [int(pol.issue_year) + t for t in range(horizon + 1)]
        prem_years = int(pol.prem_years)

        # Avant retour : stress (prime non ajustée, identique au scénario "réaliste")

        # Après retour : prime P0 avant t0 puis P1 après t0 (dans la limite des années de paiement)
        def _prem_adj(t):
            if t >= prem_years:
                return 0.0
            return float(P0) if t < t0 else float(P1)

        def _q_adj(t, age_t):
            return float(table.qx_at(age_t)) if t < t0 else float(table_switch.qx_at(age_t))

        if hasattr(self, "retour_adj_inner"):
            self.render_bilans_like(self.retour_adj_inner, pol, table_switch, V_retour, _q_adj, _prem_adj, terminal_zero_last=False, start_t=int(t0))

        # Graphe (supprimé pour gagner de la place)
        if hasattr(self, "ax_retour") and hasattr(self, "canvas_retour"):
            self.ax_retour.clear()
            self.ax_retour.plot(years, V_stress_oldP, label="Stress (prime initiale)")
            self.ax_retour.plot(years, V_retour, label="Retour à l'équilibre")
            self.ax_retour.set_title("Réserves sous stress + ajustement de primes")
            self.ax_retour.set_xlabel("Année")
            self.ax_retour.set_ylabel("Montant")
            self.ax_retour.legend(loc="best")
            self.ax_retour.grid(True, alpha=0.3)
            try:
                self.fig_retour.tight_layout()
            except Exception:
                pass
            self.canvas_retour.draw()

    except Exception as e:
        messagebox.showerror("Erreur", str(e))


def _pv_benefits_from(self, pol: PolicyInput, table: MortalityTable, age: int, rem_horizon: int) -> float:
    """PV des prestations à partir d'un âge donné (mêmes conventions que reserve_series)."""
    x = int(age)
    i = float(pol.interest)
    n = max(0, int(pol.term_years))

    if pol.product == "Temporaire Décès":
        rem = max(0, n - (x - int(pol.age)))
        rem = min(rem, max(0, int(rem_horizon)))
        return pv_term_insurance(table, x, rem, i, pol.capital)
    if pol.product == "Capital Différé":
        rem = max(0, n - (x - int(pol.age)))
        rem = min(rem, max(0, int(rem_horizon)))
        return pv_pure_endowment(table, x, rem, i, pol.capital)
    if pol.product == "Mixte":
        rem = max(0, n - (x - int(pol.age)))
        rem = min(rem, max(0, int(rem_horizon)))
        return pv_term_insurance(table, x, rem, i, pol.capital) + pv_pure_endowment(table, x, rem, i, pol.capital)
    if pol.product == "Vie Entière":
        return pv_whole_life(table, x, i, pol.capital, horizon=max(0, int(rem_horizon)))
    if pol.product == "Rentes":
        return pv_life_annuity_immediate(table, x, i, pol.capital, horizon=max(0, int(rem_horizon)))
    raise ValueError(f"Produit inconnu: {pol.product}")


def _reserve_series_with_p(self, pol: PolicyInput, table: MortalityTable, horizon: int, P_override: float) -> List[float]:
    """Série de réserves prospectives en forçant une prime annuelle donnée."""
    x = int(pol.age)
    i = float(pol.interest)
    m = max(0, int(pol.prem_years))
    n = max(0, int(pol.term_years))

    # horizon cohérent
    if pol.product in ("Vie Entière", "Rentes"):
        if table.omega is None:
            raise ValueError("Table sans omega.")
        nat_h = max(0, table.omega - x)
        horizon = max(0, min(int(horizon), nat_h))
    else:
        horizon = max(0, min(int(horizon), n))

    V = []
    for t in range(horizon + 1):
        age_t = x + t
        pv_ben_t = self._pv_benefits_from(pol, table, age_t, horizon - t)
        rem_prem = max(0, m - t)
        pv_prem_t = annuity_due(table, age_t, rem_prem, i)
        V.append(pv_ben_t - float(P_override) * pv_prem_t)
    return V


def _reserve_series_premium_switch(
    self,
    pol: PolicyInput,
    table: MortalityTable,
    horizon: int,
    t0: int,
    P_before: float,
    P_after: float,
) -> List[float]:
    """Réserves prospectives avec prime P_before avant t0 et P_after à partir de t0.

    La mortalité est celle de 'table' sur toute la période (typiquement une
    table stressée avec bascule d'âge).
    """
    x = int(pol.age)
    i = float(pol.interest)
    m = max(0, int(pol.prem_years))
    n = max(0, int(pol.term_years))

    # horizon cohérent
    if pol.product in ("Vie Entière", "Rentes"):
        if table.omega is None:
            raise ValueError("Table sans omega.")
        nat_h = max(0, table.omega - x)
        horizon = max(0, min(int(horizon), nat_h))
    else:
        horizon = max(0, min(int(horizon), n))

    V = []
    for t in range(horizon + 1):
        age_t = x + t
        pv_ben_t = self._pv_benefits_from(pol, table, age_t, horizon - t)

        # PV premiums : split avant/après t0
        # Nombre de primes restantes
        rem_total = max(0, m - t)
        if rem_total == 0:
            V.append(pv_ben_t)
            continue

        # partie avant t0
        count_before = max(0, min(rem_total, max(0, t0 - t)))
        a_before = annuity_due(table, age_t, count_before, i)

        # partie après t0 (commence à max(t0, t))
        start_after = max(t0, t)
        count_after = max(0, m - start_after)
        if count_after > 0:
            d = max(0, start_after - t)  # différé
            # proba de survie d années depuis (age_t)
            p_surv = 1.0
            for j in range(d):
                p_surv *= (1.0 - float(table.qx_at(age_t + j)))
            v = _v(i)
            a_after = (v ** d) * p_surv * annuity_due(table, age_t + d, count_after, i)
        else:
            a_after = 0.0

        pv_prem = float(P_before) * a_before + float(P_after) * a_after
        V.append(pv_ben_t - pv_prem)

    return V

# ==============================================================================

# ONGLET : Portefeuille

# ==============================================================================

def _build_portefeuille_tab(self):
    frame = ttk.Frame(self.tab_portefeuille, padding=10)
    frame.pack(fill="both", expand=True)

    top = ttk.Frame(frame)
    top.pack(fill="x")

    ttk.Button(top, text="Recalculer agrégats", command=self.refresh_portefeuille).pack(side="left")
    ttk.Button(top, text="Vider portefeuille", command=self.clear_portefeuille).pack(side="left", padx=8)

    body = ttk.Frame(frame)
    body.pack(fill="both", expand=True, pady=10)

    # Liste des contrats
    list_frame = ttk.LabelFrame(body, text="Contrats du portefeuille", padding=6)
    list_frame.pack(side="left", fill="y")

    self.port_tv = ttk.Treeview(
        list_frame,
        columns=("prod","sex","age","m","n","i","cap","yr"),
        show="headings",
        height=14
    )
    cols_def = [
        ("prod","Produit",140,"w"),
        ("sex","Sexe",70,"center"),
        ("age","Âge",50,"center"),
        ("m","m",40,"center"),
        ("n","n",40,"center"),
        ("i","i",60,"center"),
        ("cap","Capital",90,"e"),
        ("yr","Sousc.",60,"center"),
    ]
    for c, t, w, anch in cols_def:
        self.port_tv.heading(c, text=t)
        self.port_tv.column(c, width=w, anchor=anch)

    self.port_tv.pack(side="left", fill="y")
    sb = ttk.Scrollbar(list_frame, orient="vertical", command=self.port_tv.yview)
    self.port_tv.configure(yscroll=sb.set)
    sb.pack(side="right", fill="y")

    # Plot des réserves agrégées
    plot_frame = ttk.LabelFrame(body, text="Réserves agrégées (PRC)", padding=6)
    plot_frame.pack(side="left", fill="both", expand=True, padx=(10,0))

    self.fig_port = Figure(figsize=(6.0, 4.4), dpi=100)
    self.ax_port = self.fig_port.add_subplot(111)
    self.canvas_port = FigureCanvasTkAgg(self.fig_port, master=plot_frame)
    self.canvas_port.get_tk_widget().pack(fill="both", expand=True)

    # état initial
    self.refresh_portefeuille()


def on_add_to_portefeuille(self):
    try:
        pol = self._current_input()
        self.portfolio.append(pol)
        self.refresh_portefeuille()
        messagebox.showinfo("Portefeuille", "Contrat ajouté au portefeuille.")
    except Exception as e:
        messagebox.showerror("Erreur", str(e))


def clear_portefeuille(self):
    self.portfolio = []
    self.refresh_portefeuille()


def refresh_portefeuille(self):
    # refresh list
    if not hasattr(self, "port_tv"):
        return

    for i in self.port_tv.get_children():
        self.port_tv.delete(i)

    for pol in self.portfolio:
        self.port_tv.insert("", "end", values=(
            pol.product,
            pol.sex,
            pol.age,
            pol.prem_years,
            pol.term_years,
            f"{pol.interest*100:.2f}%",
            f"{pol.capital:,.0f}",
            pol.issue_year
        ))

    # plot
    if not hasattr(self, "ax_port"):
        return

    self.ax_port.clear()

    if not self.portfolio:
        self.ax_port.set_title("Aucun contrat dans le portefeuille")
        self.ax_port.set_xlabel("Année")
        self.ax_port.set_ylabel("Montant")
        if hasattr(self, "canvas_port"):
            self.canvas_port.draw()
        return

    # axe commun des années
    min_year = min(p.issue_year for p in self.portfolio)
    # horizon max (cap à 60 pour garder des graphes lisibles)
    horizons = []
    for p in self.portfolio:
        try:
            if p.product in ("Vie Entière", "Rentes"):
                omega = self.th_table.omega if str(p.sex).lower().startswith("h") else self.tf_table.omega
                horizons.append(max(0, min(60, (omega - p.age) if omega is not None else 60)))
            else:
                horizons.append(max(0, min(60, p.term_years)))
        except Exception:
            horizons.append(60)
    max_h = max(horizons) if horizons else 60

    years = list(range(min_year, min_year + max_h + 1))
    agg = [0.0 for _ in years]

    for pol in self.portfolio:
        # table selon le sexe du contrat
        if str(pol.sex).lower().startswith("h"):
            table = self.th_table
        else:
            table = self.tf_table

        # horizon de ce contrat
        if pol.product in ("Vie Entière", "Rentes"):
            if table.omega is None:
                horizon = 60
            else:
                horizon = max(0, min(max_h, table.omega - pol.age))
        else:
            horizon = max(0, min(max_h, pol.term_years))

        V = reserve_series(pol, table, horizon=horizon)
        pol_years = [pol.issue_year + t for t in range(len(V))]

        for t, y in enumerate(pol_years):
            if y < years[0] or y > years[-1]:
                continue
            agg[y - years[0]] += float(V[t])

    self.ax_port.plot(years, agg, label="Réserves agrégées")
    self.ax_port.set_title("Réserves agrégées (PRC)")
    self.ax_port.set_xlabel("Année")
    self.ax_port.set_ylabel("Montant")

    # ticks années
    try:
        self.ax_port.set_xticks(years[::2] if len(years) > 15 else years)
        self.ax_port.tick_params(axis="x", rotation=45)
    except Exception:
        pass

    self.ax_port.legend(loc="best")
    if hasattr(self, "fig_port"):
        self.fig_port.subplots_adjust(left=0.12, right=0.97, bottom=0.26, top=0.88)
    if hasattr(self, "canvas_port"):
        self.canvas_port.draw()


# --- Liaison: méthodes Portefeuille sur Page36NqxApp ---
Page36NqxApp._build_portefeuille_tab = _build_portefeuille_tab
Page36NqxApp.on_add_to_portefeuille = on_add_to_portefeuille
Page36NqxApp.refresh_portefeuille = refresh_portefeuille
Page36NqxApp.clear_portefeuille = clear_portefeuille


# --- Liaison: expose on_validate comme méthode de Page36NqxApp (utilisée par l'onglet Tarification) ---
Page36NqxApp.on_validate = on_validate



def _make_stressed_table(self, base_table: MortalityTable, k: float, age_switch: Optional[int] = None) -> MortalityTable:
    """
    Construit une table stressée à la manière de l'onglet Excel StressTest :
      - qx_stress(x) = min(1, max(0, qx(x) * k))
      - lx_stress reconstruit par récurrence : lx_{i+1} = lx_i * (1 - qx_stress_i)
    On conserve la même grille d'âges que la table d'entrée.
    """
    ages = list(base_table.ages)
    qx_base = [float(base_table.qx_at(x)) for x in ages]
    qx_s = []
    for x, q in zip(ages, qx_base):
        kk = float(k) if (age_switch is None or int(x) >= int(age_switch)) else 1.0
        qx_s.append(max(0.0, min(1.0, float(q) * kk)))

    # lx initial: on reprend le lx au premier âge (souvent 100000)
    if not base_table.lx:
        raise ValueError("Table de base vide (lx manquant).")
    lx0 = float(base_table.lx[0])
    lx_s = [lx0]
    for i in range(len(ages) - 1):
        lx_s.append(lx_s[-1] * (1.0 - qx_s[i]))

    # Dernier qx: s'il manque, on le borne. (Dans beaucoup de tables il vaut 1 à omega)
    # On garde la valeur déjà calculée.
    suffix = "stress"
    if age_switch is not None:
        suffix = f"stress à partir de {age_switch}"
    return MortalityTable(ages, lx_s, qx_s, name=f"{base_table.name} | {suffix}")


def _clear_stress_outputs(self):
    # Réinitialise les sorties du stress test (2 visualisations)
    try:
        for name in (
            "stress_eq_prem_var", "stress_eq_pv_prem_var", "stress_eq_pv_ben_var", "stress_eq_res_var",
            "stress_real_prem_var", "stress_real_pv_prem_var", "stress_real_pv_ben_var", "stress_real_res_var",
        ):
            if hasattr(self, name):
                getattr(self, name).set("—")
    except Exception:
        pass

    try:
        if hasattr(self, "stress_tv"):
            for iid in self.stress_tv.get_children():
                self.stress_tv.delete(iid)
    except Exception:
        pass

    # Plots
    try:
        if hasattr(self, "ax_stress_eq"):
            self.ax_stress_eq.clear()
            self.ax_stress_eq.set_title("Réserves : normal vs stress (équilibré)")
            self.ax_stress_eq.set_xlabel("Année")
            self.ax_stress_eq.set_ylabel("Montant")
        if hasattr(self, "canvas_stress_eq"):
            try:
                self.fig_stress_eq.tight_layout(pad=1.0)
            except Exception:
                pass
            self.canvas_stress_eq.draw()
    except Exception:
        pass

    try:
        if hasattr(self, "ax_stress_real"):
            self.ax_stress_real.clear()
            self.ax_stress_real.set_title("Réserves : normal vs stress (primes figées)")
            self.ax_stress_real.set_xlabel("Année")
            self.ax_stress_real.set_ylabel("Montant")
        if hasattr(self, "canvas_stress_real"):
            try:
                self.fig_stress_real.tight_layout(pad=1.0)
            except Exception:
                pass
            self.canvas_stress_real.draw()
    except Exception:
        pass

try:
    import inspect as _inspect
    for _name, _obj in list(globals().items()):
        if not callable(_obj):
            continue
        if not _inspect.isfunction(_obj):
            continue
        if _name.startswith("__"):
            continue
        if hasattr(Page36NqxApp, _name):
            continue
        try:
            _sig = _inspect.signature(_obj)
            _params = list(_sig.parameters.values())
            if not _params:
                continue
            if _params[0].name != "self":
                continue
        except Exception:
            continue
        setattr(Page36NqxApp, _name, _obj)
except Exception:
    pass



if __name__ == "__main__":
    app = Page36NqxApp()
    app.mainloop()
