# Breakthroughs & Core Methods in Classical Van der Waerden Behavior, Restricted-Gap, Off-Diagonal, Gallai, and Rado Bounds

*Concise executive report summarizing **only** the verified new exact numbers, classical $W(r, k)$ behavioral laws, constructive lower bounds, core mathematical/algorithmic methods, and formal Lean 4 machine-checked proofs.*

---

## 1. Summary of Verified Breakthroughs

Every lower bound below is backed by an explicit SHA-256-indexed JSON witness in [`certificates/`](../certificates/) (`45` total), independently verified (`bad = 0`) by [`verify_all.py`](../verify_all.py) and checked in Lean 4.35.0 ([`VdwCerts`](../lean/VdwCerts.lean): pure-kernel structural/soundness theory plus `native_decide` certificate evaluations). Every new exact number is backed by multi-solver UNSAT verification (`cadical195`, `glucose42`, `gluecard4`, `cadical153`, `cms511`), archived 2WL DRUPs (`W_c(3,4)=75`, `pdw_odd(5,3)=67`), and/or Lean 4 proofs.

### 1.1 Eighteen Exact Combinatorial Thresholds + Universal Infinite 2-Color Rado Closed-Form Theorem

| Family | Target | Prior Best / Literature | **New Exact Value** | Key Proof Evidence |
|---|---|---|---|---|
| **2-Color Rado (Infinite)** | $R_2^{\mathrm{distinct}}(z + kx = (k+1)y)$ | Computed for small $k$ | **`4k+3` ($4 \mid k$) / `4k+5` ($4 \nmid k$)** | **Universal Lean 4 proof** for all $4 \nmid k$ (`R2_distinct_nondiv4_exact`) via 15-pt simplex lift `R2_distinct_le_4k_plus_5` ($\forall k \ge 1$) + `rado2_even_gt_4k_plus_2` ($\forall 2 \mid k$) + triple UNSAT (`k=1..24`) & witnesses (`k=1..50`) + `R2_k4_le_19` |
| **Cyclic VdW** | $W_c(3, 3)$ | Cyclic Burkert–Johnson | **`25`** | SAT $M=24$ (`001001122122`$\times 2$); `M=25,26,27` TRIPLE UNSAT (`Wc_3_3_gt_24`) |
| **Cyclic VdW** | $W_c(5, 2)$ | Open cyclic threshold | **`177`** | SAT $M=176$ (`4*44`, `Wc_5_2_gt_176`); `M=177` 4-solver PySAT UNSAT (`0.82s`–`13.55s`) |
| **Restricted-Gap** | $\kappa_{\mathrm{sum}}(3, 3)$ | Karki (2024) listed `12` | **`11`** *(Revised)* | Period $m=12$ avoiding $d\le 11$ (`ksum_3_3_ge_11`); $p=13$ fails $-1\in(\mathbb{F}_{13}^\times)^3$; linear `K=12` triple-UNSAT at `N=27` (`0.048s–0.246s`) |
| **Off-Diagonal VdW** | $w(22; 2^{20}, 3, 3)$ | Below $w(21)=52$ | **`54`** | SAT $N=53$; UNSAT $N=54$ (`\|S_{18}(54)\|=2`, `\|S_{17}(54)\|=564` pairwise intersecting, $r_3(54)=18$) |
| **Off-Diagonal VdW** | $w(23; 2^{21}, 3, 3)$ | — | **`57`** | SAT $N=56$; UNSAT $N=57$ (`\|S_{18}(57)\|=56` pairwise intersecting, $r_3(57)=18$) |
| **Off-Diagonal VdW** | $w(24; 2^{22}, 3, 3)$ | — | **`58`** | SAT $N=57$; UNSAT $N=58$ (`\|S_{19}(58)\|=2`, `\|S_{18}(58)\|=187`, $r_3(58)=19$) |
| **Off-Diagonal VdW** | $w(25; 2^{23}, 3, 3)$ | — | **`59`** | SAT $N=58$; UNSAT $N=59$ (`\|S_{19}(59)\|=4`, `\|S_{18}(59)\|=500`, $r_3(59)=19$) |
| **Off-Diagonal VdW** | $w(26; 2^{24}, 3, 3)$ | — | **`62`** | SAT $N=61$; UNSAT $N=62$ (`\|S_{19}(62)\|=48` pairwise intersecting, $r_3(62)=19$) |
| **Off-Diagonal VdW** | $w(27; 2^{25}, 3, 3)$ | — | **`63`** *(Cycle 5)* | SAT $N=62$; dual UNSAT $N=63$ in `86.373s` (`\|S_{20}(63)\|=2` residual UNSAT, `\|S_{19}(63)\|=162` pairwise intersecting) |
| **Off-Diagonal VdW** | $w(28; 2^{26}, 3, 3)$ | — | **`64`** *(Cycle 5)* | SAT $N=63$ (`3.368s`, `w28_2x26_3_3_gt_63`); dual UNSAT $N=64$ in `165.241s` (`\|S_{20}(64)\|=4` residual, `\|S_{19}(64)\|=408` pairwise intersecting) |
| **Restricted-Gap** | $\kappa_{\mathrm{sum}}(3, 4)$ | Missing in literature | **`36`** | Periodic $p=37$ ($g=2$) + $W(4,3)=76$ ceiling theorem (`ksum_3_4_ge_36`) |
| **Restricted-Gap** | $\kappa_{\mathrm{sum}}(4, 3)$ | Missing in literature | **`96`** | Periodic $p=97$ ($g=5, z_0=0$) + $W(3,4)=293$ ceiling theorem (`ksum_4_3_ge_96`) |
| **Restricted-Gap** | $\kappa_{\mathrm{sum}}(5, 2)$ | Open `[36, 43]` | **`43`** | Composite-period $m=44$ SAT (`0.152s`) + $W(2,5)=178$ ceiling (`ksum_5_2_ge_43`) |
| **Restricted-Gap** | $\kappa_{\mathrm{sum}}(6, 2)$ | Open `[138, 225]` | **`225`** | Composite-period $m=226$ SAT (`2.229s`) + $W(2,6)=1132$ ceiling (`ksum_6_2_ge_225`) |
| **2-Color Rado** | $R_2(z + 6x = 7y)$ | — | **`29`** | SAT $N=28$ + triple-solver clean-room UNSAT + Lean 4 `dfs2Unsat` (`R2_k6_le_29`) |
| **2-Color Rado** | $R_2(z + 7x = 8y)$ | — | **`33`** | SAT $N=32$ + triple-solver clean-room UNSAT + Lean 4 `dfs2Unsat` (`R2_k7_le_33`) |
| **2-Color Rado** | $R_2(z + 8x = 9y)$ | — | **`35`** | SAT $N=34$ + triple-solver clean-room UNSAT + Lean 4 `dfs2Unsat` (`R2_k8_le_35`) |
| **3-Color Rado** | $R_3(z + 6x = 7y)$ | — | **`69`** *(Cycle 5)* | SAT $N=68$ (`R3_k6_gt_68`) + **4-solver independent UNSAT at $N=69$** (`glucose42` `37.97s`, `gluecard4` `38.00s`, `cadical195` `60.87s`, `cadical153` `62.77s`) |

*Six of seven finite classical pairs (`(3,2), (4,2), (3,4), (4,3), (5,2), (6,2)`) attain max-avoiding $\kappa_{\mathrm{sum}}(t, r) = \lfloor (W(r,t)-1)/(t-1) \rfloor - 1$, whereas `(3,3)` drops by `1` to `11` because $p=13$ fails $-1\in(\mathbb{F}_{13}^\times)^3$ and linear gap $\le 12$ already forces at $N = 27$.*

### 1.2 Tight Brackets, Constructive / SAT / Tabu Lower Bounds & Extended Plateau

| Family | Target | Prior Best | **New Bound** | Method / Gain |
|---|---|---|---|---|
| **Szemerédi $r_3(N)$** | $r_3(63..82)$ plateau & jumps | $r_3(58..62)=19$ | **`r_3(63..70)=20`, `r_3(71..73)=21`, `r_3(74..81)=22`, `r_3(82)=23`** | Dual-certified SAT + UNSAT; exhaustive `S_{20}`, `S_{21}`, `S_{23}` (`CERT_01`, `CERT_08`) |
| **Off-Diagonal** | $w(29..33, 39; 2^{r-2}, 3, 3)$ | — | **`66, 69, 70, 71, 73, 82`** *(Exact!)* | `CERT_01`, `CERT_08`, `UpperBoundsFormal.lean`, `verify_cert01` & `verify_cert08` |
| **Gallai 3-Color** | $G_3(\{0, 2, 5\})$ | Open upper gap | **`77`** *(Exact!)* | `N=76` 3-colour witness + `N=77` CaDiCaL UNSAT (`CERT_08`, `UpperBoundsFormal.lean`) |
| **Diagonal VdW** | $W(8, 4)$ | $> 9940$ (Monroe 2016) | **$> 11867$** | Reverse Xu $\mathbb{Z}_{349} \times W(2,4)>34$ + boundary SAT + ext (`+19.4%`) |
| **Diagonal VdW** | $W(9, 4)$ | $> 11128$ (Monroe 2016) | **$> 29515$** | BCT $q=3$ over Rabung $W(6,4)>9778$ + ext (`+165.2%`) |
| **Diagonal VdW** | $W(10, 4)$ | $> 28147$ (Monroe 2016) | **$> 48894$** | $\mathbb{Z}_5$ Fractional Hypergraph Blow-Up over $9778$ + ext (`+73.7%`) |
| **Diagonal VdW** | $W(11, 4)$ | No prior explicit certificate | **$> 107562$** | $\mathbb{Z}_{11}$ cyclic-shift fractional blow-up $S=[0,1,2,4,5,7]$ over $9778$ + ext |
| **Diagonal VdW** | $W(12, 4)$ | Explicit Reverse-Xu cert | **$> 110807$** | Strict cyclic Rabung $\mathbb{Z}_{3259} \times W(2,4)>34$ + ext (`W_12_4_N110807.json`) |
| **Off-Diagonal** | $w(10; 2^7, 3, 3, 3)$ | Below $w(9;2^6,3^3)=52$ | **$\ge 56$** | Lean Joker-Deficit SAT at $N=55$ (`20.403s`, `cadical195`) |
| **Off-Diagonal** | $w(11; 2^8, 3, 3, 3)$ | — | **$\ge 57$** | Lean Joker-Deficit SAT at $N=56$ (`3.534s`, `cadical153`) |
| **Off-Diagonal** | $w(9; 2^7, 4, 4)$ | Beyond $w(8;2^6,4,4)=67$ | **$\ge 68$** | Lean Joker-Deficit SAT at $N=67$ (`3.877s`, `gluecard4`) |
| **Off-Diagonal** | $w(10; 2^8, 4, 4)$ | — | **$\ge 69$** | Lean Joker-Deficit SAT at $N=68$ (`30.042s`, `glucose42`) |
| **Gallai 3-Color** | $G_3(\{0, 1, 7\})$ | $\ge 87$ (Mouhib Addendum) | **$\ge 97$** | Incremental hypergraph breakout tabu SLS (`N=96` SAT) |
| **Gallai 3-Color** | $G_3(\{0, 2, 7\})$ | $\ge 87$ (Mouhib Addendum) | **$\ge 101$** | Incremental hypergraph breakout tabu SLS (`N=100` SAT) |
| **Gallai 4-Color** | $G_4(\{0, 1, 3\})$ | $\ge 94$ (Mouhib Addendum) | **$\ge 97$** | Incremental hypergraph breakout tabu SLS (`N=96` SAT) |
| **3-Color Rado** | $R_3(z + 7x = 8y)$ | — | **$\ge 97$** | CDCL + Tabu SAT at $N=96$ (`cadical195` + tabu) |
| **3-Color Rado** | $R_3(z + 8x = 9y)$ | — | **$\ge 90$** *(Cycle 5)* | Breakout tabu SLS at $N=89$ (`R3_k8_gt_89`, SHA `e454d0...`) |

### 1.3 Solver Performance Breakthrough (`12.6×`–`15.3×` UNSAT Speedup)

- **`G_3({0, 2, 5}) = 77` UNSAT:** Reduced from `320.9s` (CMS) / `389.6s` (Kissat) in prior thesis benchmarks down to **`25.396s`** (`glucose42` under `C2` encoding: linear $O(rN)$ Prefix-OR RGS + decoupled $S_r$-invariant $\mathbb{Z}_2$ reflection + `center_out` vertex ordering), confirmed in triple-solver clean-room verification (`glucose42` `25.004s`, `cadical195` `32.735s`, `cms511` `45.324s`).

---

## 2. The Four Core Methodological Breakthroughs

### Innovation 1: Extremal $k$-AP-Free Set-Packing Decomposition for Off-Diagonal Numbers

Direct $r$-color SAT encodings blow up with $O(N \cdot (s+t))$ variables and massive color-permutation symmetry among the $t$ singleton colors. We replace direct encoding with two complementary mechanisms:

1. **Exact Dual-Certified Extremal Set-Packing Decomposition:**
   Any valid $(s + t)$-coloring of $[N]$ splits into $s$ pairwise disjoint $k$-AP-free sets $A_0, \dots, A_{s-1}$ and at most $t$ leftover singletons:
   $$\sum_{i=0}^{s-1} |A_i| \ge N - t, \qquad |A_i| \le r_k(N).$$
   - First, exact $r_k(N)$ is certified via SAT + dual-solver/dual-encoding UNSAT (`cadical195 + totalizer` and `glucose42 + seqcounter`), revealing extended plateaus ($r_3(54..57)=18$, $r_3(58..62)=19$) that immediately explain why $w(2+t; 2^t, 3, 3)$ alternates between $\Delta = 1$ and $\Delta = 3$ steps!
   - For $s = 2$ and every valid size profile $(m_0, m_1)$ with $m_0 \ge m_1$ and $m_0 + m_1 \ge N - t$, we enumerate the complete maximal family $\mathcal{S}_{m_0}(N)$ via blocking clauses (dual-verified!). If $\mathcal{S}_{m_0}(N)$ is tiny (`2` or `4` sets), residual SAT checks $r_k([N] \setminus A_0) \ge N - t - m_0$; when $m_0 = m_1 = (N-t)/2$ (`|S_{18}(57)|=56`, `|S_{19}(62)|=48`), UNSAT reduces to verifying zero disjoint bitmask pairs (`A_0 & A_1 == 0`) — certified inside Lean 4 (`checkNoDisjointPairN_sound`) in milliseconds.

2. **Joker-Deficit SAT Encoding (`s + 1` states):**
   For constructive SAT at large $t$, we collapse all $t$ singleton colors into **one** boolean "joker" state $J_p$, enforcing:
   - $\sum_p J_p \le t$ (`totalizer` cardinality constraint),
   - Zero-aux $L=1$ joker cover: every $W(s, k)$-AP inside $[N]$ must contain at least one joker ($\bigvee_{p \in AP} J_p$),
   - Decoupled $\mathbb{Z}_2$ reflection breaking solely on $J_p$ (`#[jokers in even/left half] ≤ ⌊t/2⌋`), preserving color-size ordering $|A_0| \ge \dots \ge |A_{s-1}|$ on the $k$-AP-free colors.

---

### Innovation 2: Fractional Hypergraph Blow-Up Theorem on $\mathbb{Z}_m$ (Diagonal $W(r, 4)$ Jumps)

Standard Xu/BCT products require partitioning $\mathbb{Z}_m$ cleanly, leaving unused slack or small fiber multipliers. Our general **Fractional Hypergraph Blow-Up Theorem** (formally proved in Lean 4 as `fractional_blowup_sound`) weakens the condition to **overlapping cyclic supports** with uniform fiber coverage:

> **Theorem (Fractional Hypergraph Blow-Up).** Let $S_0, \dots, S_{r-1} \subseteq \mathbb{Z}_m$ be cyclic $k$-AP-free subsets such that every residue $j \in \mathbb{Z}_m$ belongs to at least $s$ sets $S_c$ (giving fiber palette $P_j \subseteq \{0,\dots,r-1\}$ of size $s$). If $\phi : [L] \to [s]$ is $k$-AP-free, then $\Phi(x) = P_{x \bmod m}[\phi(\lfloor x / m \rfloor)]$ is $k$-AP-free on $[mL]$, proving:
> $$W(r, k) > m \cdot (W(s, k) - 1).$$

*Proof sketch:* For any $k$-AP $x_i = a + i d$ ($d > 0$):
- If $m \mid d$, all $x_i \bmod m = j_0$ lie in one fiber $P_{j_0}$, so injectivity of $P_{j_0}$ pulls the monochromatic progression back to a monochromatic $k$-AP $\lfloor a/m \rfloor + i(d/m)$ in $[L]$.
- If $m \nmid d$, the $x_i \bmod m$ form a non-constant cyclic $k$-AP in $\mathbb{Z}_m$ inside a single support $S_c$, contradicting cyclic $k$-AP-freeness of $S_c$. $\square$

**High-impact instantiations (yielding $+19\%$ to $+165\%$ records over Monroe 2016):**
- **$W(8, 4)$ via Reverse Xu Product:** Swap roles in Xu's theorem using Rabung's cyclic $4$-AP-free $4$-coloring of $\mathbb{Z}_{349}$ ($m=349, s=2$) paired with exact $W(2,4)>34$: $349 \times 34 = 11866 \xrightarrow{\text{ext}} 11867$.
- **$W(10, 4)$ via $\mathbb{Z}_5$ Fractional Supports:** $m = 5$, two copies of the 5 cyclic shifts of $\{0,1,2\}$ ($r=10, s=6$) over Rabung $W(6,4)>9778 \implies 5 \times 9778 = 48890 \xrightarrow{\text{ext}} 48894$.
- **$W(11, 4)$ via $\mathbb{Z}_{11}$ Fractional Shifts:** SAT finds a cyclic-$4$-AP-free subset $S = \{0,1,2,4,5,7\} \subseteq \mathbb{Z}_{11}$ of size $s = \alpha_4^{\mathrm{cyc}}(\mathbb{Z}_{11}) = 6$, yielding $11$ cyclic shifts covering every residue 6 times $\implies 11 \times 9778 = 107558 \xrightarrow{\text{ext}} 107562$.

---

### Innovation 3: Composite-Modulus $\kappa_{\mathrm{sum}}$, Linear `center_out` RGS Symmetry Breaking & Zero-Aux Forcing Covers

1. **Composite-Modulus Periodic SAT ($\kappa_{\mathrm{sum}}$):**
   Prior work relied on prime-field cyclotomic constructions ($p = 37, 97$). Solving periodic SAT directly on **composite** upper-bound moduli $m = \lfloor (W(r,t)-1)/(t-1) \rfloor$ (`m = 44` for $\kappa_{\mathrm{sum}}(5,2)$, `m = 226` for $\kappa_{\mathrm{sum}}(6,2)$) yields exact match against the $(t-1)(K+1) \ge W(r,t)$ ceiling, closing both open intervals immediately (`0.152s` and `2.229s`).

2. **Linear $O(rN)$ Prefix-OR RGS + Decoupled $S_r$-Invariant $\mathbb{Z}_2$ Reflection (`C2`):**
   - Replaces standard $O(r N^2)$ Restricted Growth String ladders with a linear chain of auxiliary variables `p_{t,c} <-> p_{t-1,c} OR x_{v_t, c}`.
   - Vertex ordering **`center_out`** places the densest constraints at the symmetry center first.
   - Because standard Prefix-OR RGS breaks color-permutation symmetry $S_r$, any naive reflection clause on `x_{0,c}` vs `x_{N-1,c}` is unsound; we add a tiny **$S_r$-invariant** palindrome comparator $\bigvee_{c} (x_{p, c} \land x_{q, c})$ on mirror pairs! Controlled `C0`–`C5` ablation across PySAT and CryptoMiniSat 5.11 shows **`C2` cuts `G_3({0,2,5})=77` UNSAT runtime by $12.6\times$** over Mouhib (2026).

3. **Zero-Aux $L=1$ Forcing-Subset Cover Clauses:**
   Using minimal 2-forcing hypergraphs (`9`-point `{0,2,3,4,5,6,7,8,10}` proved 2-forcing in Lean 4, alongside `[0..8]`), every isomorphic copy inside $r=3$ excludes color pairs directly as native length-9 OR clauses with zero cardinality auxiliaries (`L=1`), pruning unit propagation cleanly.

---

### Innovation 4: Incremental Breakout Tabu SLS & Formal Lean 4 Kernel Verification

1. **Incremental Hypergraph Breakout Tabu Search:** Maintaining per-hyperedge color counts `edge_cnt[e][c]` and dynamic clause weights yields **$O(\text{deg}(v))$** move evaluation instead of full hypergraph rescans, breaking SAT plateaus on 3- and 4-color Gallai/Rado problems ($G_3(\{0,1,7\})\ge 97$, $G_3(\{0,2,7\})\ge 101$, $G_4(\{0,1,3\})\ge 97$).
2. **Defense-in-Depth Triple Verification:**
   - **Triple-Solver Clean-Room UNSAT:** Independent cross-verification across `cadical195`, `glucose42`, `gluecard4`, `cadical153`, and `cms511` (`pycryptosat==5.11.21`).
   - **Zero-Dependency Bitmask Verifier ([`verify_all.py`](../verify_all.py)):** Checks all `45` SHA-256 certificates against `certificates/manifest.json` in pure Python stdlib (paired with standalone 2WL DRUP replay in [`src/verify_wc34_and_pdw53_drup.py`](../src/verify_wc34_and_pdw53_drup.py)).
   - **Lean 4.35.0 Formalization ([`VdwCerts`](../lean/VdwCerts.lean) + [`UpperBoundsFormal.lean`](../offdiag_w29_w31/UpperBoundsFormal.lean)):** Compiles with **zero `sorry` and zero custom axioms** across all modules (`VdwCerts/Basic.lean` and `UpperBoundsFormal.lean` are 100% pure-kernel without `native_decide`; finite table and embedded LRAT-RUP checks in `Certificates`, `ClassicBehavior`, `AdvancedFrontiers`, `ExactSmallVdw`, and `ClassicDiagonal` use `native_decide`, audited explicitly by [`src/audit_lean_axioms.py`](../src/audit_lean_axioms.py)), proving verifier soundness, the General Fractional Blow-Up Theorem, the $(k-1)$-Fold Cyclic Lift & $(k-1)m+1$ Spliced-Multiples Theorems, the Universal Plateau-Cliff Obstruction ($k s \le (k-1) r$), Szemerédi Partition Bound, the **Universal 2-Color Rado Theorem** (`R2_distinct_le_4k_plus_5` for all $k \ge 1$, exact `R2_distinct_nondiv4_exact` for all $4 \nmid k$, 5-block `rado2_even_gt_4k_plus_2`), Prime-Modulus Cyclic Equivalence (`prime_coprime_inj_iff_strict`), Subgroup-Coset Inheritance (`coset_embedding_preserves_inj_cyclic`), exact $W(2,3)=9$, $W(2,4)=35$, $W_c(3,2)=9$, $W_c(4,2)=34$, $\kappa_{\mathrm{sum}}(3,3)\ge 11$, `S20_67_no_disjoint_pair`, `W_2_4_sparse_diff_le_35` ($D^*=[1..8,11]$, `174` quads), spliced thresholds up to $W(3,4)>292$ and $W(2,5)>177$, and exact Rado UNSAT refutations `R2_k4_le_19`, `R2_k6_le_29`, `R2_k7_le_33`, `R2_k8_le_35`.

---

## 3. Core Behavioral Laws Discovered for Classical $W(r, k)$

From [`src/classic_vdw_anatomy.py`](../src/classic_vdw_anatomy.py), [`src/classic_cyclic_and_blowup.py`](../src/classic_cyclic_and_blowup.py), [`src/essential_gap_anatomy.py`](../src/essential_gap_anatomy.py), [`src/rado_and_cyclic_frontiers.py`](../src/rado_and_cyclic_frontiers.py), [`lean/VdwCerts/ClassicBehavior.lean`](../lean/VdwCerts/ClassicBehavior.lean), and [`lean/VdwCerts/AdvancedFrontiers.lean`](../lean/VdwCerts/AdvancedFrontiers.lean):
1. **Linear Ramp & Rigidity Collapse at $W(r, k)$:** Exact enumeration across all $N=1..27$ of $(3,3)$ (peak `15,920` canon at `N=18`, collapsing to `8` at `N=26`) and $N=1..35$ of $(2,4)$ (`68, 68, 72, 76, 80, 84, 88` `+4` ramp over `N=27..33`, then cliff to `14` at `N=34` $\to$ `0`).
2. **Spontaneous Periodic Crystallization & Rigid Backbones:** Unrestricted extremal SAT witnesses lock **`77.54%`** (`(2,4)`) and **`84.77%`** (`(2,5)`) of all vertex pairs onto rigid equality/inequality backbones, with `92.55%` (lag `11`) and `94.89%` (lag `44`) periodicity, while `(3,3)` at $N^*=26$ peaks at lag `12` (`51.79%`) instead of `13`.
3. **Spliced Multiples vs. Cyclic Lift Hierarchy:** Every exact threshold `(2,4)>34`, `(4,3)>75`, `(3,4)>292`, `(2,5)>177` arises directly from a strict periodic core on $\mathbb{Z}_m$ (`m=11,37,97,44`) plus modifying *only* the $k$ multiples $\{0, m, \dots, (k-1)m\}$; meanwhile $(k-1)m \le W_c(k,r)-1 \le W(r,k)-1$ holds universally.
4. **Universal Plateau-Cliff Ceiling ($k s \le (k - 1) r$):** Proved via Lean 4 double counting (`no_cyclic_blowup_above_ceiling`), explaining why $W(7, 4)$ and $W(6, 5)$ cannot use cyclic blow-ups above $W(6, 4)$ and $W(5, 5)$.
5. **Essential Common-Difference Cores & Minimal Forcing Boolean Laws:** Unlike $W(2,3)=9$ (`4/4` gaps essential), $W(3,3)=27$ obeys `d_min = 12` (`{1..9, 11, 12} ⊆ D` and `|D ∩ {10, 13}| ≥ 1`), and $W(2,4)=35$ obeys `d_min = 9` (`{1,2,3,5,6,7,11} ⊆ D` and `|D ∩ {4,8,9}| ≥ 2`, with gap `10` completely inert; `W_2_4_sparse_diff_le_35` proved in Lean 4 on `174` quads).
6. **Prime Cyclic Equivalence (`prime_coprime_inj_iff_strict`) & Complete `P(2,5)` Classification:** Proved in Lean 4 for all primes $p \ge k$; `P(2,3)=[3]`, `P(3,3)=[3,5,7]`, `P(2,4)=[5,7,11]`, and complete `P(2,5)=[5,7,11,13,19,29,31,37]` (`17, 23, 41, 43` `TRIPLE_UNSAT`), proving algebraically why $\kappa_{\mathrm{sum}}(5,2)=43$ requires composite period $m=44$.
