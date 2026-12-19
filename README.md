# Van der Waerden Bounds, Exact UNSAT Research & Lean 4 Formal Proofs

[![CI](https://github.com/ysmouhib/vdw-exact-research/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/ysmouhib/vdw-exact-research/actions/workflows/ci.yml)
[![Lean 4.35.0](https://img.shields.io/badge/Lean-4.35.0%20%280%20sorry%29-blue.svg)](lean/lean-toolchain)
[![Certificates](https://img.shields.io/badge/certificates-47%20SHA--256%20verified-brightgreen.svg)](certificates/manifest.json)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24861906-007ec6.svg)](https://doi.org/10.5281/zenodo.24861906)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Reproducible SAT/UNSAT engines (`python-sat` + CryptoMiniSat 5.11 via `pycryptosat==5.11.21`), classical $W(r, k)$ phase-transition, essential-difference & prime-cyclic anatomy, extremal set-packing decompositions, fractional hypergraph blow-ups, hybrid breakout tabu search, **47 SHA-256-indexed avoidance & DRUP certificates + standalone 2WL DRUP proofs**, clean-room triple-solver verification, an **infinite 2-color Rado closed-form law**, and **zero-`sorry` Lean 4.35.0 formalizations** (pure-kernel theory & reduction modules plus `native_decide`-checked finite certificates).

> **Notation:** Classical diagonal van der Waerden numbers are written colours-first $W(r, k)$ ($r$ colours, progression length $k$, matching `arXiv:2611.22205`; e.g., $W(5, 5) > 98{,}741$). Cyclic thresholds $W_c(k, r)$ (e.g., $W_c(3, 4) = 75$ for 3-APs in 4 colours) and off-diagonal numbers $w(k_1, \dots, k_r)$ list progression lengths $k_i$ per colour (in contrast to length-first $W(t; r)$ in The Hales–Jewett Explorer).

## Verification Tiers & Lean 4 Formalization

Every result in this repository sits in one of four explicit verification tiers audited continuously in [`.github/workflows/ci.yml`](.github/workflows/ci.yml):

1. **Tier 1 — Pure Lean 4.35.0 Kernel (`0 sorry`, `0 native_decide`, zero `Lean.ofReduceBool`):**
   - [`lean/VdwCerts/Basic.lean`](lean/VdwCerts/Basic.lean): General **Fractional Hypergraph Blow-Up Theorem**, **Restricted-Gap Upper-Bound Theorem**, **Off-Diagonal Pigeonhole Theorem**, sound 2-colour backtracking solver (`dfs2Unsat_refutes`), and all verifier soundness theorems (`74` kernel `.thmInfo` decls).
   - [`offdiag_w29_w31/UpperBoundsFormal.lean`](offdiag_w29_w31/UpperBoundsFormal.lean): Pure-kernel formalization of the pair-correlation dichotomy, Gallai pullback `G_r({0,p,q}) <= q*HJ_sym(3,r)+1`, `Delta_2^(3)` corner-parity obstruction (`decide`), and `decide` checks for `(A0_65, A1_65)`, `(A0_68, A1_68)`, and `g3_025_w76` (`G_3({0,2,5}) >= 77`).
   - Plus `217` pure-kernel structural/soundness `.thmInfo` declarations across the five modules below (including `strict_cyclic_unroll_linear`, `no_cyclic_blowup_above_ceiling`, universal `R2_distinct_le_4k_plus_5` / `R2_distinct_nondiv4_exact`, `checkMixedVdwUnsat_sound`, `affine_aut_preserves_inj_cyclic`, and `prime_k_proper_subset_avoids_ap`).
2. **Tier 2 — Lean 4 `native_decide` Computational & LRAT Checks (`128` call sites / `109` theorem declarations, `0 sorry`):** Finite combinatorial evaluations and embedded LRAT-RUP UNSAT replays compiled via Lean's reducer (`_native.native_decide.ax_*`), audited dynamically by [`src/audit_lean_axioms.py`](src/audit_lean_axioms.py):
   - [`lean/VdwCerts/Certificates.lean`](lean/VdwCerts/Certificates.lean) (`42` `native_decide`): Certificates `1..26`, $S_{17}(54)$/$S_{18}(57)$/$S_{19}(62)$ non-disjointness, exact $W(2,3)=9$, sparse 9-pt 2-forcing, $R_2(z+kx=(k+1)y) = 29, 33, 35$, and $W(8..11, 4)$ blow-up witnesses.
   - [`lean/VdwCerts/ExactSmallVdw.lean`](lean/VdwCerts/ExactSmallVdw.lean) (`39` `native_decide` + pure-kernel LRAT soundness `checkMixedVdwUnsat_sound`): Machine-checked `IsExactMixedVdw` theorems via embedded LRAT-RUP replay for `17` small classical & off-diagonal numbers ($W(2,3)=9$, $W(3,3)=27$, $W(2,4)=35$, $W(3,4..8)=18,22,32,46,58$, $W(4,5)=55$, $w(2,3,3..6)=14,21,32,40$, $w(2,4,4)=40$, $w(2,2,3,3..4)=17,25$, $w(2,2,2,3,3)=20$), `pdw_5_3_odd_gt_65`, `pdw_5_3_even_gt_100`, and `W_2_7_gt_3703_spliced`.
   - [`lean/VdwCerts/ClassicBehavior.lean`](lean/VdwCerts/ClassicBehavior.lean) (`22` `native_decide`), [`lean/VdwCerts/AdvancedFrontiers.lean`](lean/VdwCerts/AdvancedFrontiers.lean) (`17` `native_decide`), and [`lean/VdwCerts/ClassicDiagonal.lean`](lean/VdwCerts/ClassicDiagonal.lean) (`8` `native_decide`): Finite checks for $W_c(3,2)=9$, $W_c(4,2)=34$, $W(2,4)=35$, $\kappa_{\mathrm{sum}}(3,3)\ge 11$, `w(28..30)`, `S20_67_no_disjoint_pair`, `R2_k4_le_19`, `W_2_4_sparse_diff_le_35`, `W_5_3_gt_170` (`m=85` no-splice), `W_4_4_gt_1048_spliced`, `W_5_4_gt_2254_spliced`, and `W_3_5_gt_2173_spliced`.
3. **Tier 3 — Pure-Stdlib Python Witness & Standalone 2WL DRUP Verifiers:** [`verify_all.py`](verify_all.py) checks all `47` SHA-256 certificates (including 2WL DRUP proofs for `G_2({0,1,3,4}) = 41 < G_2^[8]({0,1,3,4}) = 53` and `R_2^distinct(z+kx=(k+1)y) = 4k+3` at `k = 4, 8, 12`) and asserts exact parity with [`certificates/manifest.json`](certificates/manifest.json); [`src/verify_wc34_and_pdw53_drup.py`](src/verify_wc34_and_pdw53_drup.py) replays standalone compressed 2WL DRUP UNSAT traces for `W_c(3, 4) = 75` and `pdw_odd(5, 3) = 67`. (Note: independent split `.drup` traces also back `w(19)=50`, `w(30)=69`, `w(31)=70`, and `w(29) ≤ 68` in [`ramsey-vdw-upper-bounds`](https://github.com/ysmouhib/ramsey-vdw-upper-bounds).)
4. **Tier 4 — Reproducible SAT Refutations (`CaDiCaL` / `Glucose`):** [`offdiag_w29_w31/verify_cert01_w29_w31.py`](offdiag_w29_w31/verify_cert01_w29_w31.py) and [`verify_cert08_w32_w39_and_g3_025.py`](offdiag_w29_w31/verify_cert08_w32_w39_and_g3_025.py) re-solve the `CaDiCaL`/`Glucose` SAT/UNSAT barriers in CI for exact `w(29)=66, w(30)=69, w(31)=70, w(32)=71, w(33)=73, w(39)=82`, `G_3({0,2,5})=77`, and multi-solver `R_3(z+6x=7y)=69` (without storing raw DRUP files for those runs).

## Technical Documentation

- **Short Breakthroughs & Core Methods Report:** [`docs/BREAKTHROUGHS_AND_METHODS_SUMMARY.md`](docs/BREAKTHROUGHS_AND_METHODS_SUMMARY.md)
- **Complete Technical Research Monograph:** [`docs/COMPLETE_RESEARCH_MONOGRAPH.md`](docs/COMPLETE_RESEARCH_MONOGRAPH.md)

## Repository Source & Certificates Structure

- [`src/vdw_unsat_engine.py`](src/vdw_unsat_engine.py): Linear $O(rN)$ Prefix-OR RGS symmetry breaking, decoupled $S_r$-invariant $\mathbb{Z}_2$ reflection breaking, `center_out` / `dyadic_center` orderings, zero-aux $L=1$ forcing covers, `solve_cms511`, and multi-solver portfolio runner.
- [`src/classic_vdw_anatomy.py`](src/classic_vdw_anatomy.py): Exact solution-space & entropy curves $|C_{r,k}(N)|$, extremal backbone & autocorrelation geometry, and dual-certified $r_k(N)$ utilization $\eta(r, k)$.
- [`src/classic_cyclic_and_blowup.py`](src/classic_cyclic_and_blowup.py): Exact cyclic Burkert–Johnson $W_c(k, r)$ spectra, spliced-multiples verification, exact $\alpha_k(\mathbb{Z}_m)$ density spectra, Reverse Xu $W(12,4)>110807$, and $k=5$ fractional blow-ups.
- [`src/essential_gap_anatomy.py`](src/essential_gap_anatomy.py): Single-gap essentiality & redundancy spectra across $W(2,3..2,5)$, exact minimal forcing difference families ($d_{\min}(3,3)=12$, $d_{\min}(2,4)=9$), and restricted-gap phase curves.
- [`src/benchmark_ablation.py`](src/benchmark_ablation.py): Controlled PySAT UNSAT ablation (`C0`–`C5`).
- [`src/cms511_campaign.py`](src/cms511_campaign.py): CryptoMiniSat 5.11 (`threads=1` and `threads=4`) ablation and frontier campaign.
- [`src/offdiag_exact_packing.py`](src/offdiag_exact_packing.py) & [`src/offdiag_plateau20.py`](src/offdiag_plateau20.py): Dual-verified extremal $k$-AP-free set-packing decomposition (`r_3(52..68)` & `r_3(71)=21`, `atleast`-blocking enumeration, `S_20(63..67)`) + Joker-Deficit SAT for `w(22..30)`.
- [`src/restricted_gap_vdw.py`](src/restricted_gap_vdw.py): Exact restricted-gap ceilings $\kappa_{\mathrm{sum}}(3,4)=36$, $\kappa_{\mathrm{sum}}(4,3)=96$, $\kappa_{\mathrm{sum}}(5,2)=43$, and $\kappa_{\mathrm{sum}}(6,2)=225$.
- [`src/diagonal_constructive.py`](src/diagonal_constructive.py): Reverse Xu product, BCT, $\mathbb{Z}_5$ & $\mathbb{Z}_{11}$ fractional hypergraph blow-ups, boundary-window SAT, and endpoint extensions for $W(r, 4)$.
- [`src/gallai_rado_sls_and_sat.py`](src/gallai_rado_sls_and_sat.py) & [`src/rado_and_cyclic_frontiers.py`](src/rado_and_cyclic_frontiers.py): Breakout tabu SLS, universal $R_2$ law (`k=1..50` / triple-solver UNSAT `k=1..24`), 4-solver `R_3(z+6x=7y)=69`, `R_3(z+8x=9y)>=90`, prime cyclic classification $\mathcal{P}(r,k)$, and $W_c(3,4)$ coset attack.
- [`src/cleanroom_unsat_audit.py`](src/cleanroom_unsat_audit.py): Triple-solver (`cadical195` + `glucose42` + `cms511`) clean-room UNSAT refutation audit and `S_17(52)` enumeration cross-check.
- [`src/generate_lean_proofs.py`](src/generate_lean_proofs.py) & [`src/generate_cycle5_lean.py`](src/generate_cycle5_lean.py): Generate [`lean/VdwCerts/Certificates.lean`](lean/VdwCerts/Certificates.lean) and Section 5 of [`lean/VdwCerts/AdvancedFrontiers.lean`](lean/VdwCerts/AdvancedFrontiers.lean).
- [`certificates/manifest.json`](certificates/manifest.json) & [`verify_all.py`](verify_all.py): SHA-256 index and standalone Python stdlib-only verifier for all 47 certificates (paired with [`src/verify_collapse_and_base_t.py`](src/verify_collapse_and_base_t.py) for bounded-difference & base-`t` symmetry collapse).
- [`drup/`](drup) & [`src/verify_wc34_and_pdw53_drup.py`](src/verify_wc34_and_pdw53_drup.py): Standalone compressed DRUP UNSAT proofs (`Wc_3_4_M75_pure3S0.drup.xz` and `pdw_5_3_odd_N67.drup.xz`) audited by a pure-stdlib 2WL RUP engine and exhaustive $\mathrm{Aff}(1,\mathbb{Z}_{25})$ orbit collapse (`500 -> 1`).
- [`offdiag_w29_w31/`](offdiag_w29_w31): Standalone exact certificates (`CERT_01_vdw_offdiag_exact.json`, `CERT_08_vdw_and_gallai_exact_v2.json`), SAT verifiers (`verify_cert01_w29_w31.py`, `verify_cert08_w32_w39_and_g3_025.py`), and pure-kernel Lean 4 formalization (`UpperBoundsFormal.lean`) closing `w(29)=66, w(30)=69, w(31)=70, w(32)=71, w(33)=73, w(39)=82` (`r_3(66..70)=20, r_3(71..73)=21, r_3(74..81)=22, r_3(82)=23`, extending OEIS `A217005`) and exact `G_3({0,2,5}) = 77`.

## Quick Verification Commands

```powershell
# 1. Verify all 47 JSON certificates, collapse laws & standalone DRUP thresholds (Python stdlib-only)
python verify_all.py
python -u src/verify_wc34_and_pdw53_drup.py
python -u src/verify_collapse_and_base_t.py

# 2. Verify w(29..31), w(32), w(33), w(39), r_3(71..82) & G_3({0,2,5}) = 77
python offdiag_w29_w31/verify_cert01_w29_w31.py
python -u offdiag_w29_w31/verify_cert08_w32_w39_and_g3_025.py

# 3. Verify all Lean 4 formal proofs & run Lean.collectAxioms audit (Lean 4.35.0, 0 sorry)
cd lean; lake build VdwCerts; cd ..
lean offdiag_w29_w31/UpperBoundsFormal.lean
python src/audit_lean_axioms.py --skip-build

# 4. Classical VdW behavior, essential difference cores, and Cycle 5 frontiers
python src/classic_vdw_anatomy.py
python src/essential_gap_anatomy.py
python src/offdiag_plateau20.py
python src/rado_and_cyclic_frontiers.py
```

## Summary of Major Verified Breakthroughs

| Problem / Family | Prior Best | This Work (Verified) | Certificate / Lean Proof |
|---|---|---|---|
| **Universal $R_2^{\mathrm{distinct}}(z+kx=(k+1)y)$** | Computed for small $k$ | **Closed-form $4k+3$ ($4 \mid k$) / $4k+5$ ($4 \nmid k$)** | Lean 4 `R2_distinct_le_4k_plus_5`, `R2_distinct_nondiv4_exact`, `rado2_even_gt_4k_plus_2` + triple UNSAT `k=1..24` |
| $W_c(3,3), W_c(5,2)$ & **$W_c(3,4)$** | Burkert–Johnson cyclic | **Exact `25`, `177`, and `75`** + complete `P(2,5)` primes | `Wc_3_3_gt_24`, `Wc_5_2_gt_176`, [`Wc_3_4_M75_pure3S0.drup.xz`](drup/Wc_3_4_M75_pure3S0.drup.xz), `affine_aut_preserves_inj_cyclic` |
| **$\mathrm{pdw}_{\mathrm{odd}}(5,3)$** & **17 Exact Small VdW** | Small classical SAT/LRAT; parity split | **Exact $\mathrm{pdw}_{\mathrm{odd}}(5,3)=67$** ($\mathrm{pdw}_{\mathrm{even}} \ge 102$); **`W(2,3)=9 .. w(2,2,2,3,3)=20`** | [`pdw_5_3_odd_N65.json`](certificates/pdw_5_3_odd_N65.json), [`pdw_5_3_odd_N67.drup.xz`](drup/pdw_5_3_odd_N67.drup.xz), `ExactSmallVdw` LRAT-RUP |
| **Main Diagonal & Zipper/Splice** | $W(5,5)>98740$; Rabung–Lotts | **$W(5,5) > 98{,}741$**, $W(5,3)>170$ (`m=85` no splice), $W(4,4)>1048$, $W(5,4)>2254$, $W(3,5)>2173$, $W(2,7)>3703$ | [`W_5_5_N98741.json`](certificates/W_5_5_N98741.json), `ClassicDiagonal` (`W_5_3_m85_no_splice`, `Z5_7_5_supports_valid`) |
| $\kappa_{\mathrm{sum}}(3,3)$ & Gap Cores | Karki (2024) listed `12` | **Exact `11`** + $d_{\min}(3,3)=12$, $d_{\min}(2,4)=9$ (`174` quads) | [`ksum33_K11_period12.json`](certificates/ksum33_K11_period12.json), `W_2_4_sparse_diff_le_35` |
| $W(2,4), W(4,3), W(3,4), W(2,5)$ Splicing | Isolated exact witnesses | **Exact `W(2,4)=35`** + 4-way multiples splice | `W_2_4_gt_34_spliced` .. `W_2_5_gt_177_spliced`, `W_2_4_le_35` |
| $w(22..33, 39; 2^t, 3, 3)$ (OEIS `A217005` ext.) | $w(21)=52$ | **Exact `54, 57, 58, 59, 62, 63, 64, 66, 69, 70, 71, 73, 82`** ($r_3(69..70)=20, r_3(71..73)=21, r_3(82)=23$) | [`CERT_01`](offdiag_w29_w31/CERT_01_vdw_offdiag_exact.json), [`CERT_08`](offdiag_w29_w31/CERT_08_vdw_and_gallai_exact_v2.json), `S20_67_no_disjoint_pair`, [`UpperBoundsFormal.lean`](offdiag_w29_w31/UpperBoundsFormal.lean) |
| $w(10;2^7,3^3), w(11;2^8,3^3)$ | $w(9;2^6,3^3)=52$ | **$\ge 56, \ge 57$** | `w10_2x7_333_gt_55`, `w11_2x8_333_gt_56` |
| $w(9;2^7,4,4), w(10;2^8,4,4)$ | $w(8;2^6,4,4)=67$ | **$\ge 68, \ge 69$** | `w9_2x7_44_gt_67`, `w10_2x8_44_gt_68` |
| $\kappa_{\mathrm{sum}}(3,4), (4,3), (5,2), (6,2)$ | Missing / `[36,43]`, `[138,225]` | **Exact `36, 96, 43, 225`** | `ksum_3_4_ge_36` .. `ksum_6_2_ge_225` |
| $W(8..12, 4)$ Constructive Witnesses | Baseline; see `leapsinbounds.org` for `W(8..10,4)` | **$> 11867, 29515, 48894, 107562, 110807$** (reproducible blow-up certs; `W(8..10,4)` superseded on `leapsinbounds.org`) | `W_8_4_gt_11866_via_blowup` .. `W_12_4_N110807.json` |
| $G_3(\{0,1,6\}), G_3(\{0,1,7\}), G_3(\{0,2,7\}), G_4(\{0,1,3\})$ | $\ge -, 87, 87, 94$ | **$\ge 82, \ge 98, \ge 101, \ge 97$** | [`frontier_G3_0_1_6_N81.json`](certificates/frontier_G3_0_1_6_N81.json), [`frontier_G3_0_1_7_N97.json`](certificates/frontier_G3_0_1_7_N97.json), `G3_027_gt_100`, `G4_013_gt_96` |
| $R_3(z+6x=7y), R_3(z+7x=8y), R_3(z+8x=9y), R_4(z+2x=3y)$ | — | **Exact `69`**, **$\ge 97$**, **$\ge 90$**, **$\ge 59$** | 4-solver UNSAT (`R3 k=6, N=69`), `R3_k6_gt_68`, `R3_k7_gt_96`, `R3_k8_gt_89`, [`rado_R4_k2_N58.json`](certificates/rado_R4_k2_N58.json) |
| $G_3(\{0,2,5\}) = 77$ exact + UNSAT speed | `320.9s` / `389.6s` | **`G_3({0,2,5}) = 77` exact** (`25.396s` `C2`, `glucose42` + CaDiCaL) | [`verify_cert08_w32_w39_and_g3_025.py`](offdiag_w29_w31/verify_cert08_w32_w39_and_g3_025.py), [`results/ablation_benchmark.json`](results/ablation_benchmark.json) |

---

## Citation & License

Released under the [MIT License](LICENSE). Machine-readable citation and archive metadata are provided in [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json). Permanent Zenodo Concept DOI: [`10.5281/zenodo.24861906`](https://doi.org/10.5281/zenodo.24861906).
