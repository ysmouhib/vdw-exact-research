/-
  VdwCerts.ClassicDiagonal
  Cycle 6 formal Lean 4 theorems and machine-checked certificates on classic diagonal
  van der Waerden numbers W(k, k) and W(r, k):
  1. Affine automorphism invariance `affine_aut_preserves_inj_cyclic` on Z_M (Aff(1, Z_M)),
     justifying our Z_25-orbit & prime-modulus symmetry reductions settling W_c(3, 4) = 75
     and closing P(4, 3).
  2. Universal prime-k proper-subset avoidance `prime_k_proper_subset_avoids_ap` and the
     Z_5 (7, 5) cyclic support cover `Z5_7_5_supports_valid` (lifting W(5, 5) to W(7, 5)).
  3. Universal functional Reverse-Xu / Zipper-Product lift `strict_cyclic_blowup_fn_sound`,
     composing any strict cyclic r0-coloring on Z_m with any k-AP-free s-coloring `Nat -> Nat`.
  4. CRT Cyclic Zipper & Spliced-Unroll diagonal bounds:
     - W(5, 3) > 170 (`W_5_3_gt_170` + `W_5_3_m85_no_splice` obstruction across all 125 z in [5]^3)
     - Main Diagonal W(4, 4) > 1,048 (`W_4_4_gt_1048_spliced`)
     - W(5, 4) > 2,254 (`W_5_4_gt_2254_spliced`)
     - W(3, 5) > 2,173 (`W_3_5_gt_2173_spliced`)

  Zero external dependencies (pure Lean 4 stdlib), zero `sorry`, zero custom axioms.
-/

import Init.Data.Nat.Gcd
import VdwCerts.Basic
import VdwCerts.ClassicBehavior
import VdwCerts.AdvancedFrontiers

namespace VdwCerts

/-! ## 1. Affine Automorphism Invariance on Z_M: Aff(1, Z_M) -/

/-- Helper: if `a ≤ b` and `a % M = b % M`, then `M ∣ b - a`. -/
private theorem dvd_sub_of_mod_eq {a b M : Nat} (hle : a ≤ b) (heq : a % M = b % M) :
    M ∣ b - a := by
  have h1 := Nat.div_add_mod a M
  have h2 := Nat.div_add_mod b M
  have hq : a / M ≤ b / M := Nat.div_le_div_right hle
  have hmq : M * (a / M) ≤ M * (b / M) := Nat.mul_le_mul_left M hq
  refine ⟨b / M - a / M, ?_⟩
  have hms := Nat.mul_sub_left_distrib M (b / M) (a / M)
  omega

/-- Any affine bijection `x ↦ (u * x + t) % M` with `Nat.Coprime u M` preserves
    injective cyclic `k`-AP avoidance on `Z_M`. -/
theorem affine_aut_preserves_inj_cyclic (r k M u t : Nat) (col slice : Array Nat)
    (hM : 0 < M) (hcop : Nat.Coprime u M)
    (hinj : IsInjectiveCyclicKapFree r k M col)
    (hsz : slice.size = M)
    (hval : ∀ x, x < M → idx slice x = idx col ((u * x + t) % M)) :
    IsInjectiveCyclicKapFree r k M slice := by
  refine ⟨⟨hsz, fun x hx => ?_⟩, ?_⟩
  · rw [hval x hx]
    exact hinj.1.2 _ (Nat.mod_lt _ hM)
  · intro b d hb hd1 hdM hdist hmono
    let B := (u * b + t) % M
    let D := (u * d) % M
    have hB : B < M := Nat.mod_lt _ hM
    have hD_lt : D < M := Nat.mod_lt _ hM
    have hD_ne0 : D ≠ 0 := by
      intro hdz
      have hdvd : M ∣ u * d := Nat.dvd_of_mod_eq_zero hdz
      have hMd : M ∣ d := hcop.symm.dvd_of_dvd_mul_left hdvd
      have : M ≤ d := Nat.le_of_dvd hd1 hMd
      omega
    have hD1 : 1 ≤ D := Nat.zero_lt_of_ne_zero hD_ne0
    have hmod_step : ∀ j, (B + j * D) % M = (u * ((b + j * d) % M) + t) % M := by
      intro j
      have hL : (B + j * D) % M = (u * (b + j * d) + t) % M := by
        calc (B + j * D) % M
            = (B % M + (j * D) % M) % M := Nat.add_mod B (j * D) M
          _ = ((u * b + t) % M + ((j % M) * ((u * d) % M)) % M) % M := by
              simp only [B, D, Nat.mod_mod, Nat.mul_mod j D M]
          _ = ((u * b + t) % M + (j * (u * d)) % M) % M := by
              rw [← Nat.mul_mod j (u * d) M]
          _ = ((u * b + t) + j * (u * d)) % M := (Nat.add_mod _ _ M).symm
          _ = (u * (b + j * d) + t) % M := by
              have harith : (u * b + t) + j * (u * d) = u * (b + j * d) + t := by
                rw [Nat.mul_add, Nat.mul_left_comm j u d]; omega
              rw [harith]
      have hR : (u * ((b + j * d) % M) + t) % M = (u * (b + j * d) + t) % M := by
        calc (u * ((b + j * d) % M) + t) % M
            = ((u * ((b + j * d) % M)) % M + t % M) % M := Nat.add_mod _ _ M
          _ = (((u % M) * (((b + j * d) % M) % M)) % M + t % M) % M := by
              rw [Nat.mul_mod u ((b + j * d) % M) M]
          _ = (((u % M) * ((b + j * d) % M)) % M + t % M) % M := by rw [Nat.mod_mod]
          _ = ((u * (b + j * d)) % M + t % M) % M := by
              rw [← Nat.mul_mod u (b + j * d) M]
          _ = (u * (b + j * d) + t) % M := (Nat.add_mod _ _ M).symm
      exact hL.trans hR.symm
    apply hinj.2 B D hB hD1 hD_lt
    · intro i j hij hj hcol_eq
      rw [hmod_step i, hmod_step j] at hcol_eq
      let x1 := (b + i * d) % M
      let x2 := (b + j * d) % M
      have hx1 : x1 < M := Nat.mod_lt _ hM
      have hx2 : x2 < M := Nat.mod_lt _ hM
      have hne : x1 ≠ x2 := hdist i j hij hj
      rcases Nat.le_total x1 x2 with hle | hle
      · have hpos : 0 < x2 - x1 := by omega
        have hs : u * x2 + t = (u * x1 + t) + u * (x2 - x1) := by
          calc u * x2 + t = u * (x1 + (x2 - x1)) + t := by rw [Nat.add_sub_cancel' hle]
            _ = u * x1 + u * (x2 - x1) + t := by rw [Nat.mul_add]
            _ = (u * x1 + t) + u * (x2 - x1) := by omega
        have hle' : u * x1 + t ≤ u * x2 + t := by rw [hs]; exact Nat.le_add_right _ _
        have hdvd := dvd_sub_of_mod_eq hle' hcol_eq
        rw [hs, Nat.add_sub_cancel_left] at hdvd
        have hMd := hcop.symm.dvd_of_dvd_mul_left hdvd
        have : M ≤ x2 - x1 := Nat.le_of_dvd hpos hMd
        omega
      · have hpos : 0 < x1 - x2 := by omega
        have hs : u * x1 + t = (u * x2 + t) + u * (x1 - x2) := by
          calc u * x1 + t = u * (x2 + (x1 - x2)) + t := by rw [Nat.add_sub_cancel' hle]
            _ = u * x2 + u * (x1 - x2) + t := by rw [Nat.mul_add]
            _ = (u * x2 + t) + u * (x1 - x2) := by omega
        have hle' : u * x2 + t ≤ u * x1 + t := by rw [hs]; exact Nat.le_add_right _ _
        have hdvd := dvd_sub_of_mod_eq hle' hcol_eq.symm
        rw [hs, Nat.add_sub_cancel_left] at hdvd
        have hMd := hcop.symm.dvd_of_dvd_mul_left hdvd
        have : M ≤ x1 - x2 := Nat.le_of_dvd hpos hMd
        omega
    · intro j hj
      have hj_rem : (b + j * d) % M < M := Nat.mod_lt _ hM
      have hmj := hmono j hj
      rw [hval _ hj_rem, hval b hb] at hmj
      rw [hmod_step j]
      simpa [B] using hmj

/-! ## 2. Universal Prime-k Proper-Subset Theorem & Z_5 (7, 5) Support Cover -/

/-- Any injective function `f : [0, k) → [0, k)` hits every target `z0 < k`. -/
theorem inj_hits_target (k z0 : Nat) (f : Nat → Nat) (hk : 1 ≤ k) (hz0 : z0 < k)
    (hrange : ∀ i, i < k → f i < k)
    (hinj : ∀ i j, i < j → j < k → f i ≠ f j) :
    ∃ i, i < k ∧ f i = z0 := by
  by_cases hhit : ∃ i, i < k ∧ f i = z0
  · exact hhit
  · exfalso
    let g : Nat → Nat := fun i => if f i < z0 then f i else f i - 1
    have hg : ∀ i, i < k → g i < k - 1 := by
      intro i hi
      have hfi : f i < k := hrange i hi
      have hne : f i ≠ z0 := fun heq => hhit ⟨i, hi, heq⟩
      dsimp only [g]
      split <;> omega
    obtain ⟨i, j, hij, hj, hgeq⟩ := exists_dup_of_lt_bound k g hk hg
    have hne_i : f i ≠ z0 := fun heq => hhit ⟨i, by omega, heq⟩
    have hne_j : f j ≠ z0 := fun heq => hhit ⟨j, by omega, heq⟩
    have hfeq : f i = f j := by
      dsimp only [g] at hgeq
      split at hgeq <;> split at hgeq <;> omega
    exact hinj i j hij hj hfeq

/-- Universal Prime-k Cyclic Support Avoidance:
    For any prime `k`, any subset of `Z_k` omitting at least one residue `z0 < k`
    contains no non-constant cyclic `k`-AP modulo `k`. -/
theorem prime_k_proper_subset_avoids_ap (k z0 : Nat) (inS : Nat → Bool)
    (hk : IsPrimeNat k = true) (hz0 : z0 < k) (hmiss : inS z0 = false) :
    ∀ b d, b < k → 0 < d → d < k → ¬ (∀ i, i < k → inS ((b + i * d) % k) = true) := by
  intro b d _ hd1 hdk hall
  have hk2 : 2 ≤ k := by
    simp only [IsPrimeNat, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.1
  let f : Nat → Nat := fun i => (b + i * d) % k
  have hrange : ∀ i, i < k → f i < k := fun i _ => Nat.mod_lt _ (by omega)
  have hinj : ∀ i j, i < j → j < k → f i ≠ f j := by
    intro i j hij hj heq
    let δ := j - i
    have hδ1 : 1 ≤ δ := by omega
    have hδk : δ < k := by omega
    have hdvd : k ∣ δ * d := by
      let s1 := b + i * d
      let s2 := b + j * d
      have hs : s2 = s1 + δ * d := by
        calc b + j * d = b + (i + δ) * d := by rw [Nat.add_sub_cancel' (by omega)]
          _ = b + (i * d + δ * d) := by rw [Nat.add_mul]
          _ = (b + i * d) + δ * d := by omega
      have hd_sub := dvd_sub_of_mod_eq (by omega) heq
      have hsub : s2 - s1 = δ * d := by omega
      rwa [hsub] at hd_sub
    have hgcd_p : k.gcd d ∣ k := Nat.gcd_dvd_left k d
    have hgcd_d : k.gcd d ∣ d := Nat.gcd_dvd_right k d
    have hgcd_le : k.gcd d ≤ d := Nat.le_of_dvd hd1 hgcd_d
    have hcop : Nat.Coprime k d := by
      rcases isPrimeNat_dvd_eq k (k.gcd d) hk hgcd_p with h1 | hk'
      · exact h1
      · omega
    have hkδ : k ∣ δ := hcop.dvd_of_dvd_mul_right hdvd
    have : k ≤ δ := Nat.le_of_dvd hδ1 hkδ
    omega
  obtain ⟨i0, hi0, hfz0⟩ := inj_hits_target k z0 f (by omega) hz0 hrange hinj
  have ht := hall i0 hi0
  dsimp only [f] at hfz0
  rw [hfz0, hmiss] at ht
  contradiction

def z5_pals_7_5 : Array (Array Nat) := #[
  #[1, 2, 3, 4, 5],
  #[0, 2, 3, 4, 5],
  #[0, 1, 3, 4, 5],
  #[0, 1, 2, 4, 6],
  #[0, 1, 2, 3, 6]
]

theorem Z5_7_5_supports_valid : CyclicSupportAvoidsAP 5 5 5 7 z5_pals_7_5 :=
  checkCyclicSupports_sound 5 5 5 7 z5_pals_7_5 (by native_decide)

/-! ## 3. Universal Functional Reverse-Xu / Zipper-Product Lift Theorem -/

@[inline]
def rxuFn (pal : Array Nat) (s : Nat) (base : Nat → Nat) (m x : Nat) : Nat :=
  idx pal (x % m) * s + base (x / m)

/-- Any strict cyclic `k`-AP-free `r0`-coloring `pal` on `Z_m` composed with any
    `k`-AP-free functional `s`-coloring `base : Nat → Nat` on `[0, L)` yields a valid
    functional `(r0 * s)`-coloring `rxuFn pal s base m` on `[0, m * L)`. -/
theorem strict_cyclic_blowup_fn_sound (m L r0 s k : Nat)
    (pal : Array Nat) (base : Nat → Nat)
    (hk : 2 ≤ k) (_hs : 0 < s)
    (hper : IsPeriodicRestrictedGapFree r0 k (m - 1) m pal)
    (hbase : IsKapFreeFn s k L base) :
    IsKapFreeFn (r0 * s) k (m * L) (rxuFn pal s base m) := by
  rcases hper with ⟨hmpos, ⟨hsz, hpr⟩, havoid⟩
  rcases hbase with ⟨hbRange, hbAvoid⟩
  constructor
  · intro x hx
    have hxm : x % m < m := Nat.mod_lt x hmpos
    have hxL : x / m < L := div_lt_of_lt_mul_left hmpos hx
    have hp := hpr (x % m) hxm
    have hb := hbRange (x / m) hxL
    dsimp only [rxuFn]
    have h1 : idx pal (x % m) + 1 ≤ r0 := hp
    have hmul : (idx pal (x % m) + 1) * s ≤ r0 * s := Nat.mul_le_mul_right s h1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · intro a d hd had hmono
    have ha_lt : a < m * L := by
      have : 1 ≤ (k - 1) * d := Nat.mul_pos (by omega) hd
      omega
    by_cases hdm : d % m = 0
    · let q := d / m
      let a0 := a / m
      have hdq : d = m * q := by
        have hdm2 := Nat.div_add_mod d m
        change m * q + d % m = d at hdm2
        rw [hdm, Nat.add_zero] at hdm2
        exact hdm2.symm
      have hqpos : 0 < q := by
        by_cases hqz : q = 0
        · rw [hqz, Nat.mul_zero] at hdq
          omega
        · exact Nat.zero_lt_of_ne_zero hqz
      have ha_decomp : a = m * a0 + a % m := (Nat.div_add_mod a m).symm
      have hr0_lt : a % m < m := Nat.mod_lt a hmpos
      have hstep : ∀ j, (a + j * d) / m = a0 + j * q ∧ (a + j * d) % m = a % m := by
        intro j
        apply div_mod_unique hr0_lt
        calc a + j * d = (m * a0 + a % m) + j * (m * q) := by rw [← ha_decomp, hdq]
          _ = (m * a0 + m * (j * q)) + a % m := by
            rw [Nat.mul_left_comm j m q]; omega
          _ = m * (a0 + j * q) + a % m := by rw [Nat.mul_add]
      have hbound_L : a0 + (k - 1) * q < L := by
        have hlast := (hstep (k - 1)).1
        rw [← hlast]
        exact div_lt_of_lt_mul_left hmpos had
      apply hbAvoid a0 q hqpos hbound_L
      intro j hj
      have hj_lt : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      have hxL : (a + j * d) / m < L := div_lt_of_lt_mul_left hmpos (by omega)
      have ha0_lt : a0 < L := div_lt_of_lt_mul_left hmpos ha_lt
      have hbsj : base (a0 + j * q) < s := by
        rw [← (hstep j).1]; exact hbRange _ hxL
      have hbsa : base a0 < s := hbRange a0 ha0_lt
      have hmj := hmono j hj
      dsimp only [rxuFn] at hmj
      rw [(hstep j).1, (hstep j).2] at hmj
      exact Nat.add_left_cancel hmj
    · let b := a % m
      let dm := d % m
      have hbm : b < m := Nat.mod_lt a hmpos
      have hdm_lt : dm < m := Nat.mod_lt d hmpos
      have hdm_1 : 1 ≤ dm := by omega
      have hdm_m1 : dm ≤ m - 1 := by omega
      apply havoid b dm hbm hdm_1 hdm_m1
      intro j hj
      have hj_lt : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      have hxL : (a + j * d) / m < L := div_lt_of_lt_mul_left hmpos (by omega)
      have haL : a / m < L := div_lt_of_lt_mul_left hmpos ha_lt
      have hbsj : base ((a + j * d) / m) < s := hbRange _ hxL
      have hbsa : base (a / m) < s := hbRange _ haL
      have hmj := hmono j hj
      dsimp only [rxuFn] at hmj
      have hq_eq : (idx pal ((a + j * d) % m) * s + base ((a + j * d) / m)) / s =
          (idx pal (a % m) * s + base (a / m)) / s := congrArg (· / s) hmj
      have hdiv1 : (idx pal ((a + j * d) % m) * s + base ((a + j * d) / m)) / s =
          idx pal ((a + j * d) % m) :=
        (div_mod_unique hbsj (by rw [Nat.mul_comm s _])).1
      have hdiv2 : (idx pal (a % m) * s + base (a / m)) / s = idx pal (a % m) :=
        (div_mod_unique hbsa (by rw [Nat.mul_comm s _])).1
      rw [hdiv1, hdiv2] at hq_eq
      have hmod : (b + j * dm) % m = (a + j * d) % m := by
        rw [Nat.add_mod a (j * d) m, Nat.mul_mod j d m, Nat.add_mod b (j * dm) m,
            Nat.mul_mod j dm m]
        simp only [b, dm, Nat.mod_mod]
      rw [hmod]
      exact hq_eq

/-! ## 4. Functional Fractional Blow-Up Lift & Z_5 (7, 5) Lift Corollary -/

@[inline]
def blowupFn (pals : Array (Array Nat)) (base : Nat → Nat) (m x : Nat) : Nat :=
  idx (idxArr pals (x % m)) (base (x / m))

/-- Any cyclic `k`-AP-free support covering on `Z_m` with fiber size `s` composed with
    any functional `k`-AP-free `s`-coloring `base : Nat → Nat` on `[0, L)` yields a valid
    functional `r`-coloring on `[0, m * L)`. -/
theorem fractional_blowup_fn_sound (m L s r k : Nat)
    (pals : Array (Array Nat)) (base : Nat → Nat)
    (hk : 2 ≤ k)
    (hcyc : CyclicSupportAvoidsAP m k s r pals)
    (hbase : IsKapFreeFn s k L base) :
    IsKapFreeFn r k (m * L) (blowupFn pals base m) := by
  rcases hcyc with ⟨hmpos, _, _, hrange, hinj, havoid⟩
  rcases hbase with ⟨hbRange, hbAvoid⟩
  constructor
  · intro x hx
    have hxm : x % m < m := Nat.mod_lt x hmpos
    have hxL : x / m < L := div_lt_of_lt_mul_left hmpos hx
    exact hrange (x % m) (base (x / m)) hxm (hbRange (x / m) hxL)
  · intro a d hd had hmono
    have ha_lt : a < m * L := by
      have : 1 ≤ (k - 1) * d := Nat.mul_pos (by omega) hd
      omega
    have hc_lt : blowupFn pals base m a < r := by
      have ham : a % m < m := Nat.mod_lt a hmpos
      have haL : a / m < L := div_lt_of_lt_mul_left hmpos ha_lt
      exact hrange (a % m) (base (a / m)) ham (hbRange (a / m) haL)
    by_cases hdm : d % m = 0
    · let q := d / m
      let a0 := a / m
      have hdq : d = m * q := by
        have hdm2 := Nat.div_add_mod d m
        change m * q + d % m = d at hdm2
        rw [hdm, Nat.add_zero] at hdm2
        exact hdm2.symm
      have hqpos : 0 < q := by
        by_cases hqz : q = 0
        · rw [hqz, Nat.mul_zero] at hdq
          omega
        · exact Nat.zero_lt_of_ne_zero hqz
      have ha_decomp : a = m * a0 + a % m := (Nat.div_add_mod a m).symm
      have hr0_lt : a % m < m := Nat.mod_lt a hmpos
      have hstep : ∀ j, (a + j * d) / m = a0 + j * q ∧ (a + j * d) % m = a % m := by
        intro j
        apply div_mod_unique hr0_lt
        calc a + j * d = (m * a0 + a % m) + j * (m * q) := by rw [← ha_decomp, hdq]
          _ = (m * a0 + m * (j * q)) + a % m := by
            rw [Nat.mul_left_comm j m q]
            omega
          _ = m * (a0 + j * q) + a % m := by rw [Nat.mul_add]
      have hbound_L : a0 + (k - 1) * q < L := by
        have hlast := (hstep (k - 1)).1
        rw [← hlast]
        exact div_lt_of_lt_mul_left hmpos had
      apply hbAvoid a0 q hqpos hbound_L
      intro j hj
      have hxm_lt : (a + j * d) / m < L := by
        have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        exact div_lt_of_lt_mul_left hmpos (by omega)
      have hj_dm := hstep j
      have ha0_lt : a0 < L := div_lt_of_lt_mul_left hmpos ha_lt
      have hsj : base (a0 + j * q) < s := by
        rw [← hj_dm.1]
        exact hbRange ((a + j * d) / m) hxm_lt
      have hsa0 : base a0 < s := hbRange a0 ha0_lt
      have hmonoj := hmono j hj
      simp only [blowupFn] at hmonoj
      rw [hj_dm.1, hj_dm.2] at hmonoj
      exact hinj (a % m) (base (a0 + j * q)) (base a0) hr0_lt hsj hsa0 hmonoj
    · let b := a % m
      let dm := d % m
      have hbm : b < m := Nat.mod_lt a hmpos
      have hdm_lt : dm < m := Nat.mod_lt d hmpos
      have hdm_pos : 0 < dm := by omega
      apply havoid (blowupFn pals base m a) b dm hc_lt hbm hdm_pos hdm_lt
      intro j hj
      have hxm_lt : (a + j * d) / m < L := by
        have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
        exact div_lt_of_lt_mul_left hmpos (by omega)
      have hmod : (a + j * d) % m = (b + j * dm) % m := by
        rw [Nat.add_mod a (j * d) m, Nat.mul_mod j d m, Nat.add_mod b (j * dm) m,
            Nat.mul_mod j dm m]
        simp only [b, dm, Nat.mod_mod]
      refine ⟨base ((a + j * d) / m), hbRange _ hxm_lt, ?_⟩
      have hmonoj := hmono j hj
      simp only [blowupFn] at hmonoj
      rw [← hmod]
      exact hmonoj

/-- Lifting any 5-AP-free 5-coloring of `[0, L)` to a 5-AP-free 7-coloring of `[0, 5 * L)`
    via the `Z_5` `(7, 5)` fractional support cover `z5_pals_7_5`. -/
theorem W_7_5_lift_of_W_5_5 (L : Nat) (base : Nat → Nat) (hbase : IsKapFreeFn 5 5 L base) :
    IsKapFreeFn 7 5 (5 * L) (blowupFn z5_pals_7_5 base 5) :=
  fractional_blowup_fn_sound 5 L 5 7 5 z5_pals_7_5 base (by omega) Z5_7_5_supports_valid hbase

/-! ## 5. Splice Obstruction Checker & Machine-Checked Diagonal Certificates -/

def checkSplicedTail (r k m : Nat) (pal z : Array Nat) : Bool :=
  checkValidPalette r k z &&
    (anyLt k fun j => decide (idx z j ≠ idx z 0)) &&
    let N := (k - 1) * m + 1
    allLt m fun d =>
      if d == 0 then true
      else
        allLt N fun a =>
          if a + (k - 1) * d < N then
            let hitsMult := anyLt k fun j => decide ((a + j * d) % m == 0)
            if hitsMult then
              let c0 := splicedUnroll pal z m a
              anyLt k fun j => decide (splicedUnroll pal z m (a + j * d) ≠ c0)
            else true
          else true

theorem checkSplicedUnroll_eq_and (r k m : Nat) (pal z : Array Nat) :
    checkSplicedUnroll r k m pal z =
      (((2 ≤ k) && (0 < m) && checkPeriodicKapFree r k (m - 1) m pal) && checkSplicedTail r k m pal z) := by
  simp only [checkSplicedUnroll, checkSplicedTail, Bool.and_assoc]

def checkNoSplicedUnroll3 (r m : Nat) (pal : Array Nat) : Bool :=
  allLt r fun z0 =>
    allLt r fun z1 =>
      allLt r fun z2 =>
        !(checkSplicedTail r 3 m pal #[z0, z1, z2])

theorem checkNoSplicedUnroll3_sound (r m : Nat) (pal : Array Nat)
    (h : checkNoSplicedUnroll3 r m pal = true) :
    ∀ z0 z1 z2, z0 < r → z1 < r → z2 < r →
      checkSplicedUnroll r 3 m pal #[z0, z1, z2] = false := by
  intro z0 z1 z2 hz0 hz1 hz2
  have h0 := allLt_sound r _ h z0 hz0
  have h1 := allLt_sound r _ h0 z1 hz1
  have h2 := allLt_sound r _ h1 z2 hz2
  simp only [Bool.not_eq_true'] at h2
  rw [checkSplicedUnroll_eq_and, h2, Bool.and_false]

def pal53_m85 : Array Nat := decodeDigits "4100422312124313113221440343410303304431120101320200211033423230424224332001404021414"

def w53_170_arr : Array Nat := decodeDigits "41004223121243131132214403434103033044311201013202002110334232304242243320014040214144100422312124313113221440343410303304431120101320200211033423230424224332001404021414"

theorem W_5_3_pal85_strict : IsPeriodicRestrictedGapFree 5 3 84 85 pal53_m85 :=
  checkPeriodicKapFree_sound 5 3 84 85 pal53_m85 (by native_decide)

theorem W_5_3_gt_170 : IsKapFreeColoring 5 3 170 w53_170_arr :=
  checkKapFreeColoring_sound 5 3 170 w53_170_arr (by omega) (by native_decide)

theorem W_5_3_m85_no_splice : ∀ z0 z1 z2, z0 < 5 → z1 < 5 → z2 < 5 →
    checkSplicedUnroll 5 3 85 pal53_m85 #[z0, z1, z2] = false :=
  checkNoSplicedUnroll3_sound 5 85 pal53_m85 (by native_decide)

def pal44_m349 : Array Nat := decodeDigits "0012223330310300021001201002121013312211102132132210133322332313210002213232202320123020013222023331211123010200333203013202220333211310133231200030013032123201331121310210331311230231303311320103012132212220310113231330111200020132120111220232103330311102000132202103201020010130022230131011001113230013013023330031132303022320322302221231211100032"

theorem W_4_4_gt_1048_spliced : IsKapFreeFn 4 4 1048 (splicedUnroll pal44_m349 #[0, 0, 0, 1] 349) :=
  checkSplicedUnroll_sound 4 4 349 pal44_m349 #[0, 0, 0, 1] (by native_decide)

def pal54_m751 : Array Nat := decodeDigits "0011212132203322443332124243323201024244403423310230004144314033142213330033010204104003314443241432411213100223030340200011434320003434214342431313414111231431130022130110144342200101034434012000403103232134234124101331324014421042041233141210232101400241321314134102430230220444033200412340214203200022212033442204442221421013323024431024221324030441023431101121112312410004400014213211121101134320144030423122420134420323310124122244402244330212220002302412043214002330444022032034201431413123142004101232012141332140240124410423133101421432431232301304000210434430101002243441011031220031134132111414313134243412434300023434110002043030322001312114234142344413300401402010330033312241330413441400032013324304442420102323342421233344223302231212110"

theorem W_5_4_gt_2254_spliced : IsKapFreeFn 5 4 2254 (splicedUnroll pal54_m751 #[0, 0, 0, 1] 751) :=
  checkSplicedUnroll_sound 5 4 751 pal54_m751 #[0, 0, 0, 1] (by native_decide)

def pal35_m543 : Array Nat := decodeDigits "010202012121100220211211212002011102000111000110010020102222100111212122102201220210122200200202120000101202222122001020222102220110010020211020212221012212001001000100221122012200012101012020221100102202202011012221011122211122112110121000021122202020021001200102120001101101020111121201000020011210100021000122112110102210102000212002011211211121100220012001112021212010100221121001001012212000212220002220022022120211110220001010110211201121020111221221210122220201211110112202121110211120022022121002121011102011012202202220221100112011222"

theorem W_3_5_pal543_strict : IsPeriodicRestrictedGapFree 3 5 542 543 pal35_m543 :=
  checkPeriodicKapFree_sound 3 5 542 543 pal35_m543 (by native_decide)

theorem W_3_5_gt_2173_spliced : IsKapFreeFn 3 5 2173 (splicedUnroll pal35_m543 #[0, 0, 0, 0, 1] 543) :=
  checkSplicedUnroll_sound 3 5 543 pal35_m543 #[0, 0, 0, 0, 1] (by native_decide)


end VdwCerts
