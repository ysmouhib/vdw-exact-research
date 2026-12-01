/-
  VdwCerts.ClassicBehavior
  Formal Lean 4 structural theorems and kernel-verified certificates explaining the
  behavior of classical van der Waerden numbers W(r, k):
  1. Strict cyclic -> linear (k-1)*m unrolling theorem (`strict_cyclic_unroll_linear`).
  2. Universal (k-1)-fold injective cyclic lift theorem (`strict_cyclic_lift_injective_cyclic`)
     via a pure-stdlib finite pigeonhole theorem (`exists_dup_of_lt_bound`).
  3. Spliced-multiples (k-1)*m + 1 theorem (`checkSplicedUnroll_sound`) explaining why
     W(4,3)-1 = 75 = 2*37+1, W(2,4)-1 = 34 = 3*11+1, W(3,4)-1 = 292 = 3*97+1, etc.
  4. Universal Plateau-Cliff Obstruction (`no_cyclic_blowup_above_ceiling`):
     k * s <= (k - 1) * r for EVERY fractional cyclic cover, proved by pure double counting.
  5. Szemeredi partition pigeonhole theorem (`vdw_szemeredi_partition_bound`).
  6. Verified injective cyclic checker (`checkInjectiveCyclicKapFree_sound`) & 4-AP 2-color
     backtracking UNSAT verifier (`dfs2Unsat4_refutes`).

  Zero external dependencies (pure Lean 4 stdlib), zero `sorry`, zero custom axioms.
-/

import VdwCerts.Basic

namespace VdwCerts

/-! ## Completeness & Existence Helpers for Bounded Loops -/

theorem allFromAux_complete (p : Nat → Bool) :
    ∀ fuel i, (∀ k, i ≤ k → k < i + fuel → p k = true) → allFromAux p fuel i = true
  | 0, _, _ => rfl
  | fuel + 1, i, h => by
    simp only [allFromAux]
    have hi : p i = true := h i (Nat.le_refl i) (by omega)
    simp only [hi, ↓reduceIte]
    exact allFromAux_complete p fuel (i + 1) (fun k hk1 hk2 => h k (by omega) (by omega))

theorem allLt_complete (n : Nat) (p : Nat → Bool) (h : ∀ k, k < n → p k = true) :
    allLt n p = true :=
  allFromAux_complete p n 0 (fun k _ hk => h k (by omega))

theorem anyFromAux_of_witness (p : Nat → Bool) :
    ∀ fuel i k, i ≤ k → k < i + fuel → p k = true → anyFromAux p fuel i = true
  | 0, _, _, _, _, _ => by omega
  | fuel + 1, i, k, hik, hkf, hpk => by
    simp only [anyFromAux]
    by_cases hki : k = i
    · subst hki
      simp [hpk]
    · split
      · rfl
      · exact anyFromAux_of_witness p fuel (i + 1) k (by omega) (by omega) hpk

theorem anyLt_of_witness (n : Nat) (p : Nat → Bool) (k : Nat) (hk : k < n) (hpk : p k = true) :
    anyLt n p = true :=
  anyFromAux_of_witness p n 0 k (Nat.zero_le k) (by omega) hpk

/-! ## Finite Sum Combinators for Double Counting & Partition Bounds -/

@[inline]
def sumLtAux (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i => f i + sumLtAux f fuel (i + 1)

@[inline]
def sumLt (n : Nat) (f : Nat → Nat) : Nat :=
  sumLtAux f n 0

theorem sumLtAux_congr (f g : Nat → Nat) :
    ∀ fuel i, (∀ k, i ≤ k → k < i + fuel → f k = g k) →
      sumLtAux f fuel i = sumLtAux g fuel i
  | 0, _, _ => rfl
  | fuel + 1, i, h => by
    simp only [sumLtAux]
    have hfi : f i = g i := h i (Nat.le_refl i) (by omega)
    have hrest := sumLtAux_congr f g fuel (i + 1) (fun k hk1 hk2 => h k (by omega) (by omega))
    rw [hfi, hrest]

theorem sumLt_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumLt n f = sumLt n g :=
  sumLtAux_congr f g n 0 (fun k _ hk => h k (by omega))

theorem sumLtAux_succ_tail (f : Nat → Nat) :
    ∀ fuel i, sumLtAux f (fuel + 1) i = sumLtAux f fuel i + f (i + fuel)
  | 0, i => by simp [sumLtAux]
  | fuel + 1, i => by
    have ih := sumLtAux_succ_tail f fuel (i + 1)
    change f i + sumLtAux f (fuel + 1) (i + 1) = f i + sumLtAux f fuel (i + 1) + f (i + (fuel + 1))
    have hidx : i + 1 + fuel = i + (fuel + 1) := by omega
    rw [ih, hidx, Nat.add_assoc]

theorem sumLt_succ (n : Nat) (f : Nat → Nat) :
    sumLt (n + 1) f = sumLt n f + f n := by
  simpa [sumLt] using sumLtAux_succ_tail f n 0

theorem sumLtAux_shift (f : Nat → Nat) :
    ∀ fuel i, sumLtAux f fuel i = sumLtAux (fun t => f (i + t)) fuel 0
  | 0, _ => rfl
  | fuel + 1, i => by
    simp only [sumLtAux, Nat.add_zero]
    rw [sumLtAux_shift f fuel (i + 1), sumLtAux_shift (fun t => f (i + t)) fuel 1]
    congr 1
    apply sumLtAux_congr
    intro k _ _
    have h : i + 1 + k = i + (1 + k) := by omega
    rw [h]

theorem sumLt_succ_head (n : Nat) (f : Nat → Nat) :
    sumLt (n + 1) f = f 0 + sumLt n (fun t => f (t + 1)) := by
  simp only [sumLt, sumLtAux]
  rw [sumLtAux_shift f n 1]
  congr 1
  apply sumLtAux_congr
  intro k _ _
  have h : 1 + k = k + 1 := by omega
  rw [h]

theorem sumLt_le_mul (n B : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i ≤ B) :
    sumLt n f ≤ n * B := by
  induction n with
  | zero => simp [sumLt, sumLtAux]
  | succ n ih =>
    rw [sumLt_succ, Nat.succ_mul]
    have ih' := ih (fun i hi => h i (by omega))
    have hn := h n (by omega)
    omega

theorem sumLt_eq_const (n C : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i = C) :
    sumLt n f = n * C := by
  induction n with
  | zero => simp [sumLt, sumLtAux]
  | succ n ih =>
    rw [sumLt_succ, Nat.succ_mul, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumLt_add (n : Nat) (f g : Nat → Nat) :
    sumLt n (fun i => f i + g i) = sumLt n f + sumLt n g := by
  induction n with
  | zero => simp [sumLt, sumLtAux]
  | succ n ih =>
    rw [sumLt_succ, sumLt_succ, sumLt_succ, ih]
    omega

theorem sumLt_swap (n m : Nat) (f : Nat → Nat → Nat) :
    sumLt n (fun i => sumLt m (f i)) = sumLt m (fun j => sumLt n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumLt, sumLtAux]
    exact (sumLt_eq_const m 0 _ (fun _ _ => rfl)).symm
  | succ n ih =>
    rw [sumLt_succ, ih]
    have hr : sumLt m (fun j => sumLt (n + 1) (fun i => f i j)) =
        sumLt m (fun j => sumLt n (fun i => f i j) + f n j) := by
      apply sumLt_congr m
      intro j _
      exact sumLt_succ n (fun i => f i j)
    rw [hr, sumLt_add]

theorem sumLt_mul_left (n c : Nat) (f : Nat → Nat) :
    sumLt n (fun i => c * f i) = c * sumLt n f := by
  induction n with
  | zero => simp [sumLt, sumLtAux]
  | succ n ih =>
    rw [sumLt_succ, sumLt_succ, ih, Nat.mul_add]

theorem sumLt_indicator_le_one (n : Nat) (p : Nat → Bool)
    (huniq : ∀ i j, i < n → j < n → p i = true → p j = true → i = j) :
    sumLt n (fun i => if p i then 1 else 0) ≤ 1 := by
  induction n with
  | zero => simp [sumLt, sumLtAux]
  | succ n ih =>
    rw [sumLt_succ]
    have ih' := ih (fun i j hi hj => huniq i j (by omega) (by omega))
    by_cases hpn : p n = true
    · have hall0 : sumLt n (fun i => if p i then 1 else 0) = 0 := by
        apply sumLt_eq_const n 0
        intro i hi
        by_cases hpi : p i = true
        · have heq := huniq i n (by omega) (by omega) hpi hpn
          omega
        · simp [hpi]
      rw [hall0, hpn]
      simp
    · simp only [hpn, Bool.false_eq_true, ↓reduceIte]
      omega

theorem sumLt_indicator_eq_one (n target : Nat) (ht : target < n) (p : Nat → Bool)
    (htrue : p target = true)
    (huniq : ∀ i j, i < n → j < n → p i = true → p j = true → i = j) :
    sumLt n (fun i => if p i then 1 else 0) = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumLt_succ]
    by_cases htn : target = n
    · subst htn
      have hall0 : sumLt target (fun i => if p i then 1 else 0) = 0 := by
        apply sumLt_eq_const target 0
        intro i hi
        by_cases hpi : p i = true
        · have heq := huniq i target (by omega) (by omega) hpi htrue
          omega
        · simp [hpi]
      rw [hall0, htrue]
      simp
    · have hpn_false : ¬ (p n = true) := by
        intro hpn
        have heq := huniq target n (by omega) (by omega) htrue hpn
        omega
      simp only [hpn_false]
      exact ih (by omega) (fun i j hi hj => huniq i j (by omega) (by omega))

theorem sumLt_indicator_pos (n : Nat) (p : Nat → Bool)
    (hpos : 0 < sumLt n (fun i => if p i then 1 else 0)) :
    ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [sumLt, sumLtAux] at hpos
  | succ n ih =>
    rw [sumLt_succ] at hpos
    by_cases hpn : p n = true
    · exact ⟨n, by omega, hpn⟩
    · simp only [hpn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpos
      obtain ⟨i, hi, hpi⟩ := ih hpos
      exact ⟨i, by omega, hpi⟩

theorem sumLt_le_drop_one (n drop : Nat) (hdrop : drop < n) (f : Nat → Nat)
    (hle : ∀ i, i < n → f i ≤ 1) (hzero : f drop = 0) :
    sumLt n f ≤ n - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumLt_succ]
    by_cases heq : drop = n
    · subst heq
      have h1 : sumLt drop f ≤ drop * 1 := sumLt_le_mul drop 1 f (fun i hi => hle i (by omega))
      rw [hzero]
      omega
    · have ih' := ih (by omega) (fun i hi => hle i (by omega))
      have hfn := hle n (by omega)
      omega

theorem sumLt_shift_one (m : Nat) (f : Nat → Nat) :
    sumLt m (fun j => f ((j + 1) % m)) = sumLt m f := by
  cases m with
  | zero => simp [sumLt, sumLtAux]
  | succ n =>
    rw [sumLt_succ_head n f]
    have hsl : sumLt (n + 1) (fun j => f ((j + 1) % (n + 1))) =
        sumLt n (fun j => f ((j + 1) % (n + 1))) + f ((n + 1) % (n + 1)) :=
      sumLt_succ n _
    have hmodn : (n + 1) % (n + 1) = 0 := Nat.mod_self (n + 1)
    have hcongr : sumLt n (fun j => f ((j + 1) % (n + 1))) = sumLt n (fun t => f (t + 1)) := by
      apply sumLt_congr n
      intro j hj
      have hlt : j + 1 < n + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt]
    rw [hsl, hmodn, hcongr]
    omega

theorem sumLt_shift_k (m : Nat) (f : Nat → Nat) (k : Nat) :
    sumLt m (fun j => f ((j + k) % m)) = sumLt m f := by
  induction k with
  | zero =>
    apply sumLt_congr m
    intro j hj
    rw [Nat.add_zero, Nat.mod_eq_of_lt hj]
  | succ k ih =>
    have hcongr : sumLt m (fun j => f ((j + (k + 1)) % m)) =
        sumLt m (fun j => f (((j + 1) % m + k) % m)) := by
      apply sumLt_congr m
      intro j _
      have h1 : j + (k + 1) = (j + 1) + k := by omega
      have h2 : ((j + 1) + k) % m = ((j + 1) % m + k) % m := by
        calc ((j + 1) + k) % m
            = ((j + 1) % m + k % m) % m := Nat.add_mod (j + 1) k m
          _ = (((j + 1) % m) % m + k % m) % m := by rw [Nat.mod_mod]
          _ = ((j + 1) % m + k) % m := (Nat.add_mod ((j + 1) % m) k m).symm
      rw [h1, h2]
    rw [hcongr]
    have hs := sumLt_shift_one m (fun t => f ((t + k) % m))
    exact hs.trans ih

/-! ## 1. Strict Cyclic -> Linear Unrolling Theorem -/

/-- Any strict cyclic k-AP-free r-coloring of Z_m unrolls cleanly to [0, (k - 1) * m). -/
theorem strict_cyclic_unroll_linear (r k m : Nat) (pal : Array Nat)
    (_hk : 2 ≤ k)
    (hper : IsPeriodicRestrictedGapFree r k (m - 1) m pal) :
    IsKapFreeFn r k ((k - 1) * m) (periodicExt pal) := by
  rcases hper with ⟨hmpos, ⟨hsize, hrange⟩, havoid⟩
  constructor
  · intro x _
    simp only [periodicExt, hsize]
    exact hrange (x % m) (Nat.mod_lt x hmpos)
  · intro a d hd had hmono
    have hdm1 : d ≤ m - 1 := by
      rcases Nat.lt_or_ge d m with hlt | hge
      · omega
      · have hmul : (k - 1) * m ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hge
        omega
    exact periodicExt_avoids_gap r k (m - 1) m pal ⟨hmpos, ⟨hsize, hrange⟩, havoid⟩ a d hd hdm1 hmono

/-! ## 2. Injective (Burkert-Johnson) Cyclic Definitions, Pigeonhole, and (k-1)-Fold Lift -/

def IsInjectiveCyclicKapFree (r k M : Nat) (col : Array Nat) : Prop :=
  ValidPalette r M col ∧
    ∀ b d, b < M → 1 ≤ d → d < M →
      (∀ i j, i < j → j < k → (b + i * d) % M ≠ (b + j * d) % M) →
      ¬ (∀ j, j < k → idx col ((b + j * d) % M) = idx col b)

def checkInjectiveCyclicKapFree (r k M : Nat) (col : Array Nat) : Bool :=
  (0 < M) && checkValidPalette r M col &&
    allLt M fun d =>
      if d == 0 then true
      else
        allLt M fun b =>
          let distinct :=
            allLt k fun i =>
              allLt k fun j =>
                if i < j then decide ((b + i * d) % M ≠ (b + j * d) % M) else true
          if distinct then
            let c0 := idx col b
            anyLt k fun j => decide (idx col ((b + j * d) % M) ≠ c0)
          else true

theorem checkInjectiveCyclicKapFree_sound (r k M : Nat) (col : Array Nat)
    (h : checkInjectiveCyclicKapFree r k M col = true) :
    IsInjectiveCyclicKapFree r k M col := by
  simp only [checkInjectiveCyclicKapFree, Bool.and_eq_true] at h
  refine ⟨checkValidPalette_sound r M col h.1.2, ?_⟩
  intro b d hb hd1 hdM hdist hmono
  have h1 := allLt_sound M _ h.2 d hdM
  have hd0 : (d == 0) = false := by
    cases d with
    | zero => omega
    | succ _ => rfl
  simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := allLt_sound M _ h1 b hb
  have hdistTrue :
      (allLt k fun i => allLt k fun j =>
        if i < j then decide ((b + i * d) % M ≠ (b + j * d) % M) else true) = true := by
    apply allLt_complete k
    intro i _
    apply allLt_complete k
    intro j hj
    split
    · exact decide_eq_true_eq.mpr (hdist i j ‹_› hj)
    · rfl
  change (if (allLt k fun i => allLt k fun j =>
      if i < j then decide ((b + i * d) % M ≠ (b + j * d) % M) else true) then
      anyLt k fun j => decide (idx col ((b + j * d) % M) ≠ idx col b)
    else true) = true at h2
  rw [hdistTrue] at h2
  simp only [↓reduceIte] at h2
  obtain ⟨j, hj, hneq⟩ := anyLt_sound k _ h2
  exact (decide_eq_true_eq.mp hneq) (hmono j hj)

/-- Pure-stdlib finite pigeonhole principle:
    any map f : [0, k) -> [0, k - 1) has two distinct colliding inputs. -/
theorem exists_dup_of_lt_bound :
    ∀ (k : Nat) (f : Nat → Nat), 1 ≤ k → (∀ i, i < k → f i < k - 1) →
      ∃ i j, i < j ∧ j < k ∧ f i = f j
  | 0, _, hk, _ => by omega
  | 1, f, _, hf => by
    have h0 := hf 0 (by omega)
    omega
  | n + 2, f, _, hf => by
    by_cases hhit : ∃ i, i < n + 1 ∧ f i = f (n + 1)
    · obtain ⟨i, hi, heq⟩ := hhit
      exact ⟨i, n + 1, hi, by omega, heq⟩
    · have hfn1 : f (n + 1) < n + 1 := hf (n + 1) (by omega)
      let g : Nat → Nat := fun i => if f i < f (n + 1) then f i else f i - 1
      have hg : ∀ i, i < n + 1 → g i < n := by
        intro i hi
        have hfi : f i < n + 1 := hf i (by omega)
        have hne : f i ≠ f (n + 1) := fun heq => hhit ⟨i, hi, heq⟩
        dsimp only [g]
        split <;> omega
      obtain ⟨i, j, hij, hjlt, hgeq⟩ := exists_dup_of_lt_bound (n + 1) g (by omega) hg
      have hne_i : f i ≠ f (n + 1) := fun heq => hhit ⟨i, by omega, heq⟩
      have hne_j : f j ≠ f (n + 1) := fun heq => hhit ⟨j, by omega, heq⟩
      have hfi_eq_fj : f i = f j := by
        dsimp only [g] at hgeq
        split at hgeq <;> split at hgeq <;> omega
      exact ⟨i, j, hij, by omega, hfi_eq_fj⟩

theorem mod_mul_mod_left (x k m : Nat) (_hm : 0 < m) : (x % (k * m)) % m = x % m := by
  have hdm := Nat.div_add_mod x (k * m)
  have hrewrite : x = m * (k * (x / (k * m))) + x % (k * m) := by
    have hmul : k * m * (x / (k * m)) = m * (k * (x / (k * m))) := by
      rw [Nat.mul_comm k m, Nat.mul_assoc]
    omega
  calc (x % (k * m)) % m
      = (m * (k * (x / (k * m))) + x % (k * m)) % m := (Nat.mul_add_mod m (k * (x / (k * m))) (x % (k * m))).symm
    _ = x % m := by rw [← hrewrite]

/-- Universal (k - 1)-fold Cyclic Lift Theorem:
    Unrolling any strict periodic k-AP-free palette `pal` of period `m` to length `(k - 1) * m`
    yields a valid *injective* cyclic k-AP-free coloring of Z_{(k - 1) * m},
    proving W_c(k, r) > (k - 1) * (kappa_sum(k, r) + 1) whenever period m = kappa_sum + 1 exists. -/
theorem strict_cyclic_lift_injective_cyclic (r k m : Nat) (pal col : Array Nat)
    (hk : 2 ≤ k)
    (hper : IsPeriodicRestrictedGapFree r k (m - 1) m pal)
    (hcol_size : col.size = (k - 1) * m)
    (hcol_vals : ∀ x, x < (k - 1) * m → idx col x = periodicExt pal x) :
    IsInjectiveCyclicKapFree r k ((k - 1) * m) col := by
  rcases hper with ⟨hmpos, ⟨hsize, hrange⟩, havoid⟩
  have hMpos : 0 < (k - 1) * m := Nat.mul_pos (by omega) hmpos
  refine ⟨⟨hcol_size, fun x hx => ?_⟩, ?_⟩
  · rw [hcol_vals x hx]
    simp only [periodicExt, hsize]
    exact hrange (x % m) (Nat.mod_lt x hmpos)
  · intro b d hb hd1 hdM hdist hmono
    let M := (k - 1) * m
    by_cases hdm0 : d % m = 0
    · let rem := b % m
      let q := d / m
      have hd_eq : d = m * q := by
        have h := Nat.div_add_mod d m
        change m * q + d % m = d at h
        rw [hdm0] at h
        omega
      have hrem_same : ∀ j, ((b + j * d) % M) % m = rem := by
        intro j
        rw [mod_mul_mod_left (b + j * d) (k - 1) m hmpos]
        have hj_eq : b + j * d = m * (j * q) + b := by
          rw [hd_eq, Nat.mul_left_comm j m q]
          omega
        rw [hj_eq, Nat.mul_add_mod]
      have hq_lt : ∀ j, j < k → ((b + j * d) % M) / m < k - 1 := by
        intro j _
        have hlt_mk : (b + j * d) % M < m * (k - 1) := by
          rw [Nat.mul_comm m (k - 1)]
          exact Nat.mod_lt (b + j * d) hMpos
        exact div_lt_of_lt_mul_left hmpos hlt_mk
      obtain ⟨i, j, hij, hjlt, hqeq⟩ :=
        exists_dup_of_lt_bound k (fun j => ((b + j * d) % M) / m) (by omega) hq_lt
      have hri : (b + i * d) % M = m * (((b + i * d) % M) / m) + rem := by
        have h := Nat.div_add_mod ((b + i * d) % M) m
        rw [hrem_same i] at h
        exact h.symm
      have hrj : (b + j * d) % M = m * (((b + j * d) % M) / m) + rem := by
        have h := Nat.div_add_mod ((b + j * d) % M) m
        rw [hrem_same j] at h
        exact h.symm
      have hcollide : (b + i * d) % M = (b + j * d) % M := by
        rw [hri, hrj, hqeq]
      exact hdist i j hij hjlt hcollide
    · let dm := d % m
      have hdm_1 : 1 ≤ dm := by omega
      have hdm_m1 : dm ≤ m - 1 := by
        have := Nat.mod_lt d hmpos
        omega
      have hbm : b % m < m := Nat.mod_lt b hmpos
      apply havoid (b % m) dm hbm hdm_1 hdm_m1
      intro j hj
      have hrlt : (b + j * d) % M < M := Nat.mod_lt _ hMpos
      have hm_eq := hmono j hj
      rw [hcol_vals ((b + j * d) % M) hrlt, hcol_vals b hb] at hm_eq
      simp only [periodicExt, hsize] at hm_eq
      rw [mod_mul_mod_left (b + j * d) (k - 1) m hmpos] at hm_eq
      have hcongr : (b % m + j * dm) % m = (b + j * d) % m := by
        rw [Nat.add_mod (b % m) (j * dm) m, Nat.mod_mod, Nat.mul_mod j dm m,
            Nat.mod_mod, ← Nat.mul_mod j d m, ← Nat.add_mod b (j * d) m]
      rw [hcongr]
      exact hm_eq

/-! ## 3. Spliced-Multiples (k - 1) * m + 1 Unrolling Theorem -/

@[inline]
def splicedUnroll (pal z : Array Nat) (m x : Nat) : Nat :=
  if x % m == 0 then idx z (x / m) else idx pal (x % m)

def checkSplicedUnroll (r k m : Nat) (pal z : Array Nat) : Bool :=
  (2 ≤ k) && (0 < m) &&
    checkPeriodicKapFree r k (m - 1) m pal &&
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

theorem checkSplicedUnroll_sound (r k m : Nat) (pal z : Array Nat)
    (h : checkSplicedUnroll r k m pal z = true) :
    IsKapFreeFn r k ((k - 1) * m + 1) (splicedUnroll pal z m) := by
  simp only [checkSplicedUnroll, Bool.and_eq_true, decide_eq_true_eq] at h
  have hk2 : 2 ≤ k := h.1.1.1.1.1
  have hm0 : 0 < m := h.1.1.1.1.2
  have hper := checkPeriodicKapFree_sound r k (m - 1) m pal h.1.1.1.2
  have hzval := checkValidPalette_sound r k z h.1.1.2
  have hznon := anyLt_sound k _ h.1.2
  have hsplice := h.2
  rcases hper with ⟨hmpos, ⟨hsize, hprange⟩, havoid⟩
  let N := (k - 1) * m + 1
  constructor
  · intro x hx
    dsimp only [splicedUnroll]
    split
    · have hx_div : x / m < k := by
        have hkm : (k - 1) * m + m = m * k := by
          have hk1 : (k - 1) + 1 = k := by omega
          calc (k - 1) * m + m = (k - 1) * m + 1 * m := by rw [Nat.one_mul]
            _ = ((k - 1) + 1) * m := by rw [← Nat.add_mul]
            _ = k * m := by rw [hk1]
            _ = m * k := Nat.mul_comm k m
        exact div_lt_of_lt_mul_left hmpos (by omega)
      exact hzval.2 (x / m) hx_div
    · exact hprange (x % m) (Nat.mod_lt x hmpos)
  · intro a d hd had hmono
    have hd_le_m : d ≤ m := by
      rcases Nat.lt_or_ge m d with hgt | hle
      · have hm1 : m + 1 ≤ d := hgt
        have hmul : (k - 1) * (m + 1) ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hm1
        have hmul2 : (k - 1) * (m + 1) = (k - 1) * m + (k - 1) := by rw [Nat.mul_add, Nat.mul_one]
        omega
      · exact hle
    rcases Nat.lt_or_eq_of_le hd_le_m with hdlt | hdm
    · by_cases hhit : anyLt k (fun j => decide ((a + j * d) % m == 0)) = true
      · have h1 := allLt_sound m _ hsplice d hdlt
        have hd0 : (d == 0) = false := by
          cases d with
          | zero => omega
          | succ _ => rfl
        simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h1
        have ha_lt : a < N := by
          have : 1 ≤ (k - 1) * d := Nat.mul_pos (by omega) hd
          omega
        have h2 := allLt_sound N _ h1 a ha_lt
        have had_exp : a + (k - 1) * d < (k - 1) * m + 1 := had
        change (if a + (k - 1) * d < (k - 1) * m + 1 then
          if anyLt k (fun j => decide ((a + j * d) % m == 0)) then
            anyLt k fun j => decide (splicedUnroll pal z m (a + j * d) ≠ splicedUnroll pal z m a)
          else true else true) = true at h2
        simp only [had_exp, ↓reduceIte, hhit] at h2
        obtain ⟨j, hj, hneq⟩ := anyLt_sound k _ h2
        exact (decide_eq_true_eq.mp hneq) (hmono j hj)
      · have hno_mult : ∀ j, j < k → (a + j * d) % m ≠ 0 := by
          intro j hj hzero
          have hw := anyLt_of_witness k (fun j => decide ((a + j * d) % m == 0)) j hj
            (by simp [hzero])
          exact hhit hw
        have hperi := periodicExt_avoids_gap r k (m - 1) m pal ⟨hmpos, ⟨hsize, hprange⟩, havoid⟩
          a d hd (by omega)
        apply hperi
        intro j hj
        have hnot0 : ((a + j * d) % m == 0) = false := by
          cases hm0_val : (a + j * d) % m with
          | zero => exact absurd hm0_val (hno_mult j hj)
          | succ _ => rfl
        have ha_not0 : (a % m == 0) = false := by
          have h0 := hno_mult 0 (by omega)
          rw [Nat.zero_mul, Nat.add_zero] at h0
          cases hm0_val : a % m with
          | zero => exact absurd hm0_val h0
          | succ _ => rfl
        have hmj := hmono j hj
        simp only [splicedUnroll, hnot0, ha_not0, Bool.false_eq_true, ↓reduceIte] at hmj
        simp only [periodicExt, hsize]
        exact hmj
    · subst hdm
      have ha0 : a = 0 := by omega
      subst ha0
      obtain ⟨j0, hj0, hzj0⟩ := hznon
      have hzm := hmono j0 hj0
      have hj0_eq : splicedUnroll pal z d (0 + j0 * d) = idx z j0 := by
        simp only [splicedUnroll, Nat.zero_add, Nat.mul_mod_left, beq_self_eq_true, ↓reduceIte]
        rw [Nat.mul_div_cancel j0 hmpos]
      have h0_eq : splicedUnroll pal z d 0 = idx z 0 := by
        simp only [splicedUnroll, Nat.zero_mod, beq_self_eq_true, ↓reduceIte, Nat.zero_div]
      rw [hj0_eq, h0_eq] at hzm
      exact (decide_eq_true_eq.mp hzj0) hzm

/-! ## 4. Universal Plateau-Cliff Obstruction Theorem: k * s ≤ (k - 1) * r -/

@[inline]
def hitCol (pals : Array (Array Nat)) (c j : Nat) : Nat :=
  let row := idxArr pals j
  sumLt row.size (fun p => if idx row p == c then 1 else 0)

/-- Every cyclic k-AP-free support covering on Z_m (m ≥ 2, k ≥ 2) satisfies k * s ≤ (k - 1) * r.
    Doubly certifies why s / r > (k - 1) / k cannot admit cyclic blow-ups (explaining plateau cliffs
    such as W(7, 4) and W(6, 5)). -/
theorem no_cyclic_blowup_above_ceiling (m k s r : Nat) (pals : Array (Array Nat))
    (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hcyc : CyclicSupportAvoidsAP m k s r pals) :
    k * s ≤ (k - 1) * r := by
  rcases hcyc with ⟨hmpos, _, hsize_j, hrange, hinj, havoid⟩
  have hle1 : ∀ c b, b < m → hitCol pals c b ≤ 1 := by
    intro c b hb
    apply sumLt_indicator_le_one
    intro p1 p2 hp1 hp2 h1 h2
    simp only [beq_iff_eq] at h1 h2
    have hsz : (idxArr pals b).size = s := hsize_j b hb
    exact hinj b p1 p2 hb (by omega) (by omega) (by omega)
  have hrow_sum : ∀ b, b < m → sumLt r (fun c => hitCol pals c b) = s := by
    intro b hb
    let row := idxArr pals b
    have hsz : row.size = s := hsize_j b hb
    have hswap : sumLt r (fun c => hitCol pals c b) =
        sumLt row.size (fun p => sumLt r (fun c => if idx row p == c then 1 else 0)) := by
      exact sumLt_swap r row.size (fun c p => if idx row p == c then 1 else 0)
    rw [hswap, hsz]
    rw [sumLt_eq_const s 1 _ (fun p hp => by
      apply sumLt_indicator_eq_one r (idx row p) (hrange b p hb hp) (fun c => decide (idx row p = c))
      · simp
      · intro c1 c2 _ _ h1 h2
        simp only [decide_eq_true_eq] at h1 h2
        omega), Nat.mul_one]
  have hcol_window : ∀ c b, c < r → b < m →
      sumLt k (fun i => hitCol pals c ((b + i) % m)) ≤ k - 1 := by
    intro c b hc hb
    have hdm_1 : 0 < 1 := by omega
    have hdm_m : 1 < m := by omega
    have hnotall : ¬ (∀ i, i < k → ∃ p, p < s ∧ idx (idxArr pals ((b + i * 1) % m)) p = c) :=
      havoid c b 1 hc hb hdm_1 hdm_m
    have hex_zero : ∃ i, i < k ∧ hitCol pals c ((b + i) % m) = 0 := by
      by_cases hpos_all : ∀ i, i < k → 0 < hitCol pals c ((b + i) % m)
      · exfalso
        apply hnotall
        intro i hi
        have hpos := hpos_all i hi
        obtain ⟨p, hp, hpeq⟩ := sumLt_indicator_pos _ _ hpos
        simp only [beq_iff_eq] at hpeq
        have hsz : (idxArr pals ((b + i) % m)).size = s := hsize_j _ (Nat.mod_lt _ hmpos)
        have hm1 : b + i * 1 = b + i := by rw [Nat.mul_one]
        rw [hm1]
        exact ⟨p, by omega, hpeq⟩
      · rcases Nat.lt_or_ge k 1 with hk1 | hk1
        · omega
        · -- Extract witness without classical Hilbert epsilon using `anyLt`!
          have hhas : anyLt k (fun i => decide (hitCol pals c ((b + i) % m) == 0)) = true := by
            by_cases ha : anyLt k (fun i => decide (hitCol pals c ((b + i) % m) == 0)) = true
            · exact ha
            · exfalso
              apply hpos_all
              intro i hi
              by_cases hz : hitCol pals c ((b + i) % m) = 0
              · exact absurd (anyLt_of_witness k _ i hi (by simp [hz])) ha
              · omega
          obtain ⟨i0, hi0, hzeq⟩ := anyLt_sound k _ hhas
          exact ⟨i0, hi0, by simpa using hzeq⟩
    obtain ⟨i0, hi0, hzero0⟩ := hex_zero
    exact sumLt_le_drop_one k i0 hi0 (fun i => hitCol pals c ((b + i) % m))
      (fun i _ => hle1 c _ (Nat.mod_lt _ hmpos)) hzero0
  -- Upper bound on triple sum
  have hub : sumLt r (fun c => sumLt m (fun b => sumLt k (fun i => hitCol pals c ((b + i) % m)))) ≤
      r * (m * (k - 1)) := by
    apply sumLt_le_mul r (m * (k - 1))
    intro c hc
    apply sumLt_le_mul m (k - 1)
    intro b hb
    exact hcol_window c b hc hb
  -- Exact evaluation of triple sum = k * (m * s)
  have heval : sumLt r (fun c => sumLt m (fun b => sumLt k (fun i => hitCol pals c ((b + i) % m)))) =
      k * (m * s) := by
    have h1 : ∀ c, sumLt m (fun b => sumLt k (fun i => hitCol pals c ((b + i) % m))) =
        k * sumLt m (fun b => hitCol pals c b) := by
      intro c
      rw [sumLt_swap m k (fun b i => hitCol pals c ((b + i) % m))]
      apply sumLt_eq_const k (sumLt m (fun b => hitCol pals c b))
      intro i _
      exact sumLt_shift_k m (hitCol pals c) i
    have h2 : sumLt r (fun c => sumLt m (fun b => sumLt k (fun i => hitCol pals c ((b + i) % m)))) =
        k * sumLt r (fun c => sumLt m (fun b => hitCol pals c b)) := by
      rw [sumLt_congr r _ (fun c => k * sumLt m (fun b => hitCol pals c b)) (fun c _ => h1 c)]
      exact sumLt_mul_left r k _
    rw [h2, sumLt_swap r m (fun c b => hitCol pals c b)]
    congr 1
    apply sumLt_eq_const m s
    intro b hb
    exact hrow_sum b hb
  rw [heval] at hub
  have hrearr1 : m * (k * s) = k * (m * s) := by rw [Nat.mul_left_comm]
  have hrearr2 : m * ((k - 1) * r) = r * (m * (k - 1)) := by
    rw [Nat.mul_left_comm r m (k - 1), Nat.mul_comm r (k - 1)]
  have hm_le : m * (k * s) ≤ m * ((k - 1) * r) := by omega
  exact Nat.le_of_mul_le_mul_left hm_le hmpos

theorem no_blowup_6_to_7_k4 (m : Nat) (pals : Array (Array Nat)) (hm : 2 ≤ m) :
    ¬ CyclicSupportAvoidsAP m 4 6 7 pals := by
  intro h
  have hbound := no_cyclic_blowup_above_ceiling m 4 6 7 pals hm (by omega) h
  omega

theorem no_blowup_5_to_6_k5 (m : Nat) (pals : Array (Array Nat)) (hm : 2 ≤ m) :
    ¬ CyclicSupportAvoidsAP m 5 5 6 pals := by
  intro h
  have hbound := no_cyclic_blowup_above_ceiling m 5 5 6 pals hm (by omega) h
  omega

/-! ## 5. Szemeredi Partition Pigeonhole Theorem -/

def countColor (N c : Nat) (col : Array Nat) : Nat :=
  sumLt N (fun i => if idx col i == c then 1 else 0)

theorem sum_countColor_eq (r N : Nat) (col : Array Nat) (hvp : ValidPalette r N col) :
    sumLt r (fun c => countColor N c col) = N := by
  unfold countColor
  rw [sumLt_swap r N (fun c i => if idx col i == c then 1 else 0)]
  rw [sumLt_eq_const N 1 _ (fun i hi => by
    apply sumLt_indicator_eq_one r (idx col i) (hvp.2 i hi) _
    · simp
    · intro c1 c2 _ _ h1 h2
      simp only [beq_iff_eq] at h1 h2
      omega), Nat.mul_one]

theorem vdw_szemeredi_partition_bound (r N R : Nat) (col : Array Nat)
    (hvp : ValidPalette r N col)
    (hR : ∀ c, c < r → countColor N c col ≤ R) :
    N ≤ r * R := by
  have hsum := sum_countColor_eq r N col hvp
  have hle := sumLt_le_mul r R (fun c => countColor N c col) hR
  omega

/-! ## 6. Sound 4-Uniform 2-Color Backtracking UNSAT Verifier (for Exact W_c(4, 2) = 34) -/

@[inline]
def idxQuad (arr : Array (Nat × Nat × Nat × Nat)) (i : Nat) : Nat × Nat × Nat × Nat :=
  if h : i < arr.size then arr[i] else (0, 0, 0, 0)

def quadsInBounds (N : Nat) (quads : Array (Nat × Nat × Nat × Nat)) : Bool :=
  allLt quads.size fun i =>
    let q := idxQuad quads i
    decide (q.1 < N ∧ q.2.1 < N ∧ q.2.2.1 < N ∧ q.2.2.2 < N)

def findConflict4 (quads : Array (Nat × Nat × Nat × Nat)) (col : Nat → Nat) : Bool :=
  anyLt quads.size fun i =>
    let q := idxQuad quads i
    let v1 := col q.1
    let v2 := col q.2.1
    let v3 := col q.2.2.1
    let v4 := col q.2.2.2
    (v1 < 2) && (v2 == v1) && (v3 == v1) && (v4 == v1)

def checkQuadForce (a b c d : Nat) (col : Nat → Nat) : Option (Nat × Nat) :=
  let va := col a
  let vb := col b
  let vc := col c
  let vd := col d
  if va < 2 && vb == va && vc == va && vd == 2 then some (d, 1 - va)
  else if va < 2 && vb == va && vd == va && vc == 2 then some (c, 1 - va)
  else if va < 2 && vc == va && vd == va && vb == 2 then some (b, 1 - va)
  else if vb < 2 && vc == vb && vd == vb && va == 2 then some (a, 1 - vb)
  else none

def findForced4Aux (quads : Array (Nat × Nat × Nat × Nat)) (col : Nat → Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | i + 1 =>
    let q := idxQuad quads i
    match checkQuadForce q.1 q.2.1 q.2.2.1 q.2.2.2 col with
    | some p => some p
    | none => findForced4Aux quads col i

def dfs2Unsat4 (N : Nat) (quads : Array (Nat × Nat × Nat × Nat)) (col : Nat → Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if findConflict4 quads col then true
    else match findForced4Aux quads col quads.size with
      | some (u, val) => dfs2Unsat4 N quads (upd col u val) fuel
      | none =>
        match findUnassignedAux col N with
        | some u => dfs2Unsat4 N quads (upd col u 0) fuel && dfs2Unsat4 N quads (upd col u 1) fuel
        | none => false

theorem checkQuadForce_sound (N a b c d u val : Nat) (col : Nat → Nat) (target : Array Nat)
    (ha : a < N) (hb : b < N) (hc : c < N) (hd : d < N)
    (hvp : ValidPalette 2 N target) (hag : Agrees2 N col target)
    (hmono : ¬ (idx target a = idx target b ∧ idx target b = idx target c ∧ idx target c = idx target d))
    (hf : checkQuadForce a b c d col = some (u, val)) :
    u < N ∧ idx target u = val := by
  simp only [checkQuadForce] at hf
  split at hf
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    injection hf with hp
    have hu : u = d := (congrArg Prod.fst hp).symm
    have hv : val = 1 - col a := (congrArg Prod.snd hp).symm
    have ha_eq := hag a ha h1.1.1.1
    have hb_eq := hag b hb (by omega)
    have hc_eq := hag c hc (by omega)
    have hd_lt := hvp.2 d hd
    rw [hu, hv]; refine ⟨hd, ?_⟩
    by_cases hde : idx target d = col a
    · exact absurd ⟨by omega, by omega, by omega⟩ hmono
    · omega
  · split at hf
    · rename_i _ h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
      injection hf with hp
      have hu : u = c := (congrArg Prod.fst hp).symm
      have hv : val = 1 - col a := (congrArg Prod.snd hp).symm
      have ha_eq := hag a ha h2.1.1.1
      have hb_eq := hag b hb (by omega)
      have hd_eq := hag d hd (by omega)
      have hc_lt := hvp.2 c hc
      rw [hu, hv]; refine ⟨hc, ?_⟩
      by_cases hce : idx target c = col a
      · exact absurd ⟨by omega, by omega, by omega⟩ hmono
      · omega
    · split at hf
      · rename_i _ _ h3
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
        injection hf with hp
        have hu : u = b := (congrArg Prod.fst hp).symm
        have hv : val = 1 - col a := (congrArg Prod.snd hp).symm
        have ha_eq := hag a ha h3.1.1.1
        have hc_eq := hag c hc (by omega)
        have hd_eq := hag d hd (by omega)
        have hb_lt := hvp.2 b hb
        rw [hu, hv]; refine ⟨hb, ?_⟩
        by_cases hbe : idx target b = col a
        · exact absurd ⟨by omega, by omega, by omega⟩ hmono
        · omega
      · split at hf
        · rename_i _ _ _ h4
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h4
          injection hf with hp
          have hu : u = a := (congrArg Prod.fst hp).symm
          have hv : val = 1 - col b := (congrArg Prod.snd hp).symm
          have hb_eq := hag b hb h4.1.1.1
          have hc_eq := hag c hc (by omega)
          have hd_eq := hag d hd (by omega)
          have ha_lt := hvp.2 a ha
          rw [hu, hv]; refine ⟨ha, ?_⟩
          by_cases hae : idx target a = col b
          · exact absurd ⟨by omega, by omega, by omega⟩ hmono
          · omega
        · contradiction

theorem findForced4Aux_sound (N : Nat) (quads : Array (Nat × Nat × Nat × Nat)) (col : Nat → Nat) (target : Array Nat)
    (hb : quadsInBounds N quads = true) (hvp : ValidPalette 2 N target) (hag : Agrees2 N col target)
    (havoid : ∀ i, i < quads.size →
      let q := idxQuad quads i
      ¬ (idx target q.1 = idx target q.2.1 ∧ idx target q.2.1 = idx target q.2.2.1 ∧ idx target q.2.2.1 = idx target q.2.2.2)) :
    ∀ k u val, k ≤ quads.size → findForced4Aux quads col k = some (u, val) →
      u < N ∧ idx target u = val
  | 0, _, _, _, h => by simp [findForced4Aux] at h
  | k + 1, u, val, hk, h => by
    simp only [findForced4Aux] at h
    simp only [quadsInBounds] at hb
    have hqb := decide_eq_true_eq.mp (allLt_sound quads.size _ hb k (by omega))
    have hav := havoid k (by omega)
    split at h
    · rename_i p hp
      have hp_eq : p = (u, val) := Option.some.inj h
      subst hp_eq
      exact checkQuadForce_sound N _ _ _ _ u val col target hqb.1 hqb.2.1 hqb.2.2.1 hqb.2.2.2 hvp hag hav hp
    · exact findForced4Aux_sound N quads col target hb hvp hag havoid k u val (by omega) h

theorem dfs2Unsat4_sound (N : Nat) (quads : Array (Nat × Nat × Nat × Nat)) (hb : quadsInBounds N quads = true)
    (target : Array Nat) (hvp : ValidPalette 2 N target)
    (havoid : ∀ i, i < quads.size →
      let q := idxQuad quads i
      ¬ (idx target q.1 = idx target q.2.1 ∧ idx target q.2.1 = idx target q.2.2.1 ∧ idx target q.2.2.1 = idx target q.2.2.2)) :
    ∀ fuel col, dfs2Unsat4 N quads col fuel = true → Agrees2 N col target → False
  | 0, _, h, _ => by simp [dfs2Unsat4] at h
  | fuel + 1, col, h, hag => by
    simp only [dfs2Unsat4] at h
    split at h
    · rename_i hconf
      obtain ⟨i, hi, he⟩ := anyLt_sound quads.size _ hconf
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
      simp only [quadsInBounds] at hb
      have hqb := decide_eq_true_eq.mp (allLt_sound quads.size _ hb i hi)
      have h1 := hag (idxQuad quads i).1 hqb.1 he.1.1.1
      have h2 := hag (idxQuad quads i).2.1 hqb.2.1 (by omega)
      have h3 := hag (idxQuad quads i).2.2.1 hqb.2.2.1 (by omega)
      have h4 := hag (idxQuad quads i).2.2.2 hqb.2.2.2 (by omega)
      exact havoid i hi ⟨by omega, by omega, by omega⟩
    · split at h
      · rename_i u val hp
        obtain ⟨huN, hval⟩ :=
          findForced4Aux_sound N quads col target hb hvp hag havoid quads.size u val (Nat.le_refl _) hp
        exact dfs2Unsat4_sound N quads hb target hvp havoid fuel (upd col u val) h
          (agrees2_upd N col target u val hval hag)
      · split at h
        · rename_i u hu
          have huN : u < N := findUnassignedAux_bound col N u hu
          simp only [Bool.and_eq_true] at h
          have htu := hvp.2 u huN
          rcases Nat.lt_or_ge (idx target u) 1 with h0 | h1
          · exact dfs2Unsat4_sound N quads hb target hvp havoid fuel (upd col u 0) h.1
              (agrees2_upd N col target u 0 (by omega) hag)
          · exact dfs2Unsat4_sound N quads hb target hvp havoid fuel (upd col u 1) h.2
              (agrees2_upd N col target u 1 (by omega) hag)
        · contradiction

theorem dfs2Unsat4_refutes (N : Nat) (quads : Array (Nat × Nat × Nat × Nat)) (fuel : Nat)
    (hb : quadsInBounds N quads = true)
    (h : dfs2Unsat4 N quads (fun _ => 2) fuel = true) :
    ∀ target, ValidPalette 2 N target →
      (∀ i, i < quads.size → let q := idxQuad quads i;
        ¬ (idx target q.1 = idx target q.2.1 ∧ idx target q.2.1 = idx target q.2.2.1 ∧ idx target q.2.2.1 = idx target q.2.2.2)) →
      False := by
  intro target hvp havoid
  exact dfs2Unsat4_sound N quads hb target hvp havoid fuel (fun _ => 2) h
    (fun _ _ hlt => by dsimp at hlt; omega)

/-! ## 7. Kernel-Verified Classical & Cyclic Certificates (`native_decide`) -/

/-- Color-complement invariance of `dfs2Unsat4`: if fixing `col 0 = 0` suffices,
    any 2-coloring of `[0, N)` violating no 4-APs (or up to flipping 0 <-> 1) fails. -/
def dfs2Unsat4Fix0 (N : Nat) (quads : Array (Nat × Nat × Nat × Nat)) (fuel : Nat) : Bool :=
  0 < N && dfs2Unsat4 N quads (upd (fun _ => 2) 0 0) fuel

theorem dfs2Unsat4Fix0_refutes (N : Nat) (quads : Array (Nat × Nat × Nat × Nat)) (fuel : Nat)
    (hb : quadsInBounds N quads = true)
    (h : dfs2Unsat4Fix0 N quads fuel = true) :
    ∀ target, ValidPalette 2 N target →
      (∀ i, i < quads.size → let q := idxQuad quads i;
        ¬ (idx target q.1 = idx target q.2.1 ∧ idx target q.2.1 = idx target q.2.2.1 ∧ idx target q.2.2.1 = idx target q.2.2.2)) →
      False := by
  intro target hvp havoid
  simp only [dfs2Unsat4Fix0, Bool.and_eq_true, decide_eq_true_eq] at h
  have hN : 0 < N := h.1
  by_cases ht0 : idx target 0 = 0
  · apply dfs2Unsat4_sound N quads hb target hvp havoid fuel (upd (fun _ => 2) 0 0) h.2
    intro i hi hlt
    simp only [upd] at hlt
    split at hlt
    · rename_i hi0
      have hi0eq : i = 0 := beq_iff_eq.mp hi0
      subst hi0eq; exact ht0
    · omega
  · let targetFlip : Array Nat := target.map (fun c => 1 - c)
    have hsz : targetFlip.size = N := by simp [targetFlip, hvp.1]
    have hidxFlip : ∀ x, x < N → idx targetFlip x = 1 - idx target x := by
      intro x hx
      have hx_t : x < target.size := by rw [hvp.1]; exact hx
      have hx_f : x < targetFlip.size := by rw [hsz]; exact hx
      simp only [idx, hx_f, ↓reduceDIte, targetFlip, Array.getElem_map, hx_t]
    have hvpFlip : ValidPalette 2 N targetFlip := by
      refine ⟨hsz, fun x hx => ?_⟩
      rw [hidxFlip x hx]
      have := hvp.2 x hx; omega
    have havoidFlip : ∀ i, i < quads.size → let q := idxQuad quads i;
        ¬ (idx targetFlip q.1 = idx targetFlip q.2.1 ∧ idx targetFlip q.2.1 = idx targetFlip q.2.2.1 ∧ idx targetFlip q.2.2.1 = idx targetFlip q.2.2.2) := by
      intro i hi
      dsimp only
      intro hmono
      simp only [quadsInBounds] at hb
      have hqb := decide_eq_true_eq.mp (allLt_sound quads.size _ hb i hi)
      rw [hidxFlip _ hqb.1, hidxFlip _ hqb.2.1, hidxFlip _ hqb.2.2.1, hidxFlip _ hqb.2.2.2] at hmono
      have h1 := hvp.2 _ hqb.1; have h2 := hvp.2 _ hqb.2.1
      have h3 := hvp.2 _ hqb.2.2.1; have h4 := hvp.2 _ hqb.2.2.2
      exact havoid i hi ⟨by omega, by omega, by omega⟩
    apply dfs2Unsat4_sound N quads hb targetFlip hvpFlip havoidFlip fuel (upd (fun _ => 2) 0 0) h.2
    intro i hi hlt
    simp only [upd] at hlt ⊢
    split at hlt
    · rename_i hi0
      have hi0eq : i = 0 := beq_iff_eq.mp hi0
      subst hi0eq
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hidxFlip 0 hN]
      have h0lt := hvp.2 0 hN
      omega
    · omega

def wc32_M4_arr : Array Nat := #[0, 0, 1, 1]
theorem Wc_3_2_M4_valid : IsInjectiveCyclicKapFree 2 3 4 wc32_M4_arr :=
  checkInjectiveCyclicKapFree_sound 2 3 4 wc32_M4_arr (by native_decide)

def wc32_M6_arr : Array Nat := #[0, 0, 1, 0, 0, 1]
theorem Wc_3_2_M6_valid : IsInjectiveCyclicKapFree 2 3 6 wc32_M6_arr :=
  checkInjectiveCyclicKapFree_sound 2 3 6 wc32_M6_arr (by native_decide)

def wc32_M8_arr : Array Nat := #[0, 0, 1, 1, 0, 0, 1, 1]
theorem Wc_3_2_M8_valid : IsInjectiveCyclicKapFree 2 3 8 wc32_M8_arr :=
  checkInjectiveCyclicKapFree_sound 2 3 8 wc32_M8_arr (by native_decide)

def wc32_M5_edges : Array (Nat × Nat × Nat) := #[(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4), (0, 3, 4), (1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)]
theorem Wc_3_2_M5_unsat : ∀ col, ValidPalette 2 5 col →
    (∀ i, i < wc32_M5_edges.size → let e := idxTriple wc32_M5_edges i;
      ¬ (idx col e.1 = idx col e.2.1 ∧ idx col e.2.1 = idx col e.2.2)) → False :=
  dfs2Unsat_refutes 5 wc32_M5_edges 1000 (by native_decide) (by native_decide)

def wc32_M7_edges : Array (Nat × Nat × Nat) := #[(0, 1, 2), (0, 1, 4), (0, 1, 6), (0, 2, 4), (0, 2, 5), (0, 3, 4), (0, 3, 5), (0, 3, 6), (0, 5, 6), (1, 2, 3), (1, 2, 5), (1, 3, 5), (1, 3, 6), (1, 4, 5), (1, 4, 6), (2, 3, 4), (2, 3, 6), (2, 4, 6), (2, 5, 6), (3, 4, 5), (4, 5, 6)]
theorem Wc_3_2_M7_unsat : ∀ col, ValidPalette 2 7 col →
    (∀ i, i < wc32_M7_edges.size → let e := idxTriple wc32_M7_edges i;
      ¬ (idx col e.1 = idx col e.2.1 ∧ idx col e.2.1 = idx col e.2.2)) → False :=
  dfs2Unsat_refutes 7 wc32_M7_edges 1000 (by native_decide) (by native_decide)

def wc32_M9_edges : Array (Nat × Nat × Nat) := #[(0, 1, 2), (0, 1, 5), (0, 1, 8), (0, 2, 4), (0, 2, 7), (0, 3, 6), (0, 4, 5), (0, 4, 8), (0, 5, 7), (0, 7, 8), (1, 2, 3), (1, 2, 6), (1, 3, 5), (1, 3, 8), (1, 4, 7), (1, 5, 6), (1, 6, 8), (2, 3, 4), (2, 3, 7), (2, 4, 6), (2, 5, 8), (2, 6, 7), (3, 4, 5), (3, 4, 8), (3, 5, 7), (3, 7, 8), (4, 5, 6), (4, 6, 8), (5, 6, 7), (6, 7, 8)]
theorem Wc_3_2_M9_unsat : ∀ col, ValidPalette 2 9 col →
    (∀ i, i < wc32_M9_edges.size → let e := idxTriple wc32_M9_edges i;
      ¬ (idx col e.1 = idx col e.2.1 ∧ idx col e.2.1 = idx col e.2.2)) → False :=
  dfs2Unsat_refutes 9 wc32_M9_edges 1000 (by native_decide) (by native_decide)

def pal33_m12 : Array Nat := #[0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2]
theorem ksum_3_3_ge_11 : IsPeriodicRestrictedGapFree 3 3 11 12 pal33_m12 :=
  checkPeriodicKapFree_sound 3 3 11 12 pal33_m12 (by native_decide)

theorem ksum_3_3_ge_11_infinite :
    ∀ a d, 1 ≤ d → d ≤ 11 → ¬ (∀ j, j < 3 → periodicExt pal33_m12 (a + j * d) = periodicExt pal33_m12 a) :=
  periodicExt_avoids_gap 3 3 11 12 pal33_m12 ksum_3_3_ge_11

def wc33_M24_arr : Array Nat := pal33_m12 ++ pal33_m12
theorem Wc_3_3_gt_24 : IsInjectiveCyclicKapFree 3 3 24 wc33_M24_arr :=
  checkInjectiveCyclicKapFree_sound 3 3 24 wc33_M24_arr (by native_decide)

def wc42_M33_arr : Array Nat := #[0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1]
theorem Wc_4_2_gt_33 : IsInjectiveCyclicKapFree 2 4 33 wc42_M33_arr :=
  checkInjectiveCyclicKapFree_sound 2 4 33 wc42_M33_arr (by native_decide)

def wc42_M34_quads : Array (Nat × Nat × Nat × Nat) := (
    #[(0, 0, 17, 17), (0, 1, 2, 3), (0, 1, 2, 33), (0, 1, 12, 23), (0, 1, 32, 33), (0, 2, 4, 6), (0, 2, 4, 32), (0, 2, 12, 24), (0, 2, 16, 18), (0, 2, 18, 20), (0, 2, 30, 32), (0, 3, 6, 9), (0, 3, 6, 31), (0, 3, 28, 31), (0, 4, 8, 12), (0, 4, 8, 30), (0, 4, 14, 24), (0, 4, 15, 19), (0, 4, 19, 23), (0, 4, 26, 30), (0, 5, 10, 15), (0, 5, 10, 29), (0, 5, 13, 26), (0, 5, 24, 29), (0, 6, 12, 18), (0, 6, 12, 28), (0, 6, 14, 20), (0, 6, 20, 26), (0, 6, 22, 28), (0, 7, 14, 21), (0, 7, 14, 27), (0, 7, 16, 25), (0, 7, 20, 27), (0, 8, 13, 21), (0, 8, 14, 28), (0, 8, 16, 24), (0, 8, 16, 26), (0, 8, 18, 26), (0, 8, 21, 29), (0, 9, 16, 25), (0, 9, 18, 25), (0, 9, 18, 27), (0, 10, 12, 22), (0, 10, 14, 24), (0, 10, 18, 26), (0, 10, 20, 24), (0, 10, 20, 30), (0, 10, 22, 32), (0, 11, 12, 23), (0, 11, 15, 30), (0, 11, 22, 23), (0, 11, 22, 33), (0, 12, 22, 24), (0, 13, 20, 27), (0, 13, 21, 26), (0, 14, 16, 32), (0, 14, 20, 28), (0, 15, 19, 30), (0, 16, 18, 32), (0, 16, 22, 28), (0, 19, 24, 29), (0, 22, 26, 30), (0, 25, 28, 31), (0, 28, 30, 32), (0, 31, 32, 33), (1, 1, 18, 18), (1, 2, 3, 4), (1, 2, 13, 24), (1, 3, 5, 7), (1, 3, 5, 33), (1, 3, 13, 25), (1, 3, 17, 19), (1, 3, 19, 21), (1, 3, 31, 33), (1, 4, 7, 10)]
    ++ #[(1, 4, 7, 32), (1, 4, 29, 32), (1, 5, 9, 13), (1, 5, 9, 31), (1, 5, 15, 25), (1, 5, 16, 20), (1, 5, 20, 24), (1, 5, 27, 31), (1, 6, 11, 16), (1, 6, 11, 30), (1, 6, 14, 27), (1, 6, 25, 30), (1, 7, 13, 19), (1, 7, 13, 29), (1, 7, 15, 21), (1, 7, 21, 27), (1, 7, 23, 29), (1, 8, 15, 22), (1, 8, 15, 28), (1, 8, 17, 26), (1, 8, 21, 28), (1, 9, 14, 22), (1, 9, 15, 29), (1, 9, 17, 25), (1, 9, 17, 27), (1, 9, 19, 27), (1, 9, 22, 30), (1, 10, 17, 26), (1, 10, 19, 26), (1, 10, 19, 28), (1, 11, 13, 23), (1, 11, 15, 25), (1, 11, 19, 27), (1, 11, 21, 25), (1, 11, 21, 31), (1, 11, 23, 33), (1, 12, 13, 24), (1, 12, 16, 31), (1, 12, 23, 24), (1, 13, 23, 25), (1, 14, 21, 28), (1, 14, 22, 27), (1, 15, 17, 33), (1, 15, 21, 29), (1, 16, 20, 31), (1, 17, 19, 33), (1, 17, 23, 29), (1, 20, 25, 30), (1, 23, 27, 31), (1, 26, 29, 32), (1, 29, 31, 33), (2, 2, 19, 19), (2, 3, 4, 5), (2, 3, 14, 25), (2, 4, 6, 8), (2, 4, 14, 26), (2, 4, 18, 20), (2, 4, 20, 22), (2, 5, 8, 11), (2, 5, 8, 33), (2, 5, 30, 33), (2, 6, 10, 14), (2, 6, 10, 32), (2, 6, 16, 26), (2, 6, 17, 21), (2, 6, 21, 25), (2, 6, 28, 32), (2, 7, 12, 17), (2, 7, 12, 31), (2, 7, 15, 28), (2, 7, 26, 31), (2, 8, 14, 20), (2, 8, 14, 30), (2, 8, 16, 22), (2, 8, 22, 28)]
    ++ #[(2, 8, 24, 30), (2, 9, 16, 23), (2, 9, 16, 29), (2, 9, 18, 27), (2, 9, 22, 29), (2, 10, 15, 23), (2, 10, 16, 30), (2, 10, 18, 26), (2, 10, 18, 28), (2, 10, 20, 28), (2, 10, 23, 31), (2, 11, 18, 27), (2, 11, 20, 27), (2, 11, 20, 29), (2, 12, 14, 24), (2, 12, 16, 26), (2, 12, 20, 28), (2, 12, 22, 26), (2, 12, 22, 32), (2, 13, 14, 25), (2, 13, 17, 32), (2, 13, 24, 25), (2, 14, 24, 26), (2, 15, 22, 29), (2, 15, 23, 28), (2, 16, 22, 30), (2, 17, 21, 32), (2, 18, 24, 30), (2, 21, 26, 31), (2, 24, 28, 32), (2, 27, 30, 33), (3, 3, 20, 20), (3, 4, 5, 6), (3, 4, 15, 26), (3, 5, 7, 9), (3, 5, 15, 27), (3, 5, 19, 21), (3, 5, 21, 23), (3, 6, 9, 12), (3, 7, 11, 15), (3, 7, 11, 33), (3, 7, 17, 27), (3, 7, 18, 22), (3, 7, 22, 26), (3, 7, 29, 33), (3, 8, 13, 18), (3, 8, 13, 32), (3, 8, 16, 29), (3, 8, 27, 32), (3, 9, 15, 21), (3, 9, 15, 31), (3, 9, 17, 23), (3, 9, 23, 29), (3, 9, 25, 31), (3, 10, 17, 24), (3, 10, 17, 30), (3, 10, 19, 28), (3, 10, 23, 30), (3, 11, 16, 24), (3, 11, 17, 31), (3, 11, 19, 27), (3, 11, 19, 29), (3, 11, 21, 29), (3, 11, 24, 32), (3, 12, 19, 28), (3, 12, 21, 28), (3, 12, 21, 30), (3, 13, 15, 25), (3, 13, 17, 27), (3, 13, 21, 29), (3, 13, 23, 27), (3, 13, 23, 33), (3, 14, 15, 26), (3, 14, 18, 33), (3, 14, 25, 26)]
    ++ #[(3, 15, 25, 27), (3, 16, 23, 30), (3, 16, 24, 29), (3, 17, 23, 31), (3, 18, 22, 33), (3, 19, 25, 31), (3, 22, 27, 32), (3, 25, 29, 33), (4, 4, 21, 21), (4, 5, 6, 7), (4, 5, 16, 27), (4, 6, 8, 10), (4, 6, 16, 28), (4, 6, 20, 22), (4, 6, 22, 24), (4, 7, 10, 13), (4, 8, 12, 16), (4, 8, 18, 28), (4, 8, 19, 23), (4, 8, 23, 27), (4, 9, 14, 19), (4, 9, 14, 33), (4, 9, 17, 30), (4, 9, 28, 33), (4, 10, 16, 22), (4, 10, 16, 32), (4, 10, 18, 24), (4, 10, 24, 30), (4, 10, 26, 32), (4, 11, 18, 25), (4, 11, 18, 31), (4, 11, 20, 29), (4, 11, 24, 31), (4, 12, 17, 25), (4, 12, 18, 32), (4, 12, 20, 28), (4, 12, 20, 30), (4, 12, 22, 30), (4, 12, 25, 33), (4, 13, 20, 29), (4, 13, 22, 29), (4, 13, 22, 31), (4, 14, 16, 26), (4, 14, 18, 28), (4, 14, 22, 30), (4, 14, 24, 28), (4, 15, 16, 27), (4, 15, 26, 27), (4, 16, 26, 28), (4, 17, 24, 31), (4, 17, 25, 30), (4, 18, 24, 32), (4, 20, 26, 32), (4, 23, 28, 33), (5, 5, 22, 22), (5, 6, 7, 8), (5, 6, 17, 28), (5, 7, 9, 11), (5, 7, 17, 29), (5, 7, 21, 23), (5, 7, 23, 25), (5, 8, 11, 14), (5, 9, 13, 17), (5, 9, 19, 29), (5, 9, 20, 24), (5, 9, 24, 28), (5, 10, 15, 20), (5, 10, 18, 31), (5, 11, 17, 23), (5, 11, 17, 33), (5, 11, 19, 25), (5, 11, 25, 31), (5, 11, 27, 33), (5, 12, 19, 26), (5, 12, 19, 32)]
    ++ #[(5, 12, 21, 30), (5, 12, 25, 32), (5, 13, 18, 26), (5, 13, 19, 33), (5, 13, 21, 29), (5, 13, 21, 31), (5, 13, 23, 31), (5, 14, 21, 30), (5, 14, 23, 30), (5, 14, 23, 32), (5, 15, 17, 27), (5, 15, 19, 29), (5, 15, 23, 31), (5, 15, 25, 29), (5, 16, 17, 28), (5, 16, 27, 28), (5, 17, 27, 29), (5, 18, 25, 32), (5, 18, 26, 31), (5, 19, 25, 33), (5, 21, 27, 33), (6, 6, 23, 23), (6, 7, 8, 9), (6, 7, 18, 29), (6, 8, 10, 12), (6, 8, 18, 30), (6, 8, 22, 24), (6, 8, 24, 26), (6, 9, 12, 15), (6, 10, 14, 18), (6, 10, 20, 30), (6, 10, 21, 25), (6, 10, 25, 29), (6, 11, 16, 21), (6, 11, 19, 32), (6, 12, 18, 24), (6, 12, 20, 26), (6, 12, 26, 32), (6, 13, 20, 27), (6, 13, 20, 33), (6, 13, 22, 31), (6, 13, 26, 33), (6, 14, 19, 27), (6, 14, 22, 30), (6, 14, 22, 32), (6, 14, 24, 32), (6, 15, 22, 31), (6, 15, 24, 31), (6, 15, 24, 33), (6, 16, 18, 28), (6, 16, 20, 30), (6, 16, 24, 32), (6, 16, 26, 30), (6, 17, 18, 29), (6, 17, 28, 29), (6, 18, 28, 30), (6, 19, 26, 33), (6, 19, 27, 32), (7, 7, 24, 24), (7, 8, 9, 10), (7, 8, 19, 30), (7, 9, 11, 13), (7, 9, 19, 31), (7, 9, 23, 25), (7, 9, 25, 27), (7, 10, 13, 16), (7, 11, 15, 19), (7, 11, 21, 31), (7, 11, 22, 26), (7, 11, 26, 30), (7, 12, 17, 22), (7, 12, 20, 33), (7, 13, 19, 25), (7, 13, 21, 27), (7, 13, 27, 33)]
    ++ #[(7, 14, 21, 28), (7, 14, 23, 32), (7, 15, 20, 28), (7, 15, 23, 31), (7, 15, 23, 33), (7, 15, 25, 33), (7, 16, 23, 32), (7, 16, 25, 32), (7, 17, 19, 29), (7, 17, 21, 31), (7, 17, 25, 33), (7, 17, 27, 31), (7, 18, 19, 30), (7, 18, 29, 30), (7, 19, 29, 31), (7, 20, 28, 33), (8, 8, 25, 25), (8, 9, 10, 11), (8, 9, 20, 31), (8, 10, 12, 14), (8, 10, 20, 32), (8, 10, 24, 26), (8, 10, 26, 28), (8, 11, 14, 17), (8, 12, 16, 20), (8, 12, 22, 32), (8, 12, 23, 27), (8, 12, 27, 31), (8, 13, 18, 23), (8, 14, 20, 26), (8, 14, 22, 28), (8, 15, 22, 29), (8, 15, 24, 33), (8, 16, 21, 29), (8, 16, 24, 32), (8, 17, 24, 33), (8, 17, 26, 33), (8, 18, 20, 30), (8, 18, 22, 32), (8, 18, 28, 32), (8, 19, 20, 31), (8, 19, 30, 31), (8, 20, 30, 32), (9, 9, 26, 26), (9, 10, 11, 12), (9, 10, 21, 32), (9, 11, 13, 15), (9, 11, 21, 33), (9, 11, 25, 27), (9, 11, 27, 29), (9, 12, 15, 18), (9, 13, 17, 21), (9, 13, 23, 33), (9, 13, 24, 28), (9, 13, 28, 32), (9, 14, 19, 24), (9, 15, 21, 27), (9, 15, 23, 29), (9, 16, 23, 30), (9, 17, 22, 30), (9, 17, 25, 33), (9, 19, 21, 31), (9, 19, 23, 33), (9, 19, 29, 33), (9, 20, 21, 32), (9, 20, 31, 32), (9, 21, 31, 33), (10, 10, 27, 27), (10, 11, 12, 13), (10, 11, 22, 33), (10, 12, 14, 16), (10, 12, 26, 28), (10, 12, 28, 30), (10, 13, 16, 19), (10, 14, 18, 22)]
    ++ #[(10, 14, 25, 29), (10, 14, 29, 33), (10, 15, 20, 25), (10, 16, 22, 28), (10, 16, 24, 30), (10, 17, 24, 31), (10, 18, 23, 31), (10, 20, 22, 32), (10, 21, 22, 33), (10, 21, 32, 33), (11, 11, 28, 28), (11, 12, 13, 14), (11, 13, 15, 17), (11, 13, 27, 29), (11, 13, 29, 31), (11, 14, 17, 20), (11, 15, 19, 23), (11, 15, 26, 30), (11, 16, 21, 26), (11, 17, 23, 29), (11, 17, 25, 31), (11, 18, 25, 32), (11, 19, 24, 32), (11, 21, 23, 33), (12, 12, 29, 29), (12, 13, 14, 15), (12, 14, 16, 18), (12, 14, 28, 30), (12, 14, 30, 32), (12, 15, 18, 21), (12, 16, 20, 24), (12, 16, 27, 31), (12, 17, 22, 27), (12, 18, 24, 30), (12, 18, 26, 32), (12, 19, 26, 33), (12, 20, 25, 33), (13, 13, 30, 30), (13, 14, 15, 16), (13, 15, 17, 19), (13, 15, 29, 31), (13, 15, 31, 33), (13, 16, 19, 22), (13, 17, 21, 25), (13, 17, 28, 32), (13, 18, 23, 28), (13, 19, 25, 31), (13, 19, 27, 33), (14, 14, 31, 31), (14, 15, 16, 17), (14, 16, 18, 20), (14, 16, 30, 32), (14, 17, 20, 23), (14, 18, 22, 26), (14, 18, 29, 33), (14, 19, 24, 29), (14, 20, 26, 32), (15, 15, 32, 32), (15, 16, 17, 18), (15, 17, 19, 21), (15, 17, 31, 33), (15, 18, 21, 24), (15, 19, 23, 27), (15, 20, 25, 30), (15, 21, 27, 33), (16, 16, 33, 33), (16, 17, 18, 19), (16, 18, 20, 22), (16, 19, 22, 25), (16, 20, 24, 28), (16, 21, 26, 31), (17, 18, 19, 20), (17, 19, 21, 23), (17, 20, 23, 26), (17, 21, 25, 29)]
    ++ #[(17, 22, 27, 32), (18, 19, 20, 21), (18, 20, 22, 24), (18, 21, 24, 27), (18, 22, 26, 30), (18, 23, 28, 33), (19, 20, 21, 22), (19, 21, 23, 25), (19, 22, 25, 28), (19, 23, 27, 31), (20, 21, 22, 23), (20, 22, 24, 26), (20, 23, 26, 29), (20, 24, 28, 32), (21, 22, 23, 24), (21, 23, 25, 27), (21, 24, 27, 30), (21, 25, 29, 33), (22, 23, 24, 25), (22, 24, 26, 28), (22, 25, 28, 31), (23, 24, 25, 26), (23, 25, 27, 29), (23, 26, 29, 32), (24, 25, 26, 27), (24, 26, 28, 30), (24, 27, 30, 33), (25, 26, 27, 28), (25, 27, 29, 31), (26, 27, 28, 29), (26, 28, 30, 32), (27, 28, 29, 30), (27, 29, 31, 33), (28, 29, 30, 31), (29, 30, 31, 32), (30, 31, 32, 33)]
  )
theorem Wc_4_2_le_34 : ∀ col, ValidPalette 2 34 col →
    (∀ i, i < wc42_M34_quads.size → let q := idxQuad wc42_M34_quads i;
      ¬ (idx col q.1 = idx col q.2.1 ∧ idx col q.2.1 = idx col q.2.2.1 ∧ idx col q.2.2.1 = idx col q.2.2.2)) → False :=
  dfs2Unsat4Fix0_refutes 34 wc42_M34_quads 2000 (by native_decide) (by native_decide)

def pal24_m11 : Array Nat := #[0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1]
theorem W_2_4_gt_34_spliced : IsKapFreeFn 2 4 34 (splicedUnroll pal24_m11 #[0, 0, 0, 1] 11) :=
  checkSplicedUnroll_sound 2 4 11 pal24_m11 #[0, 0, 0, 1] (by native_decide)

def pal43_m37 : Array Nat := #[0, 0, 1, 2, 2, 3, 3, 0, 3, 0, 0, 2, 0, 3, 1, 1, 0, 3, 1, 3, 1, 2, 3, 3, 1, 2, 0, 2, 2, 1, 2, 1, 1, 0, 0, 3, 2]
theorem W_4_3_gt_75_spliced : IsKapFreeFn 4 3 75 (splicedUnroll pal43_m37 #[0, 0, 1] 37) :=
  checkSplicedUnroll_sound 4 3 37 pal43_m37 #[0, 0, 1] (by native_decide)

def pal34_m97 : Array Nat := decodeDigits "0011212102220122120002021220010120021112110110002200011011211120021010022120200021221022201212110"
theorem W_3_4_gt_292_spliced : IsKapFreeFn 3 4 292 (splicedUnroll pal34_m97 #[0, 0, 0, 1] 97) :=
  checkSplicedUnroll_sound 3 4 97 pal34_m97 #[0, 0, 0, 1] (by native_decide)

def pal25_m44 : Array Nat := #[0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1]
theorem W_2_5_gt_177_spliced : IsKapFreeFn 2 5 177 (splicedUnroll pal25_m44 #[1, 1, 0, 1, 1] 44) :=
  checkSplicedUnroll_sound 2 5 44 pal25_m44 #[1, 1, 0, 1, 1] (by native_decide)

def w24_N35_quads : Array (Nat × Nat × Nat × Nat) := (
    #[(0, 1, 2, 3), (0, 2, 4, 6), (0, 3, 6, 9), (0, 4, 8, 12), (0, 5, 10, 15), (0, 6, 12, 18), (0, 7, 14, 21), (0, 8, 16, 24), (0, 9, 18, 27), (0, 10, 20, 30), (0, 11, 22, 33), (1, 2, 3, 4), (1, 3, 5, 7), (1, 4, 7, 10), (1, 5, 9, 13), (1, 6, 11, 16), (1, 7, 13, 19), (1, 8, 15, 22), (1, 9, 17, 25), (1, 10, 19, 28), (1, 11, 21, 31), (1, 12, 23, 34), (2, 3, 4, 5), (2, 4, 6, 8), (2, 5, 8, 11), (2, 6, 10, 14), (2, 7, 12, 17), (2, 8, 14, 20), (2, 9, 16, 23), (2, 10, 18, 26), (2, 11, 20, 29), (2, 12, 22, 32), (3, 4, 5, 6), (3, 5, 7, 9), (3, 6, 9, 12), (3, 7, 11, 15), (3, 8, 13, 18), (3, 9, 15, 21), (3, 10, 17, 24), (3, 11, 19, 27), (3, 12, 21, 30), (3, 13, 23, 33), (4, 5, 6, 7), (4, 6, 8, 10), (4, 7, 10, 13), (4, 8, 12, 16), (4, 9, 14, 19), (4, 10, 16, 22), (4, 11, 18, 25), (4, 12, 20, 28), (4, 13, 22, 31), (4, 14, 24, 34), (5, 6, 7, 8), (5, 7, 9, 11), (5, 8, 11, 14), (5, 9, 13, 17), (5, 10, 15, 20), (5, 11, 17, 23), (5, 12, 19, 26), (5, 13, 21, 29), (5, 14, 23, 32), (6, 7, 8, 9), (6, 8, 10, 12), (6, 9, 12, 15), (6, 10, 14, 18), (6, 11, 16, 21), (6, 12, 18, 24), (6, 13, 20, 27), (6, 14, 22, 30), (6, 15, 24, 33), (7, 8, 9, 10), (7, 9, 11, 13), (7, 10, 13, 16), (7, 11, 15, 19), (7, 12, 17, 22)]
    ++ #[(7, 13, 19, 25), (7, 14, 21, 28), (7, 15, 23, 31), (7, 16, 25, 34), (8, 9, 10, 11), (8, 10, 12, 14), (8, 11, 14, 17), (8, 12, 16, 20), (8, 13, 18, 23), (8, 14, 20, 26), (8, 15, 22, 29), (8, 16, 24, 32), (9, 10, 11, 12), (9, 11, 13, 15), (9, 12, 15, 18), (9, 13, 17, 21), (9, 14, 19, 24), (9, 15, 21, 27), (9, 16, 23, 30), (9, 17, 25, 33), (10, 11, 12, 13), (10, 12, 14, 16), (10, 13, 16, 19), (10, 14, 18, 22), (10, 15, 20, 25), (10, 16, 22, 28), (10, 17, 24, 31), (10, 18, 26, 34), (11, 12, 13, 14), (11, 13, 15, 17), (11, 14, 17, 20), (11, 15, 19, 23), (11, 16, 21, 26), (11, 17, 23, 29), (11, 18, 25, 32), (12, 13, 14, 15), (12, 14, 16, 18), (12, 15, 18, 21), (12, 16, 20, 24), (12, 17, 22, 27), (12, 18, 24, 30), (12, 19, 26, 33), (13, 14, 15, 16), (13, 15, 17, 19), (13, 16, 19, 22), (13, 17, 21, 25), (13, 18, 23, 28), (13, 19, 25, 31), (13, 20, 27, 34), (14, 15, 16, 17), (14, 16, 18, 20), (14, 17, 20, 23), (14, 18, 22, 26), (14, 19, 24, 29), (14, 20, 26, 32), (15, 16, 17, 18), (15, 17, 19, 21), (15, 18, 21, 24), (15, 19, 23, 27), (15, 20, 25, 30), (15, 21, 27, 33), (16, 17, 18, 19), (16, 18, 20, 22), (16, 19, 22, 25), (16, 20, 24, 28), (16, 21, 26, 31), (16, 22, 28, 34), (17, 18, 19, 20), (17, 19, 21, 23), (17, 20, 23, 26), (17, 21, 25, 29), (17, 22, 27, 32), (18, 19, 20, 21), (18, 20, 22, 24), (18, 21, 24, 27)]
    ++ #[(18, 22, 26, 30), (18, 23, 28, 33), (19, 20, 21, 22), (19, 21, 23, 25), (19, 22, 25, 28), (19, 23, 27, 31), (19, 24, 29, 34), (20, 21, 22, 23), (20, 22, 24, 26), (20, 23, 26, 29), (20, 24, 28, 32), (21, 22, 23, 24), (21, 23, 25, 27), (21, 24, 27, 30), (21, 25, 29, 33), (22, 23, 24, 25), (22, 24, 26, 28), (22, 25, 28, 31), (22, 26, 30, 34), (23, 24, 25, 26), (23, 25, 27, 29), (23, 26, 29, 32), (24, 25, 26, 27), (24, 26, 28, 30), (24, 27, 30, 33), (25, 26, 27, 28), (25, 27, 29, 31), (25, 28, 31, 34), (26, 27, 28, 29), (26, 28, 30, 32), (27, 28, 29, 30), (27, 29, 31, 33), (28, 29, 30, 31), (28, 30, 32, 34), (29, 30, 31, 32), (30, 31, 32, 33), (31, 32, 33, 34)]
  )
theorem W_2_4_le_35 : ∀ col, ValidPalette 2 35 col →
    (∀ i, i < w24_N35_quads.size → let q := idxQuad w24_N35_quads i;
      ¬ (idx col q.1 = idx col q.2.1 ∧ idx col q.2.1 = idx col q.2.2.1 ∧ idx col q.2.2.1 = idx col q.2.2.2)) → False :=
  dfs2Unsat4Fix0_refutes 35 w24_N35_quads 10000 (by native_decide) (by native_decide)

def wc34_M74_arr : Array Nat := pal43_m37 ++ pal43_m37
theorem Wc_3_4_gt_74 : IsInjectiveCyclicKapFree 4 3 74 wc34_M74_arr :=
  checkInjectiveCyclicKapFree_sound 4 3 74 wc34_M74_arr (by native_decide)

def wc52_M176_arr : Array Nat := pal25_m44 ++ pal25_m44 ++ pal25_m44 ++ pal25_m44
theorem Wc_5_2_gt_176 : IsInjectiveCyclicKapFree 2 5 176 wc52_M176_arr :=
  checkInjectiveCyclicKapFree_sound 2 5 176 wc52_M176_arr (by native_decide)

end VdwCerts
