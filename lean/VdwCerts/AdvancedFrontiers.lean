/-
  VdwCerts.AdvancedFrontiers
  Cycle 5 formal Lean 4 theorems and kernel-verified certificates:
  1. Universal closed-form exact characterization of 2-color distinct Rado numbers R_2(z + kx = (k+1)y):
     - `R2_distinct_le_4k_plus_5` for ALL k >= 1 (15-point simplex lifting W(2,3)=9).
     - `rado2_odd_gt_4k_plus_4` (all odd k >= 1), `rado2_mod4_12_gt_4k_plus_4` (all k = 1,2 mod 4),
       combining into `R2_distinct_nondiv4_exact` for ALL k not divisible by 4!
     - `rado2_even_gt_4k_plus_2` (5-block [k, k, 2, k, k] coloring for ALL even k >= 2).
  2. Prime-modulus equivalence (`prime_coprime_inj_iff_strict`) and subgroup-coset inheritance
     (`coset_embedding_preserves_inj_cyclic`) for Burkert-Johnson cyclic VdW numbers W_c(k, r).
  3. Soundness checker `checkRadoTriples_sound` for verified MUS Rado UNSAT certificates.

  Zero external dependencies (pure Lean 4 stdlib), zero `sorry`, zero custom axioms.
-/

import Init.Data.Nat.Gcd
import VdwCerts.Basic
import VdwCerts.ClassicBehavior

namespace VdwCerts

/-! ## 1. Universal 2-Color Distinct Rado Number Theorems: R_2(z + k*x = (k+1)*y) -/

/-- Functional Rado avoidance on `[0, N)`: `f < 2` avoids both `(b, b+d, b+d*(k+1))`
    and `(b, b+d*k, b+d*(k+1))` for all `d > 0` with `b + d*(k+1) < N`. -/
def AvoidsRado2Fn (k N : Nat) (f : Nat → Nat) : Prop :=
  (∀ x, x < N → f x < 2) ∧
  (∀ b d, d > 0 → b + d * (k + 1) < N →
    ¬ (f b = f (b + d) ∧ f (b + d) = f (b + d * (k + 1)))) ∧
  (∀ b d, d > 0 → b + d * (k + 1) < N →
    ¬ (f b = f (b + d * k) ∧ f (b + d * k) = f (b + d * (k + 1))))

/-- Bridge from `AvoidsRado2Fn` to the raw Diophantine equation `z + k*x = (k+1)*y`
    over `[0, N)` for any distinct `x ≠ y`. -/
theorem avoidsRado2Fn_avoids_eq (k N : Nat) (f : Nat → Nat) (_hk : 1 ≤ k)
    (h : AvoidsRado2Fn k N f) :
    ∀ x y z, x < N → y < N → z < N → x ≠ y → z + k * x = (k + 1) * y →
      ¬ (f x = f y ∧ f y = f z) := by
  intro x y z hx hy hz hne heq hmono
  rcases Nat.lt_or_gt_of_ne hne with hxy | hyx
  · have hiff := (rado_homothet_iff k x y z hxy).mp heq
    let d := y - x
    have hd : d > 0 := by omega
    have hy' : y = x + d := hiff.1
    have hz' : z = x + d * (k + 1) := by
      calc z = x + (k + 1) * d := hiff.2
        _ = x + d * (k + 1) := by rw [Nat.mul_comm]
    have hbound : x + d * (k + 1) < N := by omega
    rw [hy', hz'] at hmono
    exact h.2.1 x d hd hbound hmono
  · have hiff := (rado_homothet_rev_iff k x y z hyx).mp heq
    let d := x - y
    have hd : d > 0 := by omega
    have hy' : y = z + d * k := by
      calc y = z + k * d := hiff.1
        _ = z + d * k := by rw [Nat.mul_comm]
    have hx' : x = z + d * (k + 1) := by
      calc x = z + (k + 1) * d := hiff.2
        _ = z + d * (k + 1) := by rw [Nat.mul_comm]
    have hbound : z + d * (k + 1) < N := by omega
    rw [hx', hy'] at hmono
    exact h.2.2 z d hd hbound ⟨hmono.2.symm, hmono.1.symm⟩

/-- 15-point simplex lifting `W(2, 3) = 9` into `[0, 4*k + 5)` for arbitrary `k ≥ 1`. -/
def simplex15Pts (k : Nat) : Array Nat :=
  #[0, k, k + 1, 2 * k, 2 * k + 1, 2 * k + 2, 3 * k, 3 * k + 1, 3 * k + 2, 3 * k + 3,
    4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3, 4 * k + 4]

def simplex15Edges : Array (Nat × Nat × Nat) :=
  #[(0, 1, 2), (1, 3, 4), (2, 4, 5), (3, 6, 7), (5, 8, 9),
    (6, 10, 11), (7, 11, 12), (8, 12, 13), (9, 13, 14),
    (0, 3, 5), (1, 6, 8), (2, 7, 9), (3, 10, 12), (4, 11, 13), (5, 12, 14),
    (0, 6, 9), (1, 10, 13), (2, 11, 14), (0, 10, 14)]

/-- 2-color constraint-propagation backtracking refutation fixing vertex `0` to color `0`
    (valid for every complement-invariant 2-color hypergraph). -/
def dfs2UnsatFix0 (N : Nat) (edges : Array (Nat × Nat × Nat)) (fuel : Nat) : Bool :=
  0 < N && dfs2Unsat N edges (upd (fun _ => 2) 0 0) fuel

theorem dfs2UnsatFix0_refutes (N : Nat) (edges : Array (Nat × Nat × Nat)) (fuel : Nat)
    (hb : edgesInBounds N edges = true)
    (h : dfs2UnsatFix0 N edges fuel = true) :
    ∀ target, ValidPalette 2 N target →
      (∀ i, i < edges.size → let e := idxTriple edges i;
        ¬ (idx target e.1 = idx target e.2.1 ∧ idx target e.2.1 = idx target e.2.2)) →
      False := by
  intro target hvp havoid
  simp only [dfs2UnsatFix0, Bool.and_eq_true, decide_eq_true_eq] at h
  have hN : 0 < N := h.1
  by_cases ht0 : idx target 0 = 0
  · apply dfs2Unsat_sound N edges hb target hvp havoid fuel (upd (fun _ => 2) 0 0) h.2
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
    have havoidFlip : ∀ i, i < edges.size → let e := idxTriple edges i;
        ¬ (idx targetFlip e.1 = idx targetFlip e.2.1 ∧ idx targetFlip e.2.1 = idx targetFlip e.2.2) := by
      intro i hi
      dsimp only
      intro hmono
      simp only [edgesInBounds] at hb
      have heb := decide_eq_true_eq.mp (allLt_sound edges.size _ hb i hi)
      rw [hidxFlip _ heb.1, hidxFlip _ heb.2.1, hidxFlip _ heb.2.2] at hmono
      have h1 := hvp.2 _ heb.1; have h2 := hvp.2 _ heb.2.1; have h3 := hvp.2 _ heb.2.2
      exact havoid i hi ⟨by omega, by omega⟩
    apply dfs2Unsat_sound N edges hb targetFlip hvpFlip havoidFlip fuel (upd (fun _ => 2) 0 0) h.2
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

/-- Universal Upper Bound Theorem: for ALL `k ≥ 1`, every 2-coloring of `[0, 4*k + 5)`
    contains a monochromatic distinct solution to `z + k*x = (k+1)*y` (`R_2 ≤ 4k + 5`). -/
theorem R2_distinct_le_4k_plus_5 (k : Nat) (hk : 1 ≤ k) (f : Nat → Nat)
    (hf : AvoidsRado2Fn k (4 * k + 5) f) : False := by
  let sub : Array Nat := (simplex15Pts k).map f
  have hsub_sz : sub.size = 15 := by simp [sub, simplex15Pts]
  have hpt_lt : ∀ i, i < 15 → idx (simplex15Pts k) i < 4 * k + 5 := by
    intro i hi
    rcases (by omega :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [idx, simplex15Pts] <;> omega
  have hidx_sub : ∀ i, i < 15 → idx sub i = f (idx (simplex15Pts k) i) := by
    intro i hi
    have hi_sub : i < sub.size := by omega
    have hi_pt : i < (simplex15Pts k).size := by simp [simplex15Pts]; omega
    simp only [idx, hi_sub, hi_pt, ↓reduceDIte, sub, Array.getElem_map]
  have hvp : ValidPalette 2 15 sub := by
    refine ⟨hsub_sz, fun i hi => ?_⟩
    rw [hidx_sub i hi]
    exact hf.1 _ (hpt_lt i hi)
  have hcheck_edge : ∀ p1 p2 p3 b d,
      p1 < 15 → p2 < 15 → p3 < 15 → d > 0 →
      idx (simplex15Pts k) p1 = b →
      idx (simplex15Pts k) p2 = b + d * k →
      idx (simplex15Pts k) p3 = b + d * (k + 1) →
      ¬ (idx sub p1 = idx sub p2 ∧ idx sub p2 = idx sub p3) := by
    intro p1 p2 p3 b d hp1 hp2 hp3 hd h1 h2 h3 hmono
    rw [hidx_sub p1 hp1, hidx_sub p2 hp2, hidx_sub p3 hp3, h1, h2, h3] at hmono
    have hbound : b + d * (k + 1) < 4 * k + 5 := by
      have hp3_lt := hpt_lt p3 hp3
      omega
    exact hf.2.2 b d hd hbound hmono
  have havoid : ∀ i, i < simplex15Edges.size →
      let e := idxTriple simplex15Edges i
      ¬ (idx sub e.1 = idx sub e.2.1 ∧ idx sub e.2.1 = idx sub e.2.2) := by
    intro i hi
    have hi19 : i < 19 := by simpa [simplex15Edges] using hi
    rcases (by omega :
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
      i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcheck_edge 0 1 2 0 1 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts])
    · exact hcheck_edge 1 3 4 k 1 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 2 4 5 (k + 1) 1 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 3 6 7 (2 * k) 1 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 5 8 9 (2 * k + 2) 1 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 6 10 11 (3 * k) 1 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 7 11 12 (3 * k + 1) 1 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 8 12 13 (3 * k + 2) 1 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 9 13 14 (3 * k + 3) 1 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 0 3 5 0 2 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 1 6 8 k 2 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 2 7 9 (k + 1) 2 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 3 10 12 (2 * k) 2 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 4 11 13 (2 * k + 1) 2 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 5 12 14 (2 * k + 2) 2 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 0 6 9 0 3 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 1 10 13 k 3 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 2 11 14 (k + 1) 3 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
    · exact hcheck_edge 0 10 14 0 4 (by omega) (by omega) (by omega) (by omega)
        (by simp [idx, simplex15Pts]) (by simp [idx, simplex15Pts]; try omega) (by simp [idx, simplex15Pts]; try omega)
  exact dfs2UnsatFix0_refutes 15 simplex15Edges 105 (by decide) (by decide) sub hvp havoid

/-- Helper: `b + d * (k + 1) < 4 * k + 4` forces `d = 1`, `2`, or `3` (for `k ≥ 1`). -/
private theorem d_lt_4_of_bound (k b d : Nat) (_hk : 1 ≤ k) (hd : d > 0)
    (hbound : b + d * (k + 1) < 4 * k + 4) : d = 1 ∨ d = 2 ∨ d = 3 := by
  have hd_lt4 : d < 4 := by
    by_cases h4 : 4 ≤ d
    · have hmul : 4 * (k + 1) ≤ d * (k + 1) := Nat.mul_le_mul_right (k + 1) h4
      omega
    · omega
  omega

/-- Universal Lower Bound for ALL odd `k` (`k % 2 = 1`): `R_2(z + kx = (k+1)y) ≥ 4k + 5`. -/
def rado2OddFn (k x : Nat) : Nat :=
  if x < 2 * k + 2 then x % 2 else 1 - x % 2

theorem rado2_odd_gt_4k_plus_4 (k : Nat) (hodd : k % 2 = 1) :
    AvoidsRado2Fn k (4 * k + 4) (rado2OddFn k) := by
  have hk : 1 ≤ k := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    dsimp only [rado2OddFn]
    split <;> omega
  · intro b d hd hbound hmono
    rcases d_lt_4_of_bound k b d hk hd hbound with rfl | rfl | rfl
    · simp only [rado2OddFn] at hmono
      split at hmono <;> split at hmono <;> split at hmono <;> omega
    · simp only [rado2OddFn] at hmono
      split at hmono <;> split at hmono <;> split at hmono <;> omega
    · simp only [rado2OddFn] at hmono
      split at hmono <;> split at hmono <;> split at hmono <;> omega
  · intro b d hd hbound hmono
    rcases d_lt_4_of_bound k b d hk hd hbound with rfl | rfl | rfl
    · simp only [rado2OddFn] at hmono
      split at hmono <;> split at hmono <;> split at hmono <;> omega
    · simp only [rado2OddFn] at hmono
      split at hmono <;> split at hmono <;> split at hmono <;> omega
    · simp only [rado2OddFn] at hmono
      split at hmono <;> split at hmono <;> split at hmono <;> omega

/-- Universal Lower Bound for ALL `k ≡ 1` or `2 (mod 4)`: `R_2(z + kx = (k+1)y) ≥ 4k + 5`. -/
def rado2Mod4Fn (x : Nat) : Nat :=
  if x % 4 == 0 || x % 4 == 3 then 1 else 0

universe u

private theorem ite_true_eq {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split; rfl; contradiction

private theorem ite_false_eq {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by split; contradiction; rfl

private theorem mod4_triple_absurd (x0 x1 x2 : Nat)
    (h1 : rado2Mod4Fn x0 = rado2Mod4Fn x1) (h2 : rado2Mod4Fn x1 = rado2Mod4Fn x2) :
    ((x0 % 4 = 0 ∨ x0 % 4 = 3) ∧ (x1 % 4 = 0 ∨ x1 % 4 = 3) ∧ (x2 % 4 = 0 ∨ x2 % 4 = 3)) ∨
    (¬ (x0 % 4 = 0 ∨ x0 % 4 = 3) ∧ ¬ (x1 % 4 = 0 ∨ x1 % 4 = 3) ∧ ¬ (x2 % 4 = 0 ∨ x2 % 4 = 3)) := by
  dsimp only [rado2Mod4Fn] at h1 h2
  have hb : ∀ x, (x % 4 == 0 || x % 4 == 3) = true ↔ (x % 4 = 0 ∨ x % 4 = 3) := fun x => by
    simp only [Bool.or_eq_true, beq_iff_eq]
  by_cases c0 : (x0 % 4 = 0 ∨ x0 % 4 = 3) <;>
    by_cases c1 : (x1 % 4 = 0 ∨ x1 % 4 = 3) <;>
    by_cases c2 : (x2 % 4 = 0 ∨ x2 % 4 = 3) <;>
    (try (rw [ite_true_eq ((hb x0).mpr c0)] at h1)) <;>
    (try (rw [ite_false_eq (fun h => c0 ((hb x0).mp h))] at h1)) <;>
    (try (rw [ite_true_eq ((hb x1).mpr c1)] at h1 h2)) <;>
    (try (rw [ite_false_eq (fun h => c1 ((hb x1).mp h))] at h1 h2)) <;>
    (try (rw [ite_true_eq ((hb x2).mpr c2)] at h2)) <;>
    (try (rw [ite_false_eq (fun h => c2 ((hb x2).mp h))] at h2)) <;>
    first | exact Or.inl ⟨c0, c1, c2⟩ | exact Or.inr ⟨c0, c1, c2⟩ | omega

theorem rado2_mod4_12_gt_4k_plus_4 (k : Nat) (hmod : k % 4 = 1 ∨ k % 4 = 2) :
    AvoidsRado2Fn k (4 * k + 4) rado2Mod4Fn := by
  have hk : 1 ≤ k := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    dsimp only [rado2Mod4Fn]
    split <;> omega
  · intro b d hd hbound ⟨h1, h2⟩
    have hm := mod4_triple_absurd b (b + d) (b + d * (k + 1)) h1 h2
    rcases d_lt_4_of_bound k b d hk hd hbound with rfl | rfl | rfl <;>
      rcases hm with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> omega
  · intro b d hd hbound ⟨h1, h2⟩
    have hm := mod4_triple_absurd b (b + d * k) (b + d * (k + 1)) h1 h2
    rcases d_lt_4_of_bound k b d hk hd hbound with rfl | rfl | rfl <;>
      rcases hm with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> omega

/-- Exact Universal Rado Theorem for EVERY `k ≥ 1` with `k % 4 ≠ 0`:
    `[0, 4*k + 4)` admits an explicit 2-coloring while `[0, 4*k + 5)` admits none. -/
theorem R2_distinct_nondiv4_exact (k : Nat) (hk : 1 ≤ k) (hndiv : k % 4 ≠ 0) :
    (∃ f, AvoidsRado2Fn k (4 * k + 4) f) ∧ (∀ g, AvoidsRado2Fn k (4 * k + 5) g → False) := by
  refine ⟨?_, fun g hg => R2_distinct_le_4k_plus_5 k hk g hg⟩
  have hcases : k % 2 = 1 ∨ k % 4 = 2 := by omega
  rcases hcases with hodd | hm2
  · exact ⟨rado2OddFn k, rado2_odd_gt_4k_plus_4 k hodd⟩
  · exact ⟨rado2Mod4Fn, rado2_mod4_12_gt_4k_plus_4 k (Or.inr hm2)⟩

/-- Universal 5-Block `[k, k, 2, k, k]` Coloring on `[0, 4*k + 2)` for ALL even `k ≥ 2`. -/
def rado2EvenFn (k x : Nat) : Nat :=
  if x < k then 1 - x % 2
  else if x < 2 * k then (x - k) % 2
  else if x < 2 * k + 2 then 1 - (x - 2 * k) % 2
  else if x < 3 * k + 2 then (x - (2 * k + 2)) % 2
  else 1 - (x - (3 * k + 2)) % 2

private def blkBitEven (k x : Nat) : Nat :=
  if (k ≤ x && x < 2 * k) || (2 * k + 2 ≤ x && x < 3 * k + 2) then 0 else 1

private theorem rado2EvenFn_eq (k x : Nat) (heven : k % 2 = 0) :
    rado2EvenFn k x = (x + blkBitEven k x) % 2 := by
  dsimp only [rado2EvenFn, blkBitEven]
  have hiff : ((k ≤ x && x < 2 * k) || (2 * k + 2 ≤ x && x < 3 * k + 2)) = true ↔
      ((k ≤ x ∧ x < 2 * k) ∨ (2 * k + 2 ≤ x ∧ x < 3 * k + 2)) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h1 : x < k
  · have hf : ¬ ((k ≤ x ∧ x < 2 * k) ∨ (2 * k + 2 ≤ x ∧ x < 3 * k + 2)) := by omega
    rw [ite_true_eq h1, ite_false_eq (fun h => hf (hiff.mp h))]; omega
  · by_cases h2 : x < 2 * k
    · have ht : (k ≤ x ∧ x < 2 * k) ∨ (2 * k + 2 ≤ x ∧ x < 3 * k + 2) := Or.inl ⟨by omega, h2⟩
      rw [ite_false_eq h1, ite_true_eq h2, ite_true_eq (hiff.mpr ht)]; omega
    · by_cases h3 : x < 2 * k + 2
      · have hf : ¬ ((k ≤ x ∧ x < 2 * k) ∨ (2 * k + 2 ≤ x ∧ x < 3 * k + 2)) := by omega
        rw [ite_false_eq h1, ite_false_eq h2, ite_true_eq h3, ite_false_eq (fun h => hf (hiff.mp h))]; omega
      · by_cases h4 : x < 3 * k + 2
        · have ht : (k ≤ x ∧ x < 2 * k) ∨ (2 * k + 2 ≤ x ∧ x < 3 * k + 2) := Or.inr ⟨by omega, h4⟩
          rw [ite_false_eq h1, ite_false_eq h2, ite_false_eq h3, ite_true_eq h4, ite_true_eq (hiff.mpr ht)]; omega
        · have hf : ¬ ((k ≤ x ∧ x < 2 * k) ∨ (2 * k + 2 ≤ x ∧ x < 3 * k + 2)) := by omega
          rw [ite_false_eq h1, ite_false_eq h2, ite_false_eq h3, ite_false_eq h4, ite_false_eq (fun h => hf (hiff.mp h))]; omega

private theorem blkBit_even_triple (k x0 x1 x2 : Nat) (heven : k % 2 = 0)
    (h1 : rado2EvenFn k x0 = rado2EvenFn k x1)
    (h2 : rado2EvenFn k x1 = rado2EvenFn k x2) :
    let M := fun x => (k ≤ x ∧ x < 2 * k) ∨ (2 * k + 2 ≤ x ∧ x < 3 * k + 2)
    (x0 % 2 = x1 % 2 → x1 % 2 = x2 % 2 → (M x0 ∧ M x1 ∧ M x2) ∨ (¬ M x0 ∧ ¬ M x1 ∧ ¬ M x2)) ∧
    (x0 % 2 ≠ x1 % 2 → x1 % 2 = x2 % 2 → (M x0 ∧ ¬ M x1 ∧ ¬ M x2) ∨ (¬ M x0 ∧ M x1 ∧ M x2)) ∧
    (x0 % 2 = x1 % 2 → x1 % 2 ≠ x2 % 2 → (M x0 ∧ M x1 ∧ ¬ M x2) ∨ (¬ M x0 ∧ ¬ M x1 ∧ M x2)) := by
  rw [rado2EvenFn_eq k x0 heven] at h1
  rw [rado2EvenFn_eq k x1 heven] at h1 h2
  rw [rado2EvenFn_eq k x2 heven] at h2
  dsimp only [blkBitEven] at h1 h2
  have hb : ∀ x, ((k ≤ x && x < 2 * k) || (2 * k + 2 ≤ x && x < 3 * k + 2)) = true ↔
      ((k ≤ x ∧ x < 2 * k) ∨ (2 * k + 2 ≤ x ∧ x < 3 * k + 2)) := fun x => by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases c0 : ((k ≤ x0 ∧ x0 < 2 * k) ∨ (2 * k + 2 ≤ x0 ∧ x0 < 3 * k + 2)) <;>
    by_cases c1 : ((k ≤ x1 ∧ x1 < 2 * k) ∨ (2 * k + 2 ≤ x1 ∧ x1 < 3 * k + 2)) <;>
    by_cases c2 : ((k ≤ x2 ∧ x2 < 2 * k) ∨ (2 * k + 2 ≤ x2 ∧ x2 < 3 * k + 2)) <;>
    (try (rw [ite_true_eq ((hb x0).mpr c0)] at h1)) <;>
    (try (rw [ite_false_eq (fun h => c0 ((hb x0).mp h))] at h1)) <;>
    (try (rw [ite_true_eq ((hb x1).mpr c1)] at h1 h2)) <;>
    (try (rw [ite_false_eq (fun h => c1 ((hb x1).mp h))] at h1 h2)) <;>
    (try (rw [ite_true_eq ((hb x2).mpr c2)] at h2)) <;>
    (try (rw [ite_false_eq (fun h => c2 ((hb x2).mp h))] at h2)) <;>
    refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
    first | exact Or.inl ⟨c0, c1, c2⟩ | exact Or.inr ⟨c0, c1, c2⟩ | omega

theorem rado2_even_gt_4k_plus_2 (k : Nat) (hk : 2 ≤ k) (heven : k % 2 = 0) :
    AvoidsRado2Fn k (4 * k + 2) (rado2EvenFn k) := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    rw [rado2EvenFn_eq k x heven]
    exact Nat.mod_lt _ (by omega)
  · intro b d hd hbound ⟨h1, h2⟩
    have ht := blkBit_even_triple k b (b + d) (b + d * (k + 1)) heven h1 h2
    rcases d_lt_4_of_bound k b d hk1 hd (by omega) with rfl | rfl | rfl
    · rcases ht.2.1 (by omega) (by omega) with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ <;> omega
    · rcases ht.1 (by omega) (by omega) with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ <;> omega
    · rcases ht.2.1 (by omega) (by omega) with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ <;> omega
  · intro b d hd hbound ⟨h1, h2⟩
    have ht := blkBit_even_triple k b (b + d * k) (b + d * (k + 1)) heven h1 h2
    rcases d_lt_4_of_bound k b d hk1 hd (by omega) with rfl | rfl | rfl
    · rcases ht.2.2 (by omega) (by omega) with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ <;> omega
    · rcases ht.1 (by omega) (by omega) with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ <;> omega
    · rcases ht.2.2 (by omega) (by omega) with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ <;> omega

/-! ## 2. Verified Rado MUS Triple-Checker for Kernel Refutations (`4*k + 3`) -/

def checkRadoTriples (k N : Nat) (edges : Array (Nat × Nat × Nat)) : Bool :=
  edgesInBounds N edges &&
    allLt edges.size fun i =>
      let e := idxTriple edges i
      let a := e.1
      let b := e.2.1
      let c := e.2.2
      (a < b) && (b < c) && (a + k * c == (k + 1) * b || c + k * a == (k + 1) * b)

theorem checkRadoTriples_sound (k N : Nat) (edges : Array (Nat × Nat × Nat)) (f : Nat → Nat)
    (hk : 1 ≤ k) (hc : checkRadoTriples k N edges = true) (hf : AvoidsRado2Fn k N f) :
    ∀ i, i < edges.size → let e := idxTriple edges i; ¬ (f e.1 = f e.2.1 ∧ f e.2.1 = f e.2.2) := by
  simp only [checkRadoTriples, Bool.and_eq_true] at hc
  intro i hi
  dsimp only
  intro hmono
  have hb := decide_eq_true_eq.mp (allLt_sound edges.size _ hc.1 i hi)
  have he := allLt_sound edges.size _ hc.2 i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at he
  let e := idxTriple edges i
  have haN : e.1 < N := hb.1
  have hbN : e.2.1 < N := hb.2.1
  have hcN : e.2.2 < N := hb.2.2
  have hab : e.1 < e.2.1 := he.1.1
  have hbc : e.2.1 < e.2.2 := he.1.2
  rcases he.2 with heq1 | heq2
  · exact avoidsRado2Fn_avoids_eq k N f hk hf e.2.2 e.2.1 e.1 hcN hbN haN (by omega) heq1 ⟨hmono.2.symm, hmono.1.symm⟩
  · exact avoidsRado2Fn_avoids_eq k N f hk hf e.1 e.2.1 e.2.2 haN hbN hcN (by omega) heq2 hmono

/-! ## 3. Prime-Modulus Equivalence & Subgroup-Coset Inheritance for Cyclic W_c(k, r) -/

def IsPrimeNat (p : Nat) : Bool :=
  (2 ≤ p) && allLt p fun d => (d < 2) || (p % d != 0)

theorem isPrimeNat_dvd_eq (p g : Nat) (hp : IsPrimeNat p = true) (hg_dvd : g ∣ p) :
    g = 1 ∨ g = p := by
  simp only [IsPrimeNat, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hp2 : 2 ≤ p := hp.1
  have hg_pos : 0 < g := by
    by_cases hgz : g = 0
    · subst hgz
      rcases hg_dvd with ⟨q, hq⟩
      omega
    · omega
  have hg_le : g ≤ p := Nat.le_of_dvd (by omega) hg_dvd
  rcases Nat.lt_or_eq_of_le hg_le with hg_lt | rfl
  · by_cases hg1 : g = 1
    · exact Or.inl hg1
    · exfalso
      have h1 := allLt_sound p _ hp.2 g hg_lt
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h1
      have hmod : p % g = 0 := Nat.mod_eq_zero_of_dvd hg_dvd
      rcases h1 with hlt2 | hmod_ne
      · omega
      · exact hmod_ne hmod
  · exact Or.inr rfl

/-- Prime-Modulus Cyclic Equivalence:
    If `p` is prime and `k ≤ p`, every injective cyclic `k`-AP-free `r`-coloring of `Z_p`
    is automatically *strict* cyclic `k`-AP-free (`AvoidsPeriodicGap p k (p - 1)`),
    and hence unrolls linearly via `strict_cyclic_unroll_linear` to length `(k - 1) * p`. -/
theorem prime_coprime_inj_iff_strict (r k p : Nat) (col : Array Nat)
    (_hk : 2 ≤ k) (hkp : k ≤ p) (hp : IsPrimeNat p = true)
    (hinj : IsInjectiveCyclicKapFree r k p col) :
    IsPeriodicRestrictedGapFree r k (p - 1) p col := by
  simp only [IsPrimeNat, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hp2 : 2 ≤ p := hp.1
  have hp_prim : IsPrimeNat p = true := by
    simp only [IsPrimeNat, Bool.and_eq_true, decide_eq_true_eq]
    exact hp
  refine ⟨by omega, hinj.1, ?_⟩
  intro b d hb hd1 hd_le
  apply hinj.2 b d hb hd1 (by omega)
  intro i j hij hj_lt hmod_eq
  let x := j - i
  have hx1 : 1 ≤ x := by omega
  have hxp : x < p := by omega
  have hd_lt : d < p := by omega
  have hdvd : p ∣ x * d := by
    let s1 := b + i * d
    let s2 := b + j * d
    have hs_eq : s2 = s1 + x * d := by
      calc b + j * d = b + (i + x) * d := by rw [Nat.add_sub_cancel' (by omega)]
        _ = b + (i * d + x * d) := by rw [Nat.add_mul]
        _ = (b + i * d) + x * d := by omega
    have hdiv1 := Nat.div_add_mod s1 p
    have hdiv2 := Nat.div_add_mod s2 p
    have hmod_12 : s1 % p = s2 % p := hmod_eq
    have hq_le : s1 / p ≤ s2 / p := by
      have : s1 ≤ s2 := by omega
      exact Nat.div_le_div_right this
    refine ⟨s2 / p - s1 / p, ?_⟩
    have hmul_sub : p * (s2 / p - s1 / p) = p * (s2 / p) - p * (s1 / p) := Nat.mul_sub_left_distrib p _ _
    omega
  have hgcd_dvd_p : p.gcd x ∣ p := Nat.gcd_dvd_left p x
  have hgcd_dvd_x : p.gcd x ∣ x := Nat.gcd_dvd_right p x
  have hgcd_pos : 0 < p.gcd x := Nat.gcd_pos_of_pos_left x (by omega)
  have hgcd_le_x : p.gcd x ≤ x := Nat.le_of_dvd hx1 hgcd_dvd_x
  have hgcd_eq1 : p.gcd x = 1 := by
    rcases isPrimeNat_dvd_eq p (p.gcd x) hp_prim hgcd_dvd_p with heq1 | heqp
    · exact heq1
    · omega
  have hcop : Nat.Coprime p x := hgcd_eq1
  have hpd : p ∣ d := hcop.dvd_of_dvd_mul_left hdvd
  have hp_le_d : p ≤ d := Nat.le_of_dvd hd1 hpd
  omega

/-- Subgroup-Coset Inheritance:
    If `col` avoids all injective cyclic `k`-APs on `Z_{a * b}`, then for every coset offset `r0 < a`,
    the affine coset `j ↦ col[r0 + a * j]` avoids all injective cyclic `k`-APs on `Z_b`. -/
theorem coset_embedding_preserves_inj_cyclic (r k a b r0 : Nat) (col slice : Array Nat)
    (ha : 0 < a) (hb : 0 < b) (hr0 : r0 < a)
    (hinj : IsInjectiveCyclicKapFree r k (a * b) col)
    (hslice_sz : slice.size = b)
    (hslice_val : ∀ j, j < b → idx slice j = idx col (r0 + a * j)) :
    IsInjectiveCyclicKapFree r k b slice := by
  have hab_pos : 0 < a * b := Nat.mul_pos ha hb
  have hcoset_bound : ∀ u, u < b → r0 + a * u < a * b := by
    intro u hu
    have ha1 : a * u + a ≤ a * b := by
      have : u + 1 ≤ b := hu
      calc a * u + a = a * (u + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ a * b := Nat.mul_le_mul_left a hu
    omega
  have hmod_coset : ∀ x y j, (r0 + a * x + j * (a * y)) % (a * b) = r0 + a * ((x + j * y) % b) := by
    intro x y j
    let s := x + j * y
    have hdiv : s = b * (s / b) + s % b := (Nat.div_add_mod s b).symm
    have hs_lt : s % b < b := Nat.mod_lt s hb
    have hrem_lt : r0 + a * (s % b) < a * b := hcoset_bound (s % b) hs_lt
    have heq : r0 + a * x + j * (a * y) = (a * b) * (s / b) + (r0 + a * (s % b)) := by
      have has : a * s = a * (b * (s / b) + s % b) := by rw [← hdiv]
      have harith : r0 + a * x + j * (a * y) = r0 + a * (x + j * y) := by
        rw [Nat.mul_add, Nat.mul_left_comm j a y]
        omega
      calc r0 + a * x + j * (a * y)
          = r0 + a * s := harith
        _ = r0 + a * (b * (s / b) + s % b) := by rw [← has]
        _ = (a * b) * (s / b) + (r0 + a * (s % b)) := by
          rw [Nat.mul_add, Nat.mul_assoc]
          omega
    rw [heq]
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hrem_lt
  refine ⟨⟨hslice_sz, fun j hj => ?_⟩, ?_⟩
  · rw [hslice_val j hj]
    exact hinj.1.2 (r0 + a * j) (hcoset_bound j hj)
  · intro x y hx hy1 hyb hdist hmono
    let B := r0 + a * x
    let D := a * y
    have hB : B < a * b := hcoset_bound x hx
    have hD1 : 1 ≤ D := Nat.mul_pos ha hy1
    have hD_lt : D < a * b := by
      have : y ≤ b - 1 := by omega
      have hmul : a * y ≤ a * (b - 1) := Nat.mul_le_mul_left a this
      have hab_sub : a * b = a * (b - 1) + a := by
        calc a * b = a * ((b - 1) + 1) := by congr 1; omega
          _ = a * (b - 1) + a := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have hB_base : (r0 + a * x + 0 * (a * y)) % (a * b) = r0 + a * x := by
      rw [hmod_coset x y 0, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hx]
    apply hinj.2 B D hB hD1 hD_lt
    · intro i j hij hj_lt hcol_eq
      dsimp only [B, D] at hcol_eq
      rw [hmod_coset x y i, hmod_coset x y j] at hcol_eq
      have hmod_eq : (x + i * y) % b = (x + j * y) % b := by
        have hm := (Nat.add_left_cancel hcol_eq)
        exact Nat.eq_of_mul_eq_mul_left ha hm
      exact hdist i j hij hj_lt hmod_eq
    · intro j hj
      dsimp only [B, D]
      rw [hmod_coset x y j]
      have hj_rem : (x + j * y) % b < b := Nat.mod_lt _ hb
      have hmj := hmono j hj
      rw [hslice_val _ hj_rem, hslice_val x hx] at hmj
      have hB_mod : B % (a * b) = B := Nat.mod_eq_of_lt hB
      simpa [B, hB_mod] using hmj

/-! ## 4. Fast `dfs2UnsatFix0` & Array Functional Bridge Helpers -/

def mkFnArray (f : Nat → Nat) : Nat → Array Nat
  | 0 => #[]
  | n + 1 => (mkFnArray f n).push (f n)

theorem mkFnArray_size (f : Nat → Nat) : ∀ n, (mkFnArray f n).size = n
  | 0 => rfl
  | n + 1 => by simp [mkFnArray, mkFnArray_size f n]

theorem idx_mkFnArray (f : Nat → Nat) : ∀ n i, i < n → idx (mkFnArray f n) i = f i
  | 0, _, hi => by omega
  | n + 1, i, hi => by
    have hsz : (mkFnArray f (n + 1)).size = n + 1 := mkFnArray_size f (n + 1)
    have hi_sz : i < (mkFnArray f (n + 1)).size := by rw [hsz]; exact hi
    have hi_push : i < ((mkFnArray f n).push (f n)).size := by
      have := mkFnArray_size f n
      simp [this, hi]
    simp only [idx, hi_sz, ↓reduceDIte]
    have hn_sz : (mkFnArray f n).size = n := mkFnArray_size f n
    by_cases hlt : i < n
    · have hlt_sz : i < (mkFnArray f n).size := by rw [hn_sz]; exact hlt
      have hget : (mkFnArray f (n + 1))[i]'hi_sz = (mkFnArray f n)[i]'hlt_sz := by
        simpa [mkFnArray] using Array.getElem_push_lt (xs := mkFnArray f n) (x := f n) (i := i) hlt_sz
      rw [hget]
      have ih := idx_mkFnArray f n i hlt
      simpa [idx, hlt_sz] using ih
    · have hieq : i = n := by omega
      subst hieq
      have hget : (mkFnArray f (i + 1))[i]'hi_sz = f i := by
        have hlen : (mkFnArray f i).size = i := mkFnArray_size f i
        simpa [mkFnArray, hlen] using Array.getElem_push_eq (xs := mkFnArray f i) (x := f i)
      exact hget

theorem refute_avoidsRado2_of_dfs (k N fuel : Nat) (edges : Array (Nat × Nat × Nat))
    (hk : 1 ≤ k)
    (hc : checkRadoTriples k N edges = true)
    (hb : edgesInBounds N edges = true)
    (hunsat : dfs2UnsatFix0 N edges fuel = true) :
    ∀ f, AvoidsRado2Fn k N f → False := by
  intro f hf
  let target : Array Nat := mkFnArray f N
  have hvp : ValidPalette 2 N target := by
    refine ⟨mkFnArray_size f N, fun x hx => ?_⟩
    rw [idx_mkFnArray f N x hx]
    exact hf.1 x hx
  have hav : ∀ i, i < edges.size → let e := idxTriple edges i;
      ¬ (idx target e.1 = idx target e.2.1 ∧ idx target e.2.1 = idx target e.2.2) := by
    intro i hi
    dsimp only
    intro hmono
    simp only [edgesInBounds] at hb
    have heb := decide_eq_true_eq.mp (allLt_sound edges.size _ hb i hi)
    rw [idx_mkFnArray f N _ heb.1, idx_mkFnArray f N _ heb.2.1, idx_mkFnArray f N _ heb.2.2] at hmono
    exact checkRadoTriples_sound k N edges f hk hc hf i hi hmono
  exact dfs2UnsatFix0_refutes N edges fuel hb hunsat target hvp hav

/-! ## 5. Cycle 5 Kernel-Verified Certificates & UNSAT Refutations -/

def col_w28_63 : Array Nat := #[
  0, 2, 0, 0, 1, 0, 1, 3, 4, 1, 1, 0, 0, 5, 6, 0, 0, 1, 1, 7, 1, 1, 8, 0, 9, 10, 11, 12, 13, 1, 14, 15,
  16, 0, 17, 1, 18, 0, 19, 0, 0, 20, 0, 1, 1, 21, 1, 1, 0, 0, 22, 23, 0, 0, 24, 1, 1, 25, 1, 26, 0, 27, 1
]
theorem w28_2x26_3_3_gt_63 : IsOffDiagColoring 2 26 3 63 col_w28_63 := by
  exact checkOffDiagColoring_sound 2 26 3 63 col_w28_63 (by omega) (by native_decide)

def col_w29_64 : Array Nat := #[
  0, 1, 0, 1, 1, 0, 0, 2, 1, 0, 1, 3, 4, 5, 1, 0, 6, 7, 8, 0, 0, 9, 0, 10, 11, 12, 1, 0, 1, 1, 13, 14,
  15, 16, 17, 18, 1, 0, 19, 1, 1, 20, 21, 0, 22, 1, 0, 1, 23, 24, 0, 0, 25, 0, 26, 27, 1, 28, 0, 1, 1, 0, 0, 1
]
theorem w29_2x27_3_3_gt_64 : IsOffDiagColoring 2 27 3 64 col_w29_64 := by
  exact checkOffDiagColoring_sound 2 27 3 64 col_w29_64 (by omega) (by native_decide)

def col_w30_67 : Array Nat := #[
  1, 0, 2, 0, 1, 3, 1, 4, 0, 0, 1, 0, 5, 6, 7, 1, 0, 1, 1, 8, 0, 9, 0, 1, 10, 1, 0, 0, 11, 12, 13, 14,
  15, 16, 17, 18, 19, 20, 1, 1, 0, 21, 0, 1, 22, 1, 23, 0, 0, 1, 0, 24, 25, 26, 1, 0, 1, 1, 27, 0, 28, 0, 1, 29,
  1, 0, 0
]
theorem w30_2x28_3_3_gt_67 : IsOffDiagColoring 2 28 3 67 col_w30_67 := by
  exact checkOffDiagColoring_sound 2 28 3 67 col_w30_67 (by omega) (by native_decide)

def s20_67_masks : Array Nat := #[
  5823306463153914963, 7282514798752335237, 11646612926307829926, 14565029597504670474, 18676526748326789841, 20068937278636169601, 23293225852615659852, 29130059195009340948,
  37353053496653579682, 40137874557272339202, 46586450055709657251, 46586451705231319704, 56137468448659826739, 56800175305465038213, 58260118390018681896, 58824364667517281091,
  74706106993307159364, 80275749114544678404, 93172900111419314502, 93172903410462639408, 95742446690781004883, 112274936897319653478, 113600350610930076426, 116520236780037363792,
  116520254371376425061, 116520254371913281563, 117648729335034562182, 124542966445254280275
]
theorem S20_67_valid_family : checkMasksFamily 67 3 20 s20_67_masks = true := by native_decide
theorem S20_67_no_disjoint_pair : ∀ i j, i < 28 → j < 28 → Nat.land (idx s20_67_masks i) (idx s20_67_masks j) ≠ 0 :=
  checkNoDisjointPairN_sound 28 s20_67_masks (by native_decide)

def shapes_R2_k4 : Array (Array Nat) := #[#[0, 1, 5], #[0, 4, 5]]
def col_R2_k4_18 : Array Nat := #[1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0]
theorem R2_k4_gt_18 : IsHomothetFree 2 18 shapes_R2_k4 col_R2_k4_18 := by
  exact checkHomothetFree_sound 2 18 shapes_R2_k4 col_R2_k4_18 (by native_decide)

def shapes_R2_k9 : Array (Array Nat) := #[#[0, 1, 10], #[0, 9, 10]]
def col_R2_k9_40 : Array Nat := #[
  0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0,
  1, 0, 1, 0, 1, 0, 1, 0
]
theorem R2_k9_gt_40 : IsHomothetFree 2 40 shapes_R2_k9 col_R2_k9_40 := by
  exact checkHomothetFree_sound 2 40 shapes_R2_k9 col_R2_k9_40 (by native_decide)

def shapes_R2_k10 : Array (Array Nat) := #[#[0, 1, 11], #[0, 10, 11]]
def col_R2_k10_44 : Array Nat := #[
  1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1,
  1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1
]
theorem R2_k10_gt_44 : IsHomothetFree 2 44 shapes_R2_k10 col_R2_k10_44 := by
  exact checkHomothetFree_sound 2 44 shapes_R2_k10 col_R2_k10_44 (by native_decide)

def shapes_R2_k11 : Array (Array Nat) := #[#[0, 1, 12], #[0, 11, 12]]
def col_R2_k11_48 : Array Nat := #[
  0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0,
  1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0
]
theorem R2_k11_gt_48 : IsHomothetFree 2 48 shapes_R2_k11 col_R2_k11_48 := by
  exact checkHomothetFree_sound 2 48 shapes_R2_k11 col_R2_k11_48 (by native_decide)

def shapes_R2_k12 : Array (Array Nat) := #[#[0, 1, 13], #[0, 12, 13]]
def col_R2_k12_50 : Array Nat := #[
  1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1,
  0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0
]
theorem R2_k12_gt_50 : IsHomothetFree 2 50 shapes_R2_k12 col_R2_k12_50 := by
  exact checkHomothetFree_sound 2 50 shapes_R2_k12 col_R2_k12_50 (by native_decide)

def shapes_R3_k8 : Array (Array Nat) := #[#[0, 1, 9], #[0, 8, 9]]
def col_R3_k8_89 : Array Nat := (
#[
  2, 2, 2, 1, 1, 0, 1, 0, 0, 1, 0, 2, 2, 0, 2, 1, 2, 0, 1, 0, 0, 1, 0, 2, 1, 0, 2, 1, 2, 0, 0, 2,
  1, 0, 2, 1, 0, 2, 1, 2, 0, 1, 2, 0, 1, 0, 2, 1, 0, 2, 1, 2, 0, 1, 2, 0, 1, 2, 0, 0, 2, 1, 2, 0,
  1, 2, 0, 1, 0, 0, 1, 0, 2, 1, 2, 0, 2, 2, 0, 1
]
++
#[0, 0, 1, 0, 1, 1, 2, 2, 2]
)
theorem R3_k8_gt_89 : IsHomothetFree 3 89 shapes_R3_k8 col_R3_k8_89 := by
  exact checkHomothetFree_sound 3 89 shapes_R3_k8 col_R3_k8_89 (by native_decide)

def rado_mus_k4_N19 : Array (Nat × Nat × Nat) := #[
  (0, 2, 10), (0, 12, 15), (1, 3, 11), (1, 9, 11), (1, 13, 16), (2, 3, 7), (2, 6, 7), (2, 10, 12),
  (2, 14, 17), (3, 6, 18), (3, 7, 8), (3, 11, 13), (6, 8, 16), (6, 10, 11), (7, 8, 12), (7, 9, 17),
  (8, 9, 13), (8, 10, 18), (9, 10, 14), (10, 14, 15), (11, 12, 16), (11, 15, 16), (12, 13, 17), (13, 14, 18),
  (13, 17, 18)
]
theorem R2_k4_le_19 : ∀ f, AvoidsRado2Fn 4 19 f → False :=
  refute_avoidsRado2_of_dfs 4 19 500 rado_mus_k4_N19 (by omega) (by native_decide) (by native_decide) (by native_decide)

def w24_sparse_quads : Array (Nat × Nat × Nat × Nat) := (
#[
  (0, 1, 2, 3), (1, 2, 3, 4), (2, 3, 4, 5), (3, 4, 5, 6), (4, 5, 6, 7), (5, 6, 7, 8),
  (6, 7, 8, 9), (7, 8, 9, 10), (8, 9, 10, 11), (9, 10, 11, 12), (10, 11, 12, 13), (11, 12, 13, 14),
  (12, 13, 14, 15), (13, 14, 15, 16), (14, 15, 16, 17), (15, 16, 17, 18), (16, 17, 18, 19), (17, 18, 19, 20),
  (18, 19, 20, 21), (19, 20, 21, 22), (20, 21, 22, 23), (21, 22, 23, 24), (22, 23, 24, 25), (23, 24, 25, 26),
  (24, 25, 26, 27), (25, 26, 27, 28), (26, 27, 28, 29), (27, 28, 29, 30), (28, 29, 30, 31), (29, 30, 31, 32),
  (30, 31, 32, 33), (31, 32, 33, 34), (0, 2, 4, 6), (1, 3, 5, 7), (2, 4, 6, 8), (3, 5, 7, 9),
  (4, 6, 8, 10), (5, 7, 9, 11), (6, 8, 10, 12), (7, 9, 11, 13), (8, 10, 12, 14), (9, 11, 13, 15),
  (10, 12, 14, 16), (11, 13, 15, 17), (12, 14, 16, 18), (13, 15, 17, 19), (14, 16, 18, 20), (15, 17, 19, 21),
  (16, 18, 20, 22), (17, 19, 21, 23), (18, 20, 22, 24), (19, 21, 23, 25), (20, 22, 24, 26), (21, 23, 25, 27),
  (22, 24, 26, 28), (23, 25, 27, 29), (24, 26, 28, 30), (25, 27, 29, 31), (26, 28, 30, 32), (27, 29, 31, 33),
  (28, 30, 32, 34), (0, 3, 6, 9), (1, 4, 7, 10), (2, 5, 8, 11), (3, 6, 9, 12), (4, 7, 10, 13),
  (5, 8, 11, 14), (6, 9, 12, 15), (7, 10, 13, 16), (8, 11, 14, 17), (9, 12, 15, 18), (10, 13, 16, 19),
  (11, 14, 17, 20), (12, 15, 18, 21), (13, 16, 19, 22)
]
++
#[
  (14, 17, 20, 23), (15, 18, 21, 24), (16, 19, 22, 25), (17, 20, 23, 26), (18, 21, 24, 27), (19, 22, 25, 28),
  (20, 23, 26, 29), (21, 24, 27, 30), (22, 25, 28, 31), (23, 26, 29, 32), (24, 27, 30, 33), (25, 28, 31, 34),
  (0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15), (4, 8, 12, 16), (5, 9, 13, 17),
  (6, 10, 14, 18), (7, 11, 15, 19), (8, 12, 16, 20), (9, 13, 17, 21), (10, 14, 18, 22), (11, 15, 19, 23),
  (12, 16, 20, 24), (13, 17, 21, 25), (14, 18, 22, 26), (15, 19, 23, 27), (16, 20, 24, 28), (17, 21, 25, 29),
  (18, 22, 26, 30), (19, 23, 27, 31), (20, 24, 28, 32), (21, 25, 29, 33), (22, 26, 30, 34), (0, 5, 10, 15),
  (1, 6, 11, 16), (2, 7, 12, 17), (3, 8, 13, 18), (4, 9, 14, 19), (5, 10, 15, 20), (6, 11, 16, 21),
  (7, 12, 17, 22), (8, 13, 18, 23), (9, 14, 19, 24), (10, 15, 20, 25), (11, 16, 21, 26), (12, 17, 22, 27),
  (13, 18, 23, 28), (14, 19, 24, 29), (15, 20, 25, 30), (16, 21, 26, 31), (17, 22, 27, 32), (18, 23, 28, 33),
  (19, 24, 29, 34), (0, 6, 12, 18), (1, 7, 13, 19), (2, 8, 14, 20), (3, 9, 15, 21), (4, 10, 16, 22),
  (5, 11, 17, 23), (6, 12, 18, 24), (7, 13, 19, 25), (8, 14, 20, 26), (9, 15, 21, 27), (10, 16, 22, 28),
  (11, 17, 23, 29), (12, 18, 24, 30), (13, 19, 25, 31), (14, 20, 26, 32), (15, 21, 27, 33), (16, 22, 28, 34),
  (0, 7, 14, 21), (1, 8, 15, 22), (2, 9, 16, 23)
]
++
#[
  (3, 10, 17, 24), (4, 11, 18, 25), (5, 12, 19, 26), (6, 13, 20, 27), (7, 14, 21, 28), (8, 15, 22, 29),
  (9, 16, 23, 30), (10, 17, 24, 31), (11, 18, 25, 32), (12, 19, 26, 33), (13, 20, 27, 34), (0, 8, 16, 24),
  (1, 9, 17, 25), (2, 10, 18, 26), (3, 11, 19, 27), (4, 12, 20, 28), (5, 13, 21, 29), (6, 14, 22, 30),
  (7, 15, 23, 31), (8, 16, 24, 32), (9, 17, 25, 33), (10, 18, 26, 34), (0, 11, 22, 33), (1, 12, 23, 34)
]
)
theorem W_2_4_sparse_diff_le_35 : ∀ col, ValidPalette 2 35 col →
    (∀ i, i < w24_sparse_quads.size → let q := idxQuad w24_sparse_quads i;
      ¬ (idx col q.1 = idx col q.2.1 ∧ idx col q.2.1 = idx col q.2.2.1 ∧ idx col q.2.2.1 = idx col q.2.2.2)) → False :=
  dfs2Unsat4Fix0_refutes 35 w24_sparse_quads 6456 (by native_decide) (by native_decide)

def wc52_cert_arr : Array Nat := (
#[
  0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0,
  1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0,
  0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1
]
++
#[
  0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0,
  1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0,
  1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1
]
++
#[1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1]
)
theorem Wc_5_2_gt_176_cert : IsInjectiveCyclicKapFree 2 5 176 wc52_cert_arr :=
  checkInjectiveCyclicKapFree_sound 2 5 176 wc52_cert_arr (by native_decide)

end VdwCerts
