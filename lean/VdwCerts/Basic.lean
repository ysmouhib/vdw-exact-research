/-
  VdwCerts.Basic
  Formal Lean 4 definitions, algebraic reduction theorems, and verified boolean-to-Prop
  soundness checkers for van der Waerden, restricted-gap (kappa_sum), off-diagonal
  set-packing, Gallai homothet, Rado, and fractional hypergraph blow-up certificates.

  Zero external dependencies (pure Lean 4 stdlib), zero `sorry`, zero custom axioms.
-/

namespace VdwCerts

/-! ## Core Tail-Recursive Loop Combinators & Array Helpers -/

@[inline]
def idx (arr : Array Nat) (i : Nat) : Nat :=
  if h : i < arr.size then arr[i] else 0

@[inline]
def idxArr (arr : Array (Array Nat)) (i : Nat) : Array Nat :=
  if h : i < arr.size then arr[i] else #[]

@[inline]
def allFromAux (p : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, i => if p i then allFromAux p fuel (i + 1) else false

@[inline]
def allLt (n : Nat) (p : Nat → Bool) : Bool :=
  allFromAux p n 0

@[inline]
def anyFromAux (p : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i => if p i then true else anyFromAux p fuel (i + 1)

@[inline]
def anyLt (n : Nat) (p : Nat → Bool) : Bool :=
  anyFromAux p n 0

theorem allFromAux_sound (p : Nat → Bool) :
    ∀ (fuel i : Nat), allFromAux p fuel i = true → ∀ k, i ≤ k → k < i + fuel → p k = true
  | 0, _, _, _, _, hk => by omega
  | fuel + 1, i, h, k, hik, hki => by
    simp only [allFromAux] at h
    split at h
    · rename_i hpi
      by_cases heq : k = i
      · subst heq; exact hpi
      · exact allFromAux_sound p fuel (i + 1) h k (by omega) (by omega)
    · contradiction

theorem allLt_sound (n : Nat) (p : Nat → Bool) (h : allLt n p = true) :
    ∀ k, k < n → p k = true := by
  intro k hk
  exact allFromAux_sound p n 0 h k (Nat.zero_le k) (by omega)

theorem anyFromAux_sound (p : Nat → Bool) :
    ∀ (fuel i : Nat), anyFromAux p fuel i = true → ∃ k, i ≤ k ∧ k < i + fuel ∧ p k = true
  | 0, _, h => by simp [anyFromAux] at h
  | fuel + 1, i, h => by
    simp only [anyFromAux] at h
    split at h
    · rename_i hpi
      exact ⟨i, Nat.le_refl i, by omega, hpi⟩
    · obtain ⟨k, hk1, hk2, hpk⟩ := anyFromAux_sound p fuel (i + 1) h
      exact ⟨k, by omega, by omega, hpk⟩

theorem anyLt_sound (n : Nat) (p : Nat → Bool) (h : anyLt n p = true) :
    ∃ k, k < n ∧ p k = true := by
  obtain ⟨k, _, hk2, hpk⟩ := anyFromAux_sound p n 0 h
  exact ⟨k, by omega, hpk⟩

/-! ## Euclidean Division & Modular Arithmetic Helpers -/

theorem div_lt_of_lt_mul_left {x m L : Nat} (_hm : 0 < m) (hx : x < m * L) : x / m < L := by
  rcases Nat.lt_or_ge (x / m) L with hlt | hle
  · exact hlt
  · have hmul : m * L ≤ m * (x / m) := Nat.mul_le_mul_left m hle
    have hdm : m * (x / m) + x % m = x := Nat.div_add_mod x m
    omega

theorem div_mod_unique {y m B R : Nat} (hR : R < m) (hy : y = m * B + R) :
    y / m = B ∧ y % m = R := by
  have hm : 0 < m := by omega
  have hmod_lt : y % m < m := Nat.mod_lt y hm
  have hdm : m * (y / m) + y % m = y := Nat.div_add_mod y m
  have hdiv : y / m = B := by
    rcases Nat.lt_trichotomy (y / m) B with hlt | heq | hgt
    · have hle : y / m + 1 ≤ B := hlt
      have hmul : m * (y / m + 1) ≤ m * B := Nat.mul_le_mul_left m hle
      have hmul2 : m * (y / m + 1) = m * (y / m) + m := by rw [Nat.mul_add, Nat.mul_one]
      omega
    · exact heq
    · have hle : B + 1 ≤ y / m := hgt
      have hmul : m * (B + 1) ≤ m * (y / m) := Nat.mul_le_mul_left m hle
      have hmul2 : m * (B + 1) = m * B + m := by rw [Nat.mul_add, Nat.mul_one]
      omega
  have hmod : y % m = R := by
    rw [hdiv] at hdm
    omega
  exact ⟨hdiv, hmod⟩

/-! ## Diagonal van der Waerden Definitions & Verifier -/

def ValidPalette (r N : Nat) (col : Array Nat) : Prop :=
  col.size = N ∧ ∀ i, i < N → idx col i < r

def AvoidsAP (N k : Nat) (col : Array Nat) : Prop :=
  ∀ a d, d > 0 → a + (k - 1) * d < N →
    ¬ (∀ j, j < k → idx col (a + j * d) = idx col a)

def IsKapFreeColoring (r k N : Nat) (col : Array Nat) : Prop :=
  ValidPalette r N col ∧ AvoidsAP N k col

def IsKapFreeFn (r k N : Nat) (f : Nat → Nat) : Prop :=
  (∀ i, i < N → f i < r) ∧
    ∀ a d, d > 0 → a + (k - 1) * d < N →
      ¬ (∀ j, j < k → f (a + j * d) = f a)

theorem array_to_fn_kapfree (r k N : Nat) (col : Array Nat)
    (h : IsKapFreeColoring r k N col) : IsKapFreeFn r k N (idx col) :=
  ⟨h.1.2, h.2⟩

def checkValidPalette (r N : Nat) (col : Array Nat) : Bool :=
  col.size == N && allLt N (fun i => decide (idx col i < r))

def checkAvoidsAP (N k : Nat) (col : Array Nat) : Bool :=
  let maxD := if k ≤ 1 then 0 else N / (k - 1) + 1
  allLt maxD fun d =>
    if d == 0 then true
    else
      allLt N fun a =>
        if a + (k - 1) * d < N then
          let c0 := idx col a
          anyLt k fun j => decide (idx col (a + j * d) ≠ c0)
        else true

def checkKapFreeColoring (r k N : Nat) (col : Array Nat) : Bool :=
  checkValidPalette r N col && checkAvoidsAP N k col

theorem checkValidPalette_sound (r N : Nat) (col : Array Nat)
    (h : checkValidPalette r N col = true) : ValidPalette r N col := by
  simp only [checkValidPalette, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun i hi => ?_⟩
  exact decide_eq_true_eq.mp (allLt_sound N _ h.2 i hi)

theorem mul_div_bound (k N a d : Nat) (hk : 2 ≤ k) (had : a + (k - 1) * d < N) :
    d < N / (k - 1) + 1 := by
  have hk1 : 0 < k - 1 := by omega
  have hdiv : d ≤ (k - 1) * d / (k - 1) := by
    rw [Nat.mul_comm (k - 1) d, Nat.mul_div_cancel d hk1]
    exact Nat.le_refl d
  have hle : (k - 1) * d / (k - 1) ≤ N / (k - 1) := Nat.div_le_div_right (by omega)
  omega

theorem checkAvoidsAP_sound (N k : Nat) (col : Array Nat) (hk : 2 ≤ k)
    (h : checkAvoidsAP N k col = true) : AvoidsAP N k col := by
  intro a d hd had hmono
  have hknot : ¬ (k ≤ 1) := by omega
  simp only [checkAvoidsAP, hknot, ↓reduceIte] at h
  have hdlt : d < N / (k - 1) + 1 := mul_div_bound k N a d hk had
  have h1 := allLt_sound (N / (k - 1) + 1) _ h d hdlt
  have hd0 : (d == 0) = false := by
    cases d with
    | zero => omega
    | succ _ => rfl
  simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h1
  have halt : a < N := by
    have : 1 ≤ (k - 1) * d := Nat.mul_pos (by omega) hd
    omega
  have h2 := allLt_sound N _ h1 a halt
  simp only [had, ↓reduceIte] at h2
  obtain ⟨j, hj, hneq⟩ := anyLt_sound k _ h2
  exact (decide_eq_true_eq.mp hneq) (hmono j hj)

theorem checkKapFreeColoring_sound (r k N : Nat) (col : Array Nat) (hk : 2 ≤ k)
    (h : checkKapFreeColoring r k N col = true) : IsKapFreeColoring r k N col := by
  simp only [checkKapFreeColoring, Bool.and_eq_true] at h
  exact ⟨checkValidPalette_sound r N col h.1, checkAvoidsAP_sound N k col hk h.2⟩

/-! ## Restricted-Gap van der Waerden Numbers (kappa_sum) -/

def AvoidsPeriodicGap (m t K : Nat) (pal : Array Nat) : Prop :=
  ∀ b d, b < m → 1 ≤ d → d ≤ K →
    ¬ (∀ j, j < t → idx pal ((b + j * d) % m) = idx pal b)

def IsPeriodicRestrictedGapFree (r t K m : Nat) (pal : Array Nat) : Prop :=
  0 < m ∧ ValidPalette r m pal ∧ AvoidsPeriodicGap m t K pal

def periodicExt (pal : Array Nat) (x : Nat) : Nat :=
  idx pal (x % pal.size)

def checkPeriodicKapFree (r t K m : Nat) (pal : Array Nat) : Bool :=
  (0 < m) && checkValidPalette r m pal &&
    allLt (K + 1) fun d =>
      if d == 0 then true
      else
        allLt m fun b =>
          let c0 := idx pal b
          anyLt t fun j => decide (idx pal ((b + j * d) % m) ≠ c0)

theorem checkPeriodicKapFree_sound (r t K m : Nat) (pal : Array Nat)
    (h : checkPeriodicKapFree r t K m pal = true) : IsPeriodicRestrictedGapFree r t K m pal := by
  simp only [checkPeriodicKapFree, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1, checkValidPalette_sound r m pal h.1.2, ?_⟩
  intro b d hb hd1 hdK hmono
  have h1 := allLt_sound (K + 1) _ h.2 d (by omega)
  have hd0 : (d == 0) = false := by
    cases d with
    | zero => omega
    | succ _ => rfl
  simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h1
  have h2 := allLt_sound m _ h1 b hb
  obtain ⟨j, hj, hneq⟩ := anyLt_sound t _ h2
  exact (decide_eq_true_eq.mp hneq) (hmono j hj)

/-- Infinite periodic unrolling avoids every monochromatic t-AP with gap 1 ≤ d ≤ K. -/
theorem periodicExt_avoids_gap (r t K m : Nat) (pal : Array Nat)
    (hper : IsPeriodicRestrictedGapFree r t K m pal) :
    ∀ a d, 1 ≤ d → d ≤ K →
      ¬ (∀ j, j < t → periodicExt pal (a + j * d) = periodicExt pal a) := by
  intro a d hd1 hdK hmono
  rcases hper with ⟨hmpos, ⟨hsize, _⟩, havoid⟩
  have hbm : a % m < m := Nat.mod_lt a hmpos
  apply havoid (a % m) d hbm hd1 hdK
  intro j hj
  have hmod : (a % m + j * d) % m = (a + j * d) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hmem := hmono j hj
  simp only [periodicExt, hsize] at hmem
  rw [← hmod] at hmem
  exact hmem

/-- Restricted-gap upper-bound theorem:
    If N ≤ (t - 1) * (K + 1), any t-AP inside [0, N) has gap 1 ≤ d ≤ K.
    Applying this at N = W(r, t) with K = (N - 1) / (t - 1) shows gap ≤ K is forced,
    whence kappa_sum(t, r) ≤ K - 1 = floor((W(r, t) - 1) / (t - 1)) - 1. -/
theorem ksum_upper_bound_from_vdw (t K N : Nat) (_ht : 2 ≤ t)
    (hbound : N ≤ (t - 1) * (K + 1)) :
    ∀ a d, d > 0 → a + (t - 1) * d < N → 1 ≤ d ∧ d ≤ K := by
  intro a d hd had
  refine ⟨hd, ?_⟩
  rcases Nat.lt_or_ge K d with hdgt | hle
  · have hge : K + 1 ≤ d := hdgt
    have hmul : (t - 1) * (K + 1) ≤ (t - 1) * d := Nat.mul_le_mul_left (t - 1) hge
    omega
  · exact hle

/-! ## Off-Diagonal Set-Packing & Avoidance Verifiers -/

def Avoids2APAtColor (N c : Nat) (col : Array Nat) : Prop :=
  ∀ a b, a < b → b < N → ¬ (idx col a = c ∧ idx col b = c)

def AvoidsKAPAtColor (N k c : Nat) (col : Array Nat) : Prop :=
  ∀ a d, d > 0 → a + (k - 1) * d < N → ¬ (∀ j, j < k → idx col (a + j * d) = c)

def IsOffDiagColoring (s t k N : Nat) (col : Array Nat) : Prop :=
  ValidPalette (s + t) N col ∧
    (∀ c, c < s → AvoidsKAPAtColor N k c col) ∧
    (∀ c, s ≤ c → c < s + t → Avoids2APAtColor N c col)

def checkOffDiagColoring (s t k N : Nat) (col : Array Nat) : Bool :=
  let r := s + t
  checkValidPalette r N col &&
    (allLt s fun c =>
      let maxD := if k ≤ 1 then 0 else N / (k - 1) + 1
      allLt maxD fun d =>
        if d == 0 then true
        else
          allLt N fun a =>
            if a + (k - 1) * d < N then
              anyLt k fun j => decide (idx col (a + j * d) ≠ c)
            else true) &&
    allLt N fun b =>
      let cb := idx col b
      if s ≤ cb then
        allLt b fun a => decide (idx col a ≠ cb)
      else true

theorem checkOffDiagColoring_sound (s t k N : Nat) (col : Array Nat) (hk : 2 ≤ k)
    (h : checkOffDiagColoring s t k N col = true) : IsOffDiagColoring s t k N col := by
  simp only [checkOffDiagColoring, Bool.and_eq_true] at h
  have hval := checkValidPalette_sound (s + t) N col h.1.1
  refine ⟨hval, ?_, ?_⟩
  · intro c hc a d hd had hmono
    have hknot : ¬ (k ≤ 1) := by omega
    have h1 := allLt_sound s _ h.1.2 c hc
    simp only [hknot, ↓reduceIte] at h1
    have hdlt := mul_div_bound k N a d hk had
    have h2 := allLt_sound (N / (k - 1) + 1) _ h1 d hdlt
    have hd0 : (d == 0) = false := by
      cases d with
      | zero => omega
      | succ _ => rfl
    simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h2
    have ha : a < N := by
      have : 1 ≤ (k - 1) * d := Nat.mul_pos (by omega) hd
      omega
    have h3 := allLt_sound N _ h2 a ha
    simp only [had, ↓reduceIte] at h3
    obtain ⟨j, hj, hneq⟩ := anyLt_sound k _ h3
    exact (decide_eq_true_eq.mp hneq) (hmono j hj)
  · intro c hsc hcr a b hab hb ⟨hca, hcb⟩
    have h1 := allLt_sound N _ h.2 b hb
    have hsc' : s ≤ idx col b := by omega
    simp only [hsc', ↓reduceIte] at h1
    have h2 := allLt_sound b _ h1 a hab
    have hneq : idx col a ≠ idx col b := decide_eq_true_eq.mp h2
    omega

/-- Off-diagonal set-packing pigeonhole bound:
    If s colors avoid k-APs (each size ≤ r_k(N)) and ≤ t singletons remain, then N ≤ s * r_k(N) + t. -/
theorem offdiag_pigeonhole_bound (N t rk s sum_sc : Nat)
    (hpart : N ≤ sum_sc + t) (hmax : sum_sc ≤ s * rk) :
    N ≤ s * rk + t := by omega

def popcountBelow (N m : Nat) : Nat :=
  (List.range N).foldl (fun acc i => if m.testBit i then acc + 1 else acc) 0

def checkMaskKapFree (N k size m : Nat) : Bool :=
  popcountBelow N m == size &&
    let maxD := if k ≤ 1 then 0 else N / (k - 1) + 1
    allLt maxD fun d =>
      if d == 0 then true
      else
        allLt N fun a =>
          if a + (k - 1) * d < N then
            anyLt k fun j => !(m.testBit (a + j * d))
          else true

def checkMasksFamily (N k size : Nat) (masks : Array Nat) : Bool :=
  allLt masks.size fun i => checkMaskKapFree N k size (idx masks i)

def checkNoDisjointPair (masks : Array Nat) : Bool :=
  allLt masks.size fun i =>
    allLt masks.size fun j =>
      decide (Nat.land (idx masks i) (idx masks j) ≠ 0)

theorem checkNoDisjointPair_sound (masks : Array Nat) (h : checkNoDisjointPair masks = true) :
    ∀ i j, i < masks.size → j < masks.size → Nat.land (idx masks i) (idx masks j) ≠ 0 := by
  intro i j hi hj
  have h1 := allLt_sound masks.size _ h i hi
  have h2 := allLt_sound masks.size _ h1 j hj
  exact decide_eq_true_eq.mp h2

def checkNoDisjointPairN (n : Nat) (masks : Array Nat) : Bool :=
  (masks.size == n) && checkNoDisjointPair masks

theorem checkNoDisjointPairN_sound (n : Nat) (masks : Array Nat) (h : checkNoDisjointPairN n masks = true) :
    ∀ i j, i < n → j < n → Nat.land (idx masks i) (idx masks j) ≠ 0 := by
  simp only [checkNoDisjointPairN, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1]
  exact checkNoDisjointPair_sound masks h.2

def decodeDigitsAux (bs : ByteArray) (i : Nat) (acc : Array Nat) : Array Nat :=
  if h : i < bs.size then
    decodeDigitsAux bs (i + 1) (acc.push ((bs[i]).toNat - 48))
  else acc
termination_by bs.size - i

def decodeDigits (s : String) : Array Nat :=
  decodeDigitsAux s.toUTF8 0 #[]

/-! ## Gallai Homothet & Rado Colorings -/

def AvoidsShape (N : Nat) (shape : Array Nat) (col : Array Nat) : Prop :=
  0 < shape.size →
    ∀ b d, d > 0 → (∀ p, p < shape.size → b + d * idx shape p < N) →
      ¬ (∀ p, p < shape.size → idx col (b + d * idx shape p) = idx col (b + d * idx shape 0))

def IsHomothetFree (r N : Nat) (shapes : Array (Array Nat)) (col : Array Nat) : Prop :=
  ValidPalette r N col ∧ ∀ si, si < shapes.size → AvoidsShape N (idxArr shapes si) col

def arrayMax (arr : Array Nat) : Nat :=
  arr.foldl Nat.max 0

theorem foldl_max_ge_init : ∀ (xs : List Nat) (a : Nat), a ≤ xs.foldl Nat.max a
  | [], _ => Nat.le_refl _
  | z :: zs, a => Nat.le_trans (Nat.le_max_left a z) (foldl_max_ge_init zs (Nat.max a z))

theorem exists_eq_arrayMax : ∀ (xs : List Nat) (init : Nat),
    xs = [] ∨ xs.foldl Nat.max init = init ∨ ∃ x ∈ xs, xs.foldl Nat.max init = x
  | [], _ => Or.inl rfl
  | y :: ys, init => by
    simp only [List.foldl_cons]
    rcases exists_eq_arrayMax ys (Nat.max init y) with rfl | hinit | ⟨x, hx, heq⟩
    · by_cases hle : init ≤ y
      · right; right; exact ⟨y, List.mem_cons_self .., by exact Nat.max_eq_right hle⟩
      · right; left; exact Nat.max_eq_left (by omega)
    · by_cases hle : init ≤ y
      · right; right; exact ⟨y, List.mem_cons_self .., by rw [hinit]; exact Nat.max_eq_right hle⟩
      · right; left; rw [hinit]; exact Nat.max_eq_left (by omega)
    · right; right; exact ⟨x, List.mem_cons_of_mem y hx, heq⟩

theorem idx_max_attained (arr : Array Nat) (hpos : 0 < arr.size) (hnz : 0 < arrayMax arr) :
    ∃ p, p < arr.size ∧ idx arr p = arrayMax arr := by
  have hxs : arr.toList ≠ [] := by
    intro h
    have hl : arr.toList.length = 0 := by rw [h]; rfl
    have hsz : arr.size = arr.toList.length := (Array.length_toList).symm
    omega
  have hfold : arr.toList.foldl Nat.max 0 = arrayMax arr := by
    simp [arrayMax, Array.foldl_toList]
  rcases exists_eq_arrayMax arr.toList 0 with h | h | ⟨x, hx, heq⟩
  · exact absurd h hxs
  · have hzero : arrayMax arr = 0 := hfold.symm.trans h
    rw [hzero] at hnz
    exact absurd hnz (Nat.lt_irrefl 0)
  · obtain ⟨p, hp, hget⟩ := List.mem_iff_getElem.mp hx
    have hlt : p < arr.size := by simpa using hp
    refine ⟨p, hlt, ?_⟩
    have hidx : idx arr p = arr[p] := by simp [idx, hlt]
    have hget2 : arr.toList[p] = arr[p] := by simp
    rw [hidx, ← hget2, hget, ← hfold, heq]

def checkHomothetFree (r N : Nat) (shapes : Array (Array Nat)) (col : Array Nat) : Bool :=
  checkValidPalette r N col &&
    allLt shapes.size fun si =>
      let s := idxArr shapes si
      if s.size == 0 then false
      else
        let amax := arrayMax s
        if amax == 0 then false
        else
          let maxD := N / amax + 1
          allLt maxD fun d =>
            if d == 0 then true
            else
              allLt N fun b =>
                if b + d * amax < N then
                  let c0 := idx col (b + d * idx s 0)
                  anyLt s.size fun p => decide (idx col (b + d * idx s p) ≠ c0)
                else true

theorem checkHomothetFree_sound (r N : Nat) (shapes : Array (Array Nat)) (col : Array Nat)
    (h : checkHomothetFree r N shapes col = true) : IsHomothetFree r N shapes col := by
  simp only [checkHomothetFree, Bool.and_eq_true] at h
  refine ⟨checkValidPalette_sound r N col h.1, fun si hsi hspos b d hd hbound hmono => ?_⟩
  have h1 := allLt_sound shapes.size _ h.2 si hsi
  let s := idxArr shapes si
  have hs0 : (s.size == 0) = false := by
    cases hsz : s.size with
    | zero =>
      have : 0 < s.size := hspos
      omega
    | succ _ => rfl
  change (if (s.size == 0) = true then false
          else if (arrayMax s == 0) = true then false
          else _) = true at h1
  rw [hs0] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  let amax := arrayMax s
  have hamax_pos : 0 < amax := by
    by_cases hz : amax = 0
    · have hz' : (amax == 0) = true := by simp [hz]
      change (if (amax == 0) = true then false else _) = true at h1
      rw [hz'] at h1
      simp at h1
    · omega
  have hamax0 : (amax == 0) = false := by
    cases hz : amax with
    | zero => omega
    | succ _ => rfl
  change (if (amax == 0) = true then false else _) = true at h1
  rw [hamax0] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  obtain ⟨pmax, hpmax, hpmax_eq⟩ := idx_max_attained s hspos hamax_pos
  have hbdmax : b + d * amax < N := by
    have hbdp := hbound pmax hpmax
    change b + d * idx s pmax < N at hbdp
    rw [hpmax_eq] at hbdp
    exact hbdp
  have hdlt : d < N / amax + 1 := by
    have hdiv1 : d ≤ d * amax / amax := by
      rw [Nat.mul_div_cancel d hamax_pos]
      exact Nat.le_refl d
    have hle : d * amax / amax ≤ N / amax := Nat.div_le_div_right (by omega)
    omega
  have h2 := allLt_sound (N / amax + 1) _ h1 d hdlt
  have hd0 : (d == 0) = false := by
    cases d with
    | zero => omega
    | succ _ => rfl
  simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h2
  have hb : b < N := by
    have : 1 ≤ d * amax := Nat.mul_pos hd hamax_pos
    omega
  have h3 := allLt_sound N _ h2 b hb
  have hbdmax' : b + d * arrayMax (idxArr shapes si) < N := hbdmax
  split at h3
  · obtain ⟨p, hp, hneq⟩ := anyLt_sound s.size _ h3
    exact (decide_eq_true_eq.mp hneq) (hmono p hp)
  · exact absurd hbdmax' ‹_›

/-- Equivalence between Rado equation z + k*x = (k+1)*y (for x < y)
    and homothet of {0, 1, k+1}: (x, y, z) = (b, b + d, b + (k+1)*d) with d = y - x. -/
theorem rado_homothet_iff (k x y z : Nat) (hx : x < y) :
    z + k * x = (k + 1) * y ↔ y = x + (y - x) ∧ z = x + (k + 1) * (y - x) := by
  have hy : y = x + (y - x) := by omega
  have hmul : (k + 1) * y = (k + 1) * x + (k + 1) * (y - x) := by
    rw [← Nat.mul_add, ← hy]
  have hkx : (k + 1) * x = k * x + x := by
    rw [Nat.add_mul, Nat.one_mul]
  constructor
  · intro hz
    refine ⟨hy, ?_⟩
    omega
  · rintro ⟨_, hz⟩
    omega

/-! ## Fractional Hypergraph Blow-Up Theorem -/

@[inline]
def blowupAt (pals : Array (Array Nat)) (base : Array Nat) (m x : Nat) : Nat :=
  idx (idxArr pals (x % m)) (idx base (x / m))

def CyclicSupportAvoidsAP (m k s r : Nat) (pals : Array (Array Nat)) : Prop :=
  0 < m ∧
  pals.size = m ∧
    (∀ j, j < m → (idxArr pals j).size = s) ∧
    (∀ j p, j < m → p < s → idx (idxArr pals j) p < r) ∧
    (∀ j p1 p2, j < m → p1 < s → p2 < s →
      idx (idxArr pals j) p1 = idx (idxArr pals j) p2 → p1 = p2) ∧
    (∀ c b dm, c < r → b < m → 0 < dm → dm < m →
      ¬ (∀ i, i < k → ∃ p, p < s ∧ idx (idxArr pals ((b + i * dm) % m)) p = c))

def checkCyclicSupports (m k s r : Nat) (pals : Array (Array Nat)) : Bool :=
  (0 < m) && (pals.size == m) &&
    (allLt m fun j =>
      let row := idxArr pals j
      (row.size == s) &&
        (allLt s fun p => decide (idx row p < r)) &&
        (allLt s fun p1 => allLt s fun p2 =>
          if p1 == p2 then true else decide (idx row p1 ≠ idx row p2))) &&
    (allLt r fun c =>
      allLt m fun dm =>
        if dm == 0 then true
        else
          allLt m fun b =>
            anyLt k fun i =>
              let row := idxArr pals ((b + i * dm) % m)
              allLt s fun p => decide (idx row p ≠ c))

theorem checkCyclicSupports_sound (m k s r : Nat) (pals : Array (Array Nat))
    (h : checkCyclicSupports m k s r pals = true) : CyclicSupportAvoidsAP m k s r pals := by
  simp only [checkCyclicSupports, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hm : 0 < m := h.1.1.1
  have hsize : pals.size = m := h.1.1.2
  have hrows := h.1.2
  have hcyc := h.2
  refine ⟨hm, hsize, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have h1 := allLt_sound m _ hrows j hj
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact h1.1.1
  · intro j p hj hp
    have h1 := allLt_sound m _ hrows j hj
    simp only [Bool.and_eq_true] at h1
    exact decide_eq_true_eq.mp (allLt_sound s _ h1.1.2 p hp)
  · intro j p1 p2 hj hp1 hp2 heq
    have h1 := allLt_sound m _ hrows j hj
    simp only [Bool.and_eq_true] at h1
    have h2 := allLt_sound s _ h1.2 p1 hp1
    have h3 := allLt_sound s _ h2 p2 hp2
    by_cases hpe : p1 = p2
    · exact hpe
    · split at h3
      · exact absurd ‹p1 = p2› hpe
      · exact absurd heq (decide_eq_true_eq.mp h3)
  · intro c b dm hc hb hdm1 hdm2 hmem
    have h1 := allLt_sound r _ hcyc c hc
    have h2 := allLt_sound m _ h1 dm hdm2
    have hdm_ne : dm ≠ 0 := Nat.ne_of_gt hdm1
    split at h2
    · exact absurd ‹dm = 0› hdm_ne
    · have h3 := allLt_sound m _ h2 b hb
      obtain ⟨i, hi, hall⟩ := anyLt_sound k _ h3
      obtain ⟨p, hp, hpeq⟩ := hmem i hi
      have hneq := decide_eq_true_eq.mp (allLt_sound s _ hall p hp)
      exact hneq hpeq

/-- General Fractional Hypergraph Blow-Up Theorem:
    Any cyclic k-AP-free support covering on Z_m with fiber size s composed with
    any k-AP-free s-coloring of [0, L) yields a valid k-AP-free r-coloring of [0, m * L). -/
theorem fractional_blowup_sound (m L s r k : Nat)
    (pals : Array (Array Nat)) (base : Array Nat)
    (hk : 2 ≤ k)
    (hcyc : CyclicSupportAvoidsAP m k s r pals)
    (hbase : IsKapFreeFn s k L (idx base)) :
    IsKapFreeFn r k (m * L) (blowupAt pals base m) := by
  rcases hcyc with ⟨hmpos, _, _, hrange, hinj, havoid⟩
  rcases hbase with ⟨hbRange, hbAvoid⟩
  constructor
  · intro x hx
    have hxm : x % m < m := Nat.mod_lt x hmpos
    have hxL : x / m < L := div_lt_of_lt_mul_left hmpos hx
    exact hrange (x % m) (idx base (x / m)) hxm (hbRange (x / m) hxL)
  · intro a d hd had hmono
    have ha_lt : a < m * L := by
      have : 1 ≤ (k - 1) * d := Nat.mul_pos (by omega) hd
      omega
    have hc_lt : blowupAt pals base m a < r := by
      have ham : a % m < m := Nat.mod_lt a hmpos
      have haL : a / m < L := div_lt_of_lt_mul_left hmpos ha_lt
      exact hrange (a % m) (idx base (a / m)) ham (hbRange (a / m) haL)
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
          have : d = 0 := hdq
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
          _ = m * (a0 + j * q) + a % m := by
            rw [Nat.mul_add]
      have hbound_L : a0 + (k - 1) * q < L := by
        have hlast := (hstep (k - 1)).1
        rw [← hlast]
        exact div_lt_of_lt_mul_left hmpos had
      apply hbAvoid a0 q hqpos hbound_L
      intro j hj
      have hxm_lt : (a + j * d) / m < L := by
        have : a + j * d ≤ a + (k - 1) * d := by
          have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega
        exact div_lt_of_lt_mul_left hmpos (by omega)
      have hj_dm := hstep j
      have ha0_lt : a0 < L := div_lt_of_lt_mul_left hmpos ha_lt
      have hsj : idx base (a0 + j * q) < s := by
        rw [← hj_dm.1]
        exact hbRange ((a + j * d) / m) hxm_lt
      have hsa0 : idx base a0 < s := hbRange a0 ha0_lt
      have hmonoj := hmono j hj
      simp only [blowupAt] at hmonoj
      rw [hj_dm.1, hj_dm.2] at hmonoj
      exact hinj (a % m) (idx base (a0 + j * q)) (idx base a0) hr0_lt hsj hsa0 hmonoj
    · let b := a % m
      let dm := d % m
      have hbm : b < m := Nat.mod_lt a hmpos
      have hdm_lt : dm < m := Nat.mod_lt d hmpos
      have hdm_pos : 0 < dm := by omega
      apply havoid (blowupAt pals base m a) b dm hc_lt hbm hdm_pos hdm_lt
      intro j hj
      have hxm_lt : (a + j * d) / m < L := by
        have : a + j * d ≤ a + (k - 1) * d := by
          have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega
        exact div_lt_of_lt_mul_left hmpos (by omega)
      have hmod : (a + j * d) % m = (b + j * dm) % m := by
        rw [Nat.add_mod a (j * d) m, Nat.mul_mod j d m, Nat.add_mod b (j * dm) m,
            Nat.mul_mod j dm m]
        simp only [b, dm, Nat.mod_mod]
      refine ⟨idx base ((a + j * d) / m), hbRange _ hxm_lt, ?_⟩
      have hmonoj := hmono j hj
      simp only [blowupAt] at hmonoj
      rw [← hmod]
      exact hmonoj

/-! ## Exhaustive 2-Color Verifiers for Exact Small Thresholds & Forcing Shapes -/

def checkMaskHas3AP (N m : Nat) : Bool :=
  let maxD := N / 2 + 1
  anyLt maxD fun d =>
    if d == 0 then false
    else
      anyLt N fun a =>
        if a + 2 * d < N then
          let b0 := m.testBit a
          b0 == m.testBit (a + d) && b0 == m.testBit (a + 2 * d)
        else false

def checkAll2ColoringsHave3AP (N : Nat) : Bool :=
  allLt (2 ^ N) (checkMaskHas3AP N)

def checkSubsetMaskHas3AP (pts : Array Nat) (m : Nat) : Bool :=
  anyLt pts.size fun i =>
    anyLt pts.size fun j =>
      if i < j then
        let a := idx pts i
        let b := idx pts j
        let c := 2 * b - a
        anyLt pts.size fun l =>
          decide (idx pts l == c && m.testBit i == m.testBit j && m.testBit i == m.testBit l)
      else false

def checkSubset2Forcing (pts : Array Nat) : Bool :=
  allLt (2 ^ pts.size) (checkSubsetMaskHas3AP pts)

/-- Reflection case for Rado equation z + k*x = (k+1)*y when y < x:
    (z, y, x) = (z, z + k*d, z + (k+1)*d) with d = x - y, i.e. homothet of {0, k, k+1}. -/
theorem rado_homothet_rev_iff (k x y z : Nat) (hyx : y < x) :
    z + k * x = (k + 1) * y ↔ y = z + k * (x - y) ∧ x = z + (k + 1) * (x - y) := by
  have hxy : x = y + (x - y) := by omega
  have hkx : k * x = k * y + k * (x - y) := by
    rw [← Nat.mul_add, ← hxy]
  have hk1 : (k + 1) * y = k * y + y := by
    rw [Nat.add_mul, Nat.one_mul]
  have hk1d : (k + 1) * (x - y) = k * (x - y) + (x - y) := by
    rw [Nat.add_mul, Nat.one_mul]
  constructor
  · intro hz
    refine ⟨?_, ?_⟩ <;> omega
  · rintro ⟨hy, hx⟩
    omega

/-! ## Sound 2-Color Constraint-Propagation & Backtracking UNSAT Checker -/

@[inline]
def idxTriple (arr : Array (Nat × Nat × Nat)) (i : Nat) : Nat × Nat × Nat :=
  if h : i < arr.size then arr[i] else (0, 0, 0)

def edgesInBounds (N : Nat) (edges : Array (Nat × Nat × Nat)) : Bool :=
  allLt edges.size fun i =>
    let e := idxTriple edges i
    decide (e.1 < N ∧ e.2.1 < N ∧ e.2.2 < N)

@[inline]
def upd (col : Nat → Nat) (u val : Nat) (x : Nat) : Nat :=
  if x == u then val else col x

def findConflict (edges : Array (Nat × Nat × Nat)) (col : Nat → Nat) : Bool :=
  anyLt edges.size fun i =>
    let e := idxTriple edges i
    let va := col e.1
    let vb := col e.2.1
    let vc := col e.2.2
    (va < 2) && (vb == va) && (vc == va)

def checkEdgeForce (a b c : Nat) (col : Nat → Nat) : Option (Nat × Nat) :=
  let va := col a
  let vb := col b
  let vc := col c
  if va < 2 && vb == va && vc == 2 then some (c, 1 - va)
  else if va < 2 && vc == va && vb == 2 then some (b, 1 - va)
  else if vb < 2 && vc == vb && va == 2 then some (a, 1 - vb)
  else none

def findForcedAux (edges : Array (Nat × Nat × Nat)) (col : Nat → Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | i + 1 =>
    let e := idxTriple edges i
    match checkEdgeForce e.1 e.2.1 e.2.2 col with
    | some p => some p
    | none => findForcedAux edges col i

def findUnassignedAux (col : Nat → Nat) : Nat → Option Nat
  | 0 => none
  | i + 1 =>
    match findUnassignedAux col i with
    | some u => some u
    | none => if col i ≥ 2 then some i else none

def dfs2Unsat (N : Nat) (edges : Array (Nat × Nat × Nat)) (col : Nat → Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if findConflict edges col then true
    else match findForcedAux edges col edges.size with
      | some (u, val) => dfs2Unsat N edges (upd col u val) fuel
      | none =>
        match findUnassignedAux col N with
        | some u => dfs2Unsat N edges (upd col u 0) fuel && dfs2Unsat N edges (upd col u 1) fuel
        | none => false

def Agrees2 (N : Nat) (col : Nat → Nat) (target : Array Nat) : Prop :=
  ∀ i, i < N → col i < 2 → idx target i = col i

theorem agrees2_upd (N : Nat) (col : Nat → Nat) (target : Array Nat) (u val : Nat)
    (ht : idx target u = val) (hag : Agrees2 N col target) : Agrees2 N (upd col u val) target := by
  intro i hi hlt
  simp only [upd] at hlt ⊢
  by_cases hiu : i = u
  · subst hiu
    simp only [beq_self_eq_true, ↓reduceIte] at hlt ⊢
    exact ht
  · have hneq : (i == u) = false := beq_false_of_ne hiu
    simp only [hneq, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
    exact hag i hi hlt

theorem checkEdgeForce_sound (N : Nat) (a b c u val : Nat) (col : Nat → Nat) (target : Array Nat)
    (ha : a < N) (hb : b < N) (hc : c < N)
    (hvp : ValidPalette 2 N target) (hag : Agrees2 N col target)
    (hmono : ¬ (idx target a = idx target b ∧ idx target b = idx target c))
    (hf : checkEdgeForce a b c col = some (u, val)) :
    u < N ∧ idx target u = val := by
  simp only [checkEdgeForce] at hf
  split at hf
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    injection hf with hp
    have hu : u = c := (congrArg Prod.fst hp).symm
    have hv : val = 1 - col a := (congrArg Prod.snd hp).symm
    have ha_eq := hag a ha h1.1.1
    have hba : col b = col a := h1.1.2
    have hb_eq := hag b hb (by omega)
    have hc_lt : idx target c < 2 := hvp.2 c hc
    rw [hu, hv]
    refine ⟨hc, ?_⟩
    by_cases hce : idx target c = col a
    · exact absurd ⟨by omega, by omega⟩ hmono
    · omega
  · split at hf
    · rename_i _ h2
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
      injection hf with hp
      have hu : u = b := (congrArg Prod.fst hp).symm
      have hv : val = 1 - col a := (congrArg Prod.snd hp).symm
      have ha_eq := hag a ha h2.1.1
      have hca : col c = col a := h2.1.2
      have hc_eq := hag c hc (by omega)
      have hb_lt : idx target b < 2 := hvp.2 b hb
      rw [hu, hv]
      refine ⟨hb, ?_⟩
      by_cases hbe : idx target b = col a
      · exact absurd ⟨by omega, by omega⟩ hmono
      · omega
    · split at hf
      · rename_i _ _ h3
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
        injection hf with hp
        have hu : u = a := (congrArg Prod.fst hp).symm
        have hv : val = 1 - col b := (congrArg Prod.snd hp).symm
        have hb_eq := hag b hb h3.1.1
        have hcb : col c = col b := h3.1.2
        have hc_eq := hag c hc (by omega)
        have ha_lt : idx target a < 2 := hvp.2 a ha
        rw [hu, hv]
        refine ⟨ha, ?_⟩
        by_cases hae : idx target a = col b
        · exact absurd ⟨by omega, by omega⟩ hmono
        · omega
      · contradiction

theorem findForcedAux_sound (N : Nat) (edges : Array (Nat × Nat × Nat)) (col : Nat → Nat) (target : Array Nat)
    (hb : edgesInBounds N edges = true) (hvp : ValidPalette 2 N target) (hag : Agrees2 N col target)
    (havoid : ∀ i, i < edges.size →
      ¬ (idx target (idxTriple edges i).1 = idx target (idxTriple edges i).2.1 ∧
         idx target (idxTriple edges i).2.1 = idx target (idxTriple edges i).2.2)) :
    ∀ k u val, k ≤ edges.size → findForcedAux edges col k = some (u, val) →
      u < N ∧ idx target u = val
  | 0, _, _, _, h => by simp [findForcedAux] at h
  | k + 1, u, val, hk, h => by
    simp only [findForcedAux] at h
    simp only [edgesInBounds] at hb
    have heb := decide_eq_true_eq.mp (allLt_sound edges.size _ hb k (by omega))
    have hav := havoid k (by omega)
    split at h
    · rename_i p hp
      have hp_eq : p = (u, val) := Option.some.inj h
      subst hp_eq
      exact checkEdgeForce_sound N _ _ _ u val col target heb.1 heb.2.1 heb.2.2 hvp hag hav hp
    · exact findForcedAux_sound N edges col target hb hvp hag havoid k u val (by omega) h

theorem findUnassignedAux_bound (col : Nat → Nat) :
    ∀ k u, findUnassignedAux col k = some u → u < k
  | 0, _, h => by simp [findUnassignedAux] at h
  | k + 1, u, h => by
    simp only [findUnassignedAux] at h
    split at h
    · rename_i u0 hu0
      have := Option.some.inj h
      subst this
      exact Nat.lt_succ_of_lt (findUnassignedAux_bound col k u0 hu0)
    · split at h
      · have := Option.some.inj h
        subst this
        exact Nat.lt_succ_self k
      · contradiction

theorem dfs2Unsat_sound (N : Nat) (edges : Array (Nat × Nat × Nat)) (hb : edgesInBounds N edges = true)
    (target : Array Nat) (hvp : ValidPalette 2 N target)
    (havoid : ∀ i, i < edges.size →
      ¬ (idx target (idxTriple edges i).1 = idx target (idxTriple edges i).2.1 ∧
         idx target (idxTriple edges i).2.1 = idx target (idxTriple edges i).2.2)) :
    ∀ fuel col, dfs2Unsat N edges col fuel = true → Agrees2 N col target → False
  | 0, _, h, _ => by simp [dfs2Unsat] at h
  | fuel + 1, col, h, hag => by
    simp only [dfs2Unsat] at h
    split at h
    · rename_i hconf
      obtain ⟨i, hi, he⟩ := anyLt_sound edges.size _ hconf
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
      simp only [edgesInBounds] at hb
      have heb := decide_eq_true_eq.mp (allLt_sound edges.size _ hb i hi)
      have h1_lt : col (idxTriple edges i).1 < 2 := he.1.1
      have h2_eq : col (idxTriple edges i).2.1 = col (idxTriple edges i).1 := he.1.2
      have h3_eq : col (idxTriple edges i).2.2 = col (idxTriple edges i).1 := he.2
      have ha := hag (idxTriple edges i).1 heb.1 h1_lt
      have hb_eq := hag (idxTriple edges i).2.1 heb.2.1 (by omega)
      have hc_eq := hag (idxTriple edges i).2.2 heb.2.2 (by omega)
      exact havoid i hi ⟨by omega, by omega⟩
    · split at h
      · rename_i u val hp
        obtain ⟨huN, hval⟩ :=
          findForcedAux_sound N edges col target hb hvp hag havoid edges.size u val (Nat.le_refl _) hp
        exact dfs2Unsat_sound N edges hb target hvp havoid fuel (upd col u val) h
          (agrees2_upd N col target u val hval hag)
      · split at h
        · rename_i u hu
          have huN : u < N := findUnassignedAux_bound col N u hu
          simp only [Bool.and_eq_true] at h
          have htu := hvp.2 u huN
          rcases Nat.lt_or_ge (idx target u) 1 with h0 | h1
          · have h0' : idx target u = 0 := by omega
            exact dfs2Unsat_sound N edges hb target hvp havoid fuel (upd col u 0) h.1
              (agrees2_upd N col target u 0 h0' hag)
          · have h1' : idx target u = 1 := by omega
            exact dfs2Unsat_sound N edges hb target hvp havoid fuel (upd col u 1) h.2
              (agrees2_upd N col target u 1 h1' hag)
        · contradiction

theorem dfs2Unsat_refutes (N : Nat) (edges : Array (Nat × Nat × Nat)) (fuel : Nat)
    (hb : edgesInBounds N edges = true)
    (h : dfs2Unsat N edges (fun _ => 2) fuel = true) :
    ∀ target, ValidPalette 2 N target →
      (∀ i, i < edges.size → let e := idxTriple edges i; ¬ (idx target e.1 = idx target e.2.1 ∧ idx target e.2.1 = idx target e.2.2)) →
      False := by
  intro target hvp havoid
  exact dfs2Unsat_sound N edges hb target hvp havoid fuel (fun _ => 2) h (fun _ _ hlt => by dsimp at hlt; omega)

end VdwCerts

