import ConnectedSpectra.Semilinear

/-!
Second implementation checkpoint: executable bounded-fibre enumeration and
the elementary coordinate bound for a single integer row. The enumeration
and conditional correctness were compiled successfully by the user; the newly
added coordinate-bound proof and unconditional correctness await elaboration.
No choice-based data and no introduced axioms.
-/

namespace ConnectedSpectra
namespace Arithmetic
namespace Effective

open scoped BigOperators

/-- All vectors with n coordinates in [0,B], in an explicit list order. -/
def boxList : (n : ℕ) → ℕ → List (Fin n → ℕ)
  | 0, _ => [fun i => Fin.elim0 i]
  | n + 1, B =>
    (List.range (B + 1)).flatMap fun k =>
      (boxList n B).map (fun v => Fin.cases k v)

theorem mem_boxList (B : ℕ) {n : ℕ} (x : Fin n → ℕ) :
    x ∈ boxList n B ↔ ∀ i, x i ≤ B := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      have h : (fun i : Fin 0 => (Fin.elim0 i : ℕ)) = x := by
        funext i
        exact Fin.elim0 i
      simp [boxList, h]
  | succ n ih =>
    rw [boxList, List.mem_flatMap]
    constructor
    · rintro ⟨k, hk, hmap⟩
      obtain ⟨v, hmem, heq⟩ := List.mem_map.mp hmap
      have hvBound : ∀ j, v j ≤ B := (ih v).mp hmem
      rw [← heq]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using Nat.le_of_lt_succ (List.mem_range.mp hk)
      · simpa using hvBound j
    · intro h
      refine ⟨x 0, List.mem_range.mpr (Nat.lt_succ_of_le (h 0)), ?_⟩
      refine List.mem_map.mpr ⟨fun j => x j.succ, (ih _).mpr (fun j => h j.succ), ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Do not compute the minimals: enumerate every bounded solution. -/
def boundedSolutions {n : ℕ} {A : Type*} [AddCommGroup A] [DecidableEq A]
    (f : (Fin n → ℕ) →+ A) (b : A) (B : ℕ) : List (Fin n → ℕ) :=
  (boxList n B).filter (fun x => decide (f x = b))

theorem mem_boundedSolutions {n : ℕ} {A : Type*}
    [AddCommGroup A] [DecidableEq A]
    (f : (Fin n → ℕ) →+ A) (b : A) (B : ℕ) (x : Fin n → ℕ) :
    x ∈ boundedSolutions f b B ↔ (∀ i, x i ≤ B) ∧ f x = b := by
  simp [boundedSolutions, mem_boxList]

/-- Every bounded inhomogeneous solution is a base; every bounded homogeneous
solution is a period. Including zero and redundant periods is intentional. -/
def solveBoundedFibre {n : ℕ} {A : Type*}
    [AddCommGroup A] [DecidableEq A]
    (f : (Fin n → ℕ) →+ A) (b : A) (B : ℕ) :
    SemilinearPresentation (Fin n) :=
  (boundedSolutions f b B).map
    (fun u => ⟨u, boundedSolutions f 0 B⟩)

/-- The only extra hypotheses are quantitative bounds. The proof reuses the
existing minimal-solution and homogeneous-decomposition infrastructure. -/
theorem solveBoundedFibre_correct {n : ℕ} {A : Type*}
    [AddCommGroup A] [DecidableEq A]
    (f : (Fin n → ℕ) →+ A) (b : A) (B : ℕ)
    (hB : ∀ u ∈ minimalVectors {x | f x = b}, ∀ i, u i ≤ B)
    (hP : ∀ p ∈ homogeneousGenerators f, ∀ i, p i ≤ B) :
    denote (solveBoundedFibre f b B) = {x | f x = b} := by
  classical
  let bs := boundedSolutions f b B
  let ps := boundedSolutions f 0 B
  let mk : (Fin n → ℕ) → LinearPresentation (Fin n) :=
    fun u => ⟨u, ps⟩
  change denote (bs.map mk) = {x | f x = b}
  ext x
  constructor
  · rintro ⟨Q, hQ, hx⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hQ
    have hfu : f u = b := ((mem_boundedSolutions f b B u).mp hu).2
    obtain ⟨c, hc⟩ := (LinearPresentation.mem_denote_iff _ _).mp hx
    change x = u + ∑ j : Fin ps.length, c j • ps.get j at hc
    change f x = b
    rw [hc, map_add, map_sum]
    have hz : (∑ j : Fin ps.length, f (c j • ps.get j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hp : f (ps.get j) = 0 :=
        ((mem_boundedSolutions f 0 B (ps.get j)).mp
          (List.get_mem ps j.val j.isLt)).2
      rw [map_nsmul, hp, nsmul_zero]
    rw [hz, add_zero, hfu]
  · intro hx
    have hxS : f x = b := hx
    obtain ⟨u, hu, hux⟩ :=
      exists_minimalVector_le {v | f v = b} (x := x) hx
    have hfu : f u = b := hu.1
    have hdiff : f (x - u) = 0 :=
      homogeneous_difference f (fun i => hux i) (hxS.trans hfu.symm)
    obtain ⟨l, hl, hs⟩ := homogeneous_decomposition f (x - u) hdiff
    have hl' : ∀ y ∈ l, y ∈ ps := by
      intro y hy
      have hg := hl y hy
      exact (mem_boundedSolutions f 0 B y).mpr
        ⟨hP y hg, (homogeneousGenerator_spec f hg).1⟩
    obtain ⟨c, hc⟩ := list_sum_as_coefficients ps l hl'
    have hbu : u ∈ bs := (mem_boundedSolutions f b B u).mpr
      ⟨hB u hu, hfu⟩
    refine ⟨mk u, List.mem_map.mpr ⟨u, hbu, rfl⟩, ?_⟩
    apply (LinearPresentation.mem_denote_iff _ _).mpr
    refine ⟨c, ?_⟩
    change x = u + ∑ j : Fin ps.length, c j • ps.get j
    rw [← hc, hs]
    exact (vector_add_sub (fun i => hux i)).symm

/-- One integer equation, as an additive map on natural vectors. -/
def rowMap {n : ℕ} (a : Fin n → ℤ) : (Fin n → ℕ) →+ ℤ where
  toFun x := ∑ i : Fin n, a i * (x i : ℤ)
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]

/-- A deliberately loose, elementary coefficient bound, at least one.
No maximization or choice-dependent enumeration is needed. -/
def rowMagnitude {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  1 + ∑ i : Fin n, (a i).natAbs

def rowBound {n : ℕ} (a : Fin n → ℤ) (b : ℤ) : ℕ :=
  rowMagnitude a + n * rowMagnitude a ^ 2 + b.natAbs

/-- Actual executable candidate presentation, no classical choice in its data. -/
def solveRow {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    SemilinearPresentation (Fin n) :=
  solveBoundedFibre (rowMap a) b (rowBound a b)

/-- The quantitative bounds needed by solveBoundedFibre_correct.
Proved below in rowBoundsValid. -/
def RowBoundsValid {n : ℕ} (a : Fin n → ℤ) (b : ℤ) : Prop :=
  (∀ u ∈ minimalVectors {x | rowMap a x = b}, ∀ i, u i ≤ rowBound a b) ∧
  (∀ p ∈ homogeneousGenerators (rowMap a), ∀ i, p i ≤ rowBound a b)

theorem solveRow_correct_of_bounds {n : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (h : RowBoundsValid a b) :
    denote (solveRow a b) = {x | rowMap a x = b} :=
  solveBoundedFibre_correct _ _ _ h.1 h.2

/-! ### An effective elementary bound for one integer equation -/

/-- A natural vector supported at one coordinate. -/
private def pointVec {n : ℕ} (i : Fin n) (k : ℕ) : Fin n → ℕ :=
  fun j => if j = i then k else 0

private theorem rowMap_pointVec {n : ℕ} (a : Fin n → ℤ)
    (i : Fin n) (k : ℕ) :
    rowMap a (pointVec i k) = a i * (k : ℤ) := by
  change (∑ j : Fin n, a j * (pointVec i k j : ℤ)) = _
  rw [Finset.sum_eq_single i]
  · simp [pointVec]
  · intro j _ hj
    simp [pointVec, hj]
  · simp

theorem rowMagnitude_pos {n : ℕ} (a : Fin n → ℤ) :
    0 < rowMagnitude a := by
  unfold rowMagnitude
  omega

theorem abs_coeff_le_rowMagnitude {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    (a i).natAbs ≤ rowMagnitude a := by
  have h : (a i).natAbs ≤ ∑ j : Fin n, (a j).natAbs :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (a j).natAbs)
      (Finset.mem_univ i)
  unfold rowMagnitude
  omega

private theorem rowMap_neg {n : ℕ} (a : Fin n → ℤ) (u : Fin n → ℕ) :
    rowMap (fun j => -a j) u = -(rowMap a u) := by
  change (∑ j : Fin n, -a j * (u j : ℤ)) =
    -(∑ j : Fin n, a j * (u j : ℤ))
  simp only [neg_mul, Finset.sum_neg_distrib]

private theorem rowBound_neg {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    rowBound (fun j => -a j) (-b) = rowBound a b := by
  simp [rowBound, rowMagnitude]

/-- At a positive coefficient, a coordinate exceeding the bound would
allow a proper nonzero homogeneous subvector or contradict the equation. -/
private theorem row_positive_coordinate_bound {n : ℕ}
    (a : Fin n → ℤ) (b : ℤ) (u : Fin n → ℕ)
    (hu : rowMap a u = b)
    (hmin : ∀ p : Fin n → ℕ, rowMap a p = 0 →
      p ≠ 0 → p ≤ u → p = u)
    (i : Fin n) (hi : 0 < a i) :
    u i ≤ rowBound a b := by
  classical
  by_contra hbad
  let M := rowMagnitude a
  have hlarge : M + n * M ^ 2 + b.natAbs < u i := by
    change ¬ u i ≤ M + n * M ^ 2 + b.natAbs at hbad
    omega
  have hlargeM : M < u i := by omega
  have hM0 : (0 : ℤ) ≤ (M : ℤ) := by positivity
  have habs : ∀ j : Fin n, (a j).natAbs ≤ M :=
    fun j => abs_coeff_le_rowMagnitude a j
  have hiCast : ((a i).natAbs : ℤ) = a i := by
    first
    | exact Int.natAbs_of_nonneg (le_of_lt hi)
    | omega
  -- Opposite-sign coordinates must be small, otherwise a two-coordinate
  -- homogeneous vector can be removed.
  have hnegSmall : ∀ j : Fin n, a j < 0 → u j < M := by
    intro j hj
    by_contra hnot
    have hlargeJ : M ≤ u j := by omega
    have hij : i ≠ j := by
      intro hij
      rw [hij] at hi
      omega
    have hji : j ≠ i := Ne.symm hij
    have hjCast : ((a j).natAbs : ℤ) = -a j := by
      first
      | exact Int.natAbs_of_nonpos (le_of_lt hj)
      | omega
    let p : Fin n → ℕ :=
      pointVec i (a j).natAbs + pointVec j (a i).natAbs
    have hpI : p i = (a j).natAbs := by
      simp [p, pointVec, Pi.add_apply, hij]
    have hpJ : p j = (a i).natAbs := by
      simp [p, pointVec, Pi.add_apply, hji]
    have hpHom : rowMap a p = 0 := by
      simp only [p, map_add, rowMap_pointVec, hiCast, hjCast]
      ring
    have hpNe : p ≠ 0 := by
      intro hp
      have hz := congrFun hp i
      rw [hpI] at hz
      change (a j).natAbs = 0 at hz
      omega
    have hpLe : p ≤ u := by
      intro k
      by_cases hk : k = i
      · subst k
        rw [hpI]
        exact le_trans (habs j) (Nat.le_of_lt hlargeM)
      · by_cases hk' : k = j
        · subst k
          rw [hpJ]
          exact le_trans (habs i) hlargeJ
        · simp [p, pointVec, Pi.add_apply, hk, hk']
    have he := congrFun (hmin p hpHom hpNe hpLe) i
    rw [hpI] at he
    have hjBound := habs j
    omega
  -- Every contribution is at least -M².
  have hterm : ∀ j : Fin n, -(M : ℤ)^2 ≤ a j * (u j : ℤ) := by
    intro j
    have hu0 : (0 : ℤ) ≤ (u j : ℤ) := by positivity
    by_cases hj : 0 ≤ a j
    · have hprod := mul_nonneg hj hu0
      linarith [sq_nonneg (M : ℤ)]
    · have hjNeg : a j < 0 := lt_of_not_ge hj
      have hjCast : ((a j).natAbs : ℤ) = -a j := by
        first
        | exact Int.natAbs_of_nonpos (le_of_lt hjNeg)
        | omega
      have hjBound : ((a j).natAbs : ℤ) ≤ (M : ℤ) := by
        exact_mod_cast habs j
      have hminus : -(M : ℤ) ≤ a j := by omega
      have huLe : (u j : ℤ) ≤ (M : ℤ) := by
        exact_mod_cast (Nat.le_of_lt (hnegSmall j hjNeg))
      calc
        -(M : ℤ)^2 = -(M : ℤ) * (M : ℤ) := by ring
        _ ≤ -(M : ℤ) * (u j : ℤ) :=
          mul_le_mul_of_nonpos_left huLe (neg_nonpos.mpr hM0)
        _ ≤ a j * (u j : ℤ) :=
          mul_le_mul_of_nonneg_right hminus hu0
  -- At i the contribution is at least u_i, since a_i is a positive integer.
  have htermI : (u i : ℤ) ≤ a i * (u i : ℤ) := by
    have hiOne : (1 : ℤ) ≤ a i := by omega
    have hu0 : (0 : ℤ) ≤ (u i : ℤ) := by positivity
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hiOne hu0
  have hsum :
      (∑ j : Fin n, ((if j = i then (u i : ℤ) else 0) - (M : ℤ)^2)) ≤
        ∑ j : Fin n, a j * (u j : ℤ) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = i
    · subst j
      simpa using
        (le_trans (sub_le_self (u i : ℤ) (sq_nonneg (M : ℤ))) htermI)
    · simp only [if_neg hj, zero_sub]
      exact hterm j
  have hunitSum :
      (∑ j : Fin n, if j = i then (u i : ℤ) else 0) = (u i : ℤ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hconstSum : (∑ _j : Fin n, (M : ℤ)^2) =
      (n : ℤ) * (M : ℤ)^2 := by
    simp [nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, hunitSum, hconstSum] at hsum
  change (u i : ℤ) - (n : ℤ) * (M : ℤ)^2 ≤ rowMap a u at hsum
  rw [hu] at hsum
  have hlargeZ : (M : ℤ) + (n : ℤ) * (M : ℤ)^2 +
      (b.natAbs : ℤ) < (u i : ℤ) := by
    exact_mod_cast hlarge
  have hbAbs : b ≤ (b.natAbs : ℤ) := by omega
  linarith

/-- An elementary coordinate bound, valid for both kinds of minimal
solutions: no proper nonzero homogeneous vector lies below u. -/
theorem row_coordinate_bound {n : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (u : Fin n → ℕ) (hu : rowMap a u = b)
    (hmin : ∀ p : Fin n → ℕ, rowMap a p = 0 →
      p ≠ 0 → p ≤ u → p = u) :
    ∀ i, u i ≤ rowBound a b := by
  intro i
  rcases lt_trichotomy (a i) 0 with hneg | hzero | hpos
  · have huNeg : rowMap (fun j => -a j) u = -b := by
      rw [rowMap_neg, hu]
    have hmNeg : ∀ p : Fin n → ℕ, rowMap (fun j => -a j) p = 0 →
        p ≠ 0 → p ≤ u → p = u := by
      intro p hp hn hle
      rw [rowMap_neg] at hp
      exact hmin p (by omega) hn hle
    have hposNeg : 0 < (fun j => -a j) i := by
      change 0 < -a i
      omega
    have h := row_positive_coordinate_bound (fun j => -a j) (-b)
      u huNeg hmNeg i hposNeg
    rwa [rowBound_neg] at h
  · by_contra hbad
    have hB : 1 ≤ rowBound a b := by
      unfold rowBound rowMagnitude
      omega
    have hui : 1 ≤ u i := by omega
    have hpHom : rowMap a (pointVec i 1) = 0 := by
      rw [rowMap_pointVec, hzero, zero_mul]
    have hpNe : pointVec i 1 ≠ (0 : Fin n → ℕ) := by
      intro hp
      have h := congrFun hp i
      simp [pointVec] at h
    have hpLe : pointVec i 1 ≤ u := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa [pointVec] using hui
      · simp [pointVec, hj]
    have h := congrFun (hmin (pointVec i 1) hpHom hpNe hpLe) i
    have hui' : u i = 1 := by
      simpa [pointVec] using h.symm
    omega
  · exact row_positive_coordinate_bound a b u hu hmin i hpos

/-- The quantitative bounds needed by solveBoundedFibre_correct are now
unconditional for one integer row. -/
theorem rowBoundsValid {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    RowBoundsValid a b := by
  constructor
  · intro u hu
    have huF : rowMap a u = b := hu.1
    apply row_coordinate_bound a b u huF
    intro p hp hpNe hpLe
    have hsum : p + (u - p) = u :=
      vector_add_sub (fun i => hpLe i)
    have hdiff : rowMap a (u - p) = b := by
      have he := congrArg (rowMap a) hsum
      rw [map_add, hp, zero_add, huF] at he
      exact he
    have hle : u - p ≤ u := by
      intro i
      exact Nat.sub_le _ _
    have heq : u - p = u := hu.2 (u - p) hdiff hle
    rw [heq] at hsum
    have hz : p = 0 := add_right_cancel
      (show p + u = 0 + u by simpa only [zero_add] using hsum)
    exact False.elim (hpNe hz)
  · intro p hp
    have hpHom := (homogeneousGenerator_spec (rowMap a) hp).1
    have hpBound := row_coordinate_bound a 0 p hpHom
      (fun q hq hqNe hqLe => hp.2 q ⟨hq, hqNe⟩ hqLe)
    intro i
    have hi := hpBound i
    unfold rowBound at hi ⊢
    simp at hi
    omega

/-- Certified executable semilinear presentation of a single integer fibre. -/
theorem solveRow_correct {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    denote (solveRow a b) = {x | rowMap a x = b} :=
  solveRow_correct_of_bounds a b (rowBoundsValid a b)

#print axioms row_coordinate_bound
#print axioms rowBoundsValid
#print axioms solveRow_correct

#print axioms mem_boxList
#print axioms mem_boundedSolutions
#print axioms solveBoundedFibre_correct
#print axioms solveRow_correct_of_bounds

-- Executable smoke tests (not substitutes for correctness proofs):
-- Expected 4 vectors of length 2.
#eval (boxList 2 1).map (fun x => List.ofFn x)
-- x = 1: the only bounded base is [1]; the only period is [0].
#eval (solveRow (n := 1) (fun _ => (1 : ℤ)) 1).map
  (fun P => (List.ofFn P.base, P.periods.map (fun p => List.ofFn p)))
-- 2x = 1: no base.
#eval (solveRow (n := 1) (fun _ => (2 : ℤ)) 1).length
-- -x = -2: one base [2].
#eval (solveRow (n := 1) (fun _ => (-1 : ℤ)) (-2)).map
  (fun P => List.ofFn P.base)
-- x - y = 0: 22 bounded bases (including redundant ones).
#eval (solveRow (n := 2) (fun i => if i = 0 then (1 : ℤ) else -1) 0).length

end Effective
end Arithmetic
end ConnectedSpectra
