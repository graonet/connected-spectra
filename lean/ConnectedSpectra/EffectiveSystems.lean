import ConnectedSpectra.EffectiveDiophantine

/-!
Executable semilinear presentations of nonnegative integer linear systems.

The certified scalar solver in EffectiveDiophantine is used unchanged.
Restrict one linear component by transforming the new equation into a
scalar equation on its coefficients; then fold this operation over rows.
This draft awaits compilation against the project's pinned toolchain.
-/

namespace ConnectedSpectra
namespace Arithmetic
namespace Effective

open scoped BigOperators

variable {I : Type*}

/-- Translate the bases; periods remain unchanged. -/
def translatePresentation (u : I → ℕ) (P : SemilinearPresentation I) :
    SemilinearPresentation I :=
  P.map (fun Q => ⟨u + Q.base, Q.periods⟩)

theorem denote_translatePresentation (u : I → ℕ)
    (P : SemilinearPresentation I) :
    denote (translatePresentation u P) = (fun x => u + x) '' denote P := by
  let shift : LinearPresentation I → LinearPresentation I :=
    fun Q => ⟨u + Q.base, Q.periods⟩
  change denote (P.map shift) = _
  ext x
  constructor
  · rintro ⟨R, hR, hx⟩
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hR
    obtain ⟨c, hc⟩ := (LinearPresentation.mem_denote_iff _ _).mp hx
    change x = (u + Q.base) + ∑ j : Fin Q.periods.length, c j • Q.periods.get j at hc
    refine ⟨Q.base + ∑ j : Fin Q.periods.length, c j • Q.periods.get j,
      ⟨Q, hQ, (LinearPresentation.mem_denote_iff _ _).mpr ⟨c, rfl⟩⟩, ?_⟩
    rw [hc, add_assoc]
  · rintro ⟨y, ⟨Q, hQ, hy⟩, rfl⟩
    obtain ⟨c, hc⟩ := (LinearPresentation.mem_denote_iff _ _).mp hy
    refine ⟨shift Q, List.mem_map.mpr ⟨Q, hQ, rfl⟩,
      (LinearPresentation.mem_denote_iff _ _).mpr ⟨c, ?_⟩⟩
    change u + y = (u + Q.base) + ∑ j : Fin Q.periods.length, c j • Q.periods.get j
    rw [hc, add_assoc]

/-- Change from the original variables to the coefficients of one component. -/
theorem rowMap_coeffMap {n : ℕ} (a : Fin n → ℤ)
    (P : LinearPresentation (Fin n)) (c : Fin P.periods.length → ℕ) :
    rowMap (fun j => rowMap a (P.periods.get j)) c =
      rowMap a (P.coeffMap c) := by
  change (∑ j : Fin P.periods.length, rowMap a (P.periods.get j) * (c j : ℤ)) =
    rowMap a (∑ j : Fin P.periods.length, c j • P.periods.get j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_nsmul]
  simp [nsmul_eq_mul, mul_comm]

/-- Restrict one component to an integer row, using the certified scalar
solver on the coefficients, then exactly project back to the original
variables and translate by the original base. -/
def restrictLinear {n : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (P : LinearPresentation (Fin n)) : SemilinearPresentation (Fin n) :=
  translatePresentation P.base
    ((solveRow (fun j => rowMap a (P.periods.get j))
        (b - rowMap a P.base)).map (LinearPresentation.map P.coeffMap))

theorem restrictLinear_correct {n : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (P : LinearPresentation (Fin n)) :
    denote (restrictLinear a b P) = P.denote ∩ {x | rowMap a x = b} := by
  rw [restrictLinear, denote_translatePresentation, denote_map, solveRow_correct]
  ext x
  constructor
  · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
    have hcc : rowMap a (P.coeffMap c) = b - rowMap a P.base := by
      rw [← rowMap_coeffMap a P c]
      exact hc
    refine ⟨(LinearPresentation.mem_denote_iff _ _).mpr ⟨c, rfl⟩, ?_⟩
    change rowMap a (P.base + P.coeffMap c) = b
    rw [map_add, hcc]
    abel
  · rintro ⟨hx, hf⟩
    obtain ⟨c, hc⟩ := (LinearPresentation.mem_denote_iff _ _).mp hx
    change x = P.base + P.coeffMap c at hc
    change rowMap a x = b at hf
    refine ⟨P.coeffMap c, ⟨c, ?_, rfl⟩, hc.symm⟩
    change rowMap (fun j => rowMap a (P.periods.get j)) c =
      b - rowMap a P.base
    rw [rowMap_coeffMap]
    rw [hc, map_add] at hf
    rw [← hf]
    abel

theorem denote_cons (Q : LinearPresentation I) (P : SemilinearPresentation I) :
    denote (Q :: P) = Q.denote ∪ denote P := by
  ext x
  simp only [denote, Set.mem_setOf_eq, List.mem_cons, Set.mem_union]
  constructor
  · rintro ⟨R, hR | hR, hx⟩
    · exact Or.inl (hR ▸ hx)
    · exact Or.inr ⟨R, hR, hx⟩
  · rintro (hx | ⟨R, hR, hx⟩)
    · exact ⟨Q, Or.inl rfl, hx⟩
    · exact ⟨R, Or.inr hR, hx⟩

/-- Restrict each component and concatenate results: effective union. -/
def restrictPresentation {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    SemilinearPresentation (Fin n) → SemilinearPresentation (Fin n)
  | [] => []
  | Q :: P => restrictLinear a b Q ++ restrictPresentation a b P

theorem restrictPresentation_correct {n : ℕ} (a : Fin n → ℤ) (b : ℤ)
    (P : SemilinearPresentation (Fin n)) :
    denote (restrictPresentation a b P) = denote P ∩ {x | rowMap a x = b} := by
  induction P with
  | nil => simp [restrictPresentation, denote_nil]
  | cons Q P ih =>
    rw [restrictPresentation, denote_append, restrictLinear_correct, ih,
      denote_cons, Set.union_inter_distrib_right]

/-- Unit vector at i. -/
def coordinateUnit {n : ℕ} (i : Fin n) : Fin n → ℕ :=
  fun j => if j = i then 1 else 0

/-- One linear component denoting all natural vectors. -/
def freeLinear (n : ℕ) : LinearPresentation (Fin n) :=
  ⟨0, List.ofFn (fun i : Fin n => coordinateUnit i)⟩

theorem freeLinear_correct (n : ℕ) :
    (freeLinear n).denote = Set.univ := by
  classical
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    have hlen : (freeLinear n).periods.length = n := by
      simp [freeLinear]
    let e : Fin (freeLinear n).periods.length ≃ Fin n := finCongr hlen
    have hget (j : Fin (freeLinear n).periods.length) :
        (freeLinear n).periods.get j = coordinateUnit (e j) := by
      simp [freeLinear, e, finCongr]
      apply congrArg (fun k : Fin n => coordinateUnit k)
      apply Fin.ext
      rfl
    have hx : x = ∑ j : Fin n, x j • coordinateUnit j := by
      funext i
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, nsmul_eq_mul, coordinateUnit]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    apply (LinearPresentation.mem_denote_iff _ _).mpr
    refine ⟨fun j => x (e j), ?_⟩
    change x = 0 + ∑ j : Fin (freeLinear n).periods.length,
      x (e j) • (freeLinear n).periods.get j
    rw [zero_add]
    simp only [hget]
    exact hx.trans (e.sum_comp (fun j => x j • coordinateUnit j)).symm

def freePresentation (n : ℕ) : SemilinearPresentation (Fin n) :=
  [freeLinear n]

theorem freePresentation_correct (n : ℕ) :
    denote (freePresentation n) = Set.univ := by
  simp [freePresentation, denote_cons, freeLinear_correct, denote_nil]

/-- One row consists of a signed coefficient vector and an integer RHS. -/
abbrev IntegerRow (n : ℕ) := (Fin n → ℤ) × ℤ

/-- Rows are folded sequentially. In particular no effective multirow
Diophantine bound (and no Presburger quantifier elimination) is needed. -/
def restrictRows {n : ℕ} (P : SemilinearPresentation (Fin n))
    (rows : List (IntegerRow n)) : SemilinearPresentation (Fin n) :=
  rows.foldl (fun Q r => restrictPresentation r.1 r.2 Q) P

theorem restrictRows_correct {n : ℕ}
    (P : SemilinearPresentation (Fin n)) (rows : List (IntegerRow n)) :
    denote (restrictRows P rows) =
      {x | x ∈ denote P ∧ ∀ r ∈ rows, rowMap r.1 x = r.2} := by
  induction rows generalizing P with
  | nil =>
    ext x
    simp [restrictRows]
  | cons r rs ih =>
    change denote (restrictRows (restrictPresentation r.1 r.2 P) rs) =
      {x | x ∈ denote P ∧ ∀ q ∈ r :: rs, rowMap q.1 x = q.2}
    rw [ih, restrictPresentation_correct]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨⟨hp, hr⟩, hrest⟩
      refine ⟨hp, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with he | hm
      · subst q
        exact hr
      · exact hrest q hm
    · rintro ⟨hp, h⟩
      exact ⟨⟨hp, h r (List.mem_cons_self _ _)⟩,
        fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

/-- Total executable presentation of a finite system of linear equations
over nonnegative integer unknowns. -/
def solveSystem {n : ℕ} (rows : List (IntegerRow n)) :
    SemilinearPresentation (Fin n) :=
  restrictRows (freePresentation n) rows

theorem solveSystem_correct {n : ℕ} (rows : List (IntegerRow n)) :
    denote (solveSystem rows) = {x | ∀ r ∈ rows, rowMap r.1 x = r.2} := by
  rw [solveSystem, restrictRows_correct, freePresentation_correct]
  ext x
  simp

#print axioms denote_translatePresentation
#print axioms rowMap_coeffMap
#print axioms restrictLinear_correct
#print axioms restrictPresentation_correct
#print axioms freeLinear_correct
#print axioms restrictRows_correct
#print axioms solveSystem_correct

-- The zero-dimensional unconstrained space contains the empty vector.
#eval (solveSystem (n := 0) []).map (fun Q => List.ofFn Q.base)
-- x = 1 and x = 2: impossible.
#eval (solveSystem (n := 1) [(fun _ => (1 : ℤ), 1),
  (fun _ => (1 : ℤ), 2)]).length
-- x+y=1 and x=1: all returned bases equal [1,0].
-- Redundant bases are expected from the intentionally loose solver.
#eval (solveSystem (n := 2) [(fun _ => (1 : ℤ), 1),
  (fun i => if i = 0 then (1 : ℤ) else 0, 1)]).map
    (fun Q => List.ofFn Q.base)

end Effective
end Arithmetic
end ConnectedSpectra
