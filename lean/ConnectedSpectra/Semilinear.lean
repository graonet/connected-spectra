import Mathlib

namespace ConnectedSpectra
namespace Arithmetic

variable {I : Type*}

/-- A linear set is represented by a base and a finite list of periods.
    Repeated periods are harmless. -/
structure LinearPresentation (I : Type*) where
  base : I → ℕ
  periods : List (I → ℕ)

/-- Explicit nonnegative integer combinations of the periods. -/
def LinearPresentation.denote (P : LinearPresentation I) : Set (I → ℕ) :=
  {x | ∃ c : Fin P.periods.length → ℕ,
    ∀ i, x i = P.base i + ∑ j : Fin P.periods.length, c j * (P.periods.get j) i}

/-- Finite data presenting a semilinear set. -/
abbrev SemilinearPresentation (I : Type*) := List (LinearPresentation I)

def denote (P : SemilinearPresentation I) : Set (I → ℕ) :=
  {x | ∃ Q ∈ P, x ∈ Q.denote}

def IsSemilinear (S : Set (I → ℕ)) : Prop :=
  ∃ P : SemilinearPresentation I, denote P = S

@[simp] theorem denote_nil : denote ([] : SemilinearPresentation I) = ∅ := by
  ext x
  simp [denote]

theorem denote_append (P Q : SemilinearPresentation I) :
    denote (P ++ Q) = denote P ∪ denote Q := by
  ext x
  simp only [denote, Set.mem_setOf_eq, List.mem_append, Set.mem_union]
  constructor
  · rintro ⟨R, hR, hx⟩
    rcases hR with hR | hR
    · exact Or.inl ⟨R, hR, hx⟩
    · exact Or.inr ⟨R, hR, hx⟩
  · rintro (⟨R, hR, hx⟩ | ⟨R, hR, hx⟩)
    · exact ⟨R, Or.inl hR, hx⟩
    · exact ⟨R, Or.inr hR, hx⟩

theorem semilinear_empty : IsSemilinear (∅ : Set (I → ℕ)) :=
  ⟨[], denote_nil⟩

theorem semilinear_union {S T : Set (I → ℕ)}
    (hS : IsSemilinear S) (hT : IsSemilinear T) : IsSemilinear (S ∪ T) := by
  obtain ⟨P, hP⟩ := hS
  obtain ⟨Q, hQ⟩ := hT
  exact ⟨P ++ Q, by rw [denote_append, hP, hQ]⟩

#print axioms denote_nil
#print axioms denote_append
#print axioms semilinear_empty
#print axioms semilinear_union


variable {J : Type*}

/-- A nonnegative linear map sends a base and its periods to their images. -/
def LinearPresentation.map (f : (I → ℕ) →+ (J → ℕ))
    (P : LinearPresentation I) : LinearPresentation J :=
  ⟨f P.base, P.periods.map f⟩

/-- Vector form of membership, convenient for additive homomorphisms. -/
theorem LinearPresentation.mem_denote_iff (P : LinearPresentation I) (x : I → ℕ) :
    x ∈ P.denote ↔ ∃ c : Fin P.periods.length → ℕ,
      x = P.base + ∑ j : Fin P.periods.length, c j • P.periods.get j := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    funext i
    simpa [Finset.sum_apply, nsmul_eq_mul] using hc i
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun i => by simp [Finset.sum_apply, nsmul_eq_mul]⟩

/-- Reindexing periods after mapping a list does not change its length. -/
theorem LinearPresentation.map_denote (f : (I → ℕ) →+ (J → ℕ))
    (P : LinearPresentation I) : (P.map f).denote = f '' P.denote := by
  classical
  have hlen : (P.map f).periods.length = P.periods.length := by
    simp [LinearPresentation.map]
  let e : Fin (P.map f).periods.length ≃ Fin P.periods.length := finCongr hlen
  have hget (j : Fin (P.map f).periods.length) :
      (P.map f).periods.get j = f (P.periods.get (e j)) := by
    simp [LinearPresentation.map, e, finCongr]
  ext y
  constructor
  · intro hy
    obtain ⟨c, hc⟩ := (LinearPresentation.mem_denote_iff _ _).mp hy
    let d : Fin P.periods.length → ℕ := fun j => c (e.symm j)
    refine ⟨P.base + ∑ j : Fin P.periods.length, d j • P.periods.get j,
      (LinearPresentation.mem_denote_iff _ _).mpr ⟨d, rfl⟩, ?_⟩
    rw [hc, map_add, map_sum]
    simp only [map_nsmul, hget]
    change f P.base + _ = f P.base + _
    congr 1
    have he := e.sum_comp (fun j => d j • f (P.periods.get j))
    simpa [d] using he.symm
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (LinearPresentation.mem_denote_iff _ _).mp hx
    refine (LinearPresentation.mem_denote_iff _ _).mpr ⟨fun j => c (e j), ?_⟩
    rw [map_add, map_sum]
    simp only [map_nsmul, hget]
    change f P.base + _ = f P.base + _
    congr 1
    exact (e.sum_comp (fun j => c j • f (P.periods.get j))).symm



/-- The image presentation is obtained by mapping each linear component. -/
theorem denote_map (f : (I → ℕ) →+ (J → ℕ)) (P : SemilinearPresentation I) :
    denote (P.map (LinearPresentation.map f)) = f '' denote P := by
  ext y
  constructor
  · rintro ⟨Q, hQ, hy⟩
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hQ
    rw [LinearPresentation.map_denote] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, ⟨R, hR, hx⟩, rfl⟩
  · rintro ⟨x, ⟨R, hR, hx⟩, rfl⟩
    refine ⟨R.map f, List.mem_map.mpr ⟨R, hR, rfl⟩, ?_⟩
    rw [LinearPresentation.map_denote]
    exact ⟨x, hx, rfl⟩

theorem semilinear_image (f : (I → ℕ) →+ (J → ℕ)) {S : Set (I → ℕ)}
    (hS : IsSemilinear S) : IsSemilinear (f '' S) := by
  obtain ⟨P, rfl⟩ := hS
  exact ⟨P.map (LinearPresentation.map f), denote_map f P⟩

#print axioms LinearPresentation.mem_denote_iff
#print axioms LinearPresentation.map_denote
#print axioms denote_map
#print axioms semilinear_image

/-- Coordinatewise subtraction reconstructs the larger vector. -/
theorem vector_add_sub {x y : I → ℕ} (h : ∀ i, y i ≤ x i) :
    y + (x - y) = x := by
  funext i
  change y i + (x i - y i) = x i
  have hi := h i
  omega

/-- The sum of coordinates is a termination measure. -/
noncomputable def vectorWeight [Fintype I] (x : I → ℕ) : ℕ :=
  ∑ i : I, x i

theorem vectorWeight_add [Fintype I] (x y : I → ℕ) :
    vectorWeight (x + y) = vectorWeight x + vectorWeight y := by
  simp [vectorWeight, Finset.sum_add_distrib]

theorem vectorWeight_pos [Fintype I] (x : I → ℕ) (hx : x ≠ 0) :
    0 < vectorWeight x := by
  classical
  by_contra hn
  have hz : vectorWeight x = 0 := by omega
  apply hx
  funext i
  have hi : x i ≤ vectorWeight x := by
    unfold vectorWeight
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
  change x i = 0
  omega

theorem vectorWeight_sub_lt [Fintype I] {x y : I → ℕ}
    (h : ∀ i, y i ≤ x i) (hy : y ≠ 0) :
    vectorWeight (x - y) < vectorWeight x := by
  have he := congrArg vectorWeight (vector_add_sub h)
  rw [vectorWeight_add] at he
  have hp := vectorWeight_pos y hy
  omega

/-- A difference of two comparable solutions of the same equation is homogeneous. -/
theorem homogeneous_difference {A : Type*} [AddCommGroup A]
    (f : (I → ℕ) →+ A) {x y : I → ℕ}
    (h : ∀ i, y i ≤ x i) (he : f x = f y) :
    f (x - y) = 0 := by
  have hh := congrArg f (vector_add_sub h)
  rw [map_add, he] at hh
  exact add_left_cancel (hh.trans (add_zero (f y)).symm)

/-- Adding a homogeneous solution preserves an inhomogeneous equation. -/
theorem add_homogeneous {A : Type*} [AddCommGroup A]
    (f : (I → ℕ) →+ A) {x y : I → ℕ} {b : A}
    (hx : f x = b) (hy : f y = 0) : f (x + y) = b := by
  rw [map_add, hx, hy, add_zero]

#print axioms vector_add_sub
#print axioms vectorWeight_add
#print axioms vectorWeight_pos
#print axioms vectorWeight_sub_lt
#print axioms homogeneous_difference
#print axioms add_homogeneous

/-- Minimal elements for the coordinatewise order. -/
def minimalVectors (S : Set (I → ℕ)) : Set (I → ℕ) :=
  {x | x ∈ S ∧ ∀ y ∈ S, y ≤ x → y = x}

theorem minimalVectors_antichain (S : Set (I → ℕ)) :
    IsAntichain (· ≤ ·) (minimalVectors S) := by
  intro x hx y hy hne hxy
  exact hne (hy.2 x hx.1 hxy)

/-- Dickson's lemma gives finiteness of the minimal vectors. -/
theorem minimalVectors_finite [Fintype I] (S : Set (I → ℕ)) :
    (minimalVectors S).Finite := by
  have hp : (minimalVectors S).IsPWO :=
    @Pi.isPWO I (fun _ : I => ℕ)
      (fun _ => (inferInstance : LinearOrder ℕ))
      (fun _ => (inferInstance : IsWellOrder ℕ ((· < ·) : ℕ → ℕ → Prop)))
      (inferInstance : Finite I) (minimalVectors S)
  exact (minimalVectors_antichain S).finite_of_partiallyWellOrderedOn hp

/-- Strict coordinatewise comparison strictly increases the weight. -/
theorem vectorWeight_lt_of_le_ne [Fintype I] {x y : I → ℕ}
    (h : x ≤ y) (hne : x ≠ y) : vectorWeight x < vectorWeight y := by
  have he : x + (y - x) = y := vector_add_sub (fun i => h i)
  have hn : y - x ≠ 0 := by
    intro hz
    rw [hz, add_zero] at he
    exact hne he
  have hw := congrArg vectorWeight he
  rw [vectorWeight_add] at hw
  have hp := vectorWeight_pos (y - x) hn
  omega

/-- Every member of a set dominates a minimal member of that set. -/
theorem exists_minimalVector_le [Fintype I] (S : Set (I → ℕ))
    {x : I → ℕ} (hx : x ∈ S) :
    ∃ y ∈ minimalVectors S, y ≤ x := by
  classical
  let P : ℕ → Prop := fun n => ∃ y ∈ S, y ≤ x ∧ vectorWeight y = n
  have hex : ∃ n, P n := ⟨vectorWeight x, x, hx, le_rfl, rfl⟩
  obtain ⟨y, hy, hyx, hw⟩ := Nat.find_spec hex
  refine ⟨y, ⟨hy, ?_⟩, hyx⟩
  intro z hz hzy
  by_contra hne
  have hlt := vectorWeight_lt_of_le_ne hzy hne
  have hP : P (vectorWeight z) := ⟨z, hz, le_trans hzy hyx, rfl⟩
  have hmin := Nat.find_min' hex hP
  omega

#print axioms minimalVectors_antichain
#print axioms minimalVectors_finite
#print axioms vectorWeight_lt_of_le_ne
#print axioms exists_minimalVector_le

/-- The nonzero minimal homogeneous solutions. -/
def homogeneousGenerators {A : Type*} [AddCommGroup A]
    (f : (I → ℕ) →+ A) : Set (I → ℕ) :=
  minimalVectors {x | f x = 0 ∧ x ≠ 0}

theorem homogeneousGenerators_finite [Fintype I] {A : Type*} [AddCommGroup A]
    (f : (I → ℕ) →+ A) : (homogeneousGenerators f).Finite :=
  minimalVectors_finite _

theorem homogeneousGenerator_spec {A : Type*} [AddCommGroup A]
    (f : (I → ℕ) →+ A) {x : I → ℕ} (hx : x ∈ homogeneousGenerators f) :
    f x = 0 ∧ x ≠ 0 := hx.1

/-- Every homogeneous solution is a finite sum of minimal nonzero ones. -/
theorem homogeneous_decomposition [Fintype I] {A : Type*} [AddCommGroup A]
    (f : (I → ℕ) →+ A) (x : I → ℕ) (hx : f x = 0) :
    ∃ l : List (I → ℕ), (∀ y ∈ l, y ∈ homogeneousGenerators f) ∧ l.sum = x := by
  classical
  have aux : ∀ n : ℕ, ∀ z : I → ℕ, vectorWeight z = n → f z = 0 →
      ∃ l : List (I → ℕ), (∀ y ∈ l, y ∈ homogeneousGenerators f) ∧ l.sum = z := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hw hz
      by_cases hzero : z = 0
      · subst z
        exact ⟨[], by simp, by simp⟩
      · obtain ⟨p, hp, hpz⟩ := exists_minimalVector_le
          {v : I → ℕ | f v = 0 ∧ v ≠ 0} (x := z) ⟨hz, hzero⟩
        have hpg : p ∈ homogeneousGenerators f := hp
        obtain ⟨hfp, hpne⟩ := homogeneousGenerator_spec f hpg
        have hlt : vectorWeight (z - p) < n := by
          rw [← hw]
          exact vectorWeight_sub_lt (fun i => hpz i) hpne
        have hdiff : f (z - p) = 0 :=
          homogeneous_difference f (fun i => hpz i) (hz.trans hfp.symm)
        obtain ⟨l, hl, hsum⟩ := ih _ hlt (z - p) rfl hdiff
        refine ⟨p :: l, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with h | h
          · subst y
            exact hpg
          · exact hl y h
        · rw [List.sum_cons, hsum]
          exact vector_add_sub (fun i => hpz i)
  exact aux (vectorWeight x) x rfl hx

/-- Conversely, every finite sum of homogeneous generators is homogeneous. -/
theorem homogeneous_sum {A : Type*} [AddCommGroup A]
    (f : (I → ℕ) →+ A) (l : List (I → ℕ))
    (hl : ∀ y ∈ l, y ∈ homogeneousGenerators f) : f l.sum = 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := homogeneousGenerator_spec f (hl p (by simp))
    have ht : ∀ y ∈ l, y ∈ homogeneousGenerators f := by
      intro y hy
      exact hl y (List.mem_cons.mpr (Or.inr hy))
    rw [List.sum_cons, map_add, hp.1, ih ht, add_zero]

theorem homogeneous_iff_sum [Fintype I] {A : Type*} [AddCommGroup A]
    (f : (I → ℕ) →+ A) (x : I → ℕ) :
    f x = 0 ↔ ∃ l : List (I → ℕ),
      (∀ y ∈ l, y ∈ homogeneousGenerators f) ∧ l.sum = x := by
  constructor
  · exact homogeneous_decomposition f x
  · rintro ⟨l, hl, rfl⟩
    exact homogeneous_sum f l hl

#print axioms homogeneousGenerators_finite
#print axioms homogeneousGenerator_spec
#print axioms homogeneous_decomposition
#print axioms homogeneous_sum
#print axioms homogeneous_iff_sum

/-- A list of generators can be collected into natural multiplicities. -/
theorem list_sum_as_coefficients (P l : List (I → ℕ))
    (hl : ∀ y ∈ l, y ∈ P) :
    ∃ c : Fin P.length → ℕ, l.sum = ∑ j : Fin P.length, c j • P.get j := by
  classical
  induction l with
  | nil =>
    exact ⟨fun _ => 0, by simp⟩
  | cons y l ih =>
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hl y (by simp))
    obtain ⟨c, hc⟩ := ih (fun z hz => hl z (List.mem_cons.mpr (Or.inr hz)))
    let d : Fin P.length → ℕ := fun k => if k = j then 1 else 0
    have hd : (∑ k : Fin P.length, d k • P.get k) = y := by
      rw [Finset.sum_eq_single j]
      · simpa only [d, if_pos rfl, one_nsmul] using hj
      · intro k _ hkj
        simp [d, hkj]
      · simp
    refine ⟨fun k => d k + c k, ?_⟩
    simp only [add_nsmul, Finset.sum_add_distrib, List.sum_cons]
    rw [hd, ← hc]

/-- The fibre is a finite union of translates of the homogeneous monoid. -/
theorem diophantine_fibre_semilinear [Fintype I] {A : Type*} [AddCommGroup A]
    (f : (I → ℕ) →+ A) (b : A) : IsSemilinear {x | f x = b} := by
  classical
  let S : Set (I → ℕ) := {x | f x = b}
  let B := (minimalVectors_finite S).toFinset.toList
  let P := (homogeneousGenerators_finite f).toFinset.toList
  have hB (x : I → ℕ) : x ∈ B ↔ x ∈ minimalVectors S := by simp [B]
  have hP (x : I → ℕ) : x ∈ P ↔ x ∈ homogeneousGenerators f := by simp [P]
  let mk : (I → ℕ) → LinearPresentation I := fun u => ⟨u, P⟩
  refine ⟨B.map mk, ?_⟩
  ext x
  constructor
  · rintro ⟨Q, hQ, hx⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hQ
    have hfu : f u = b := ((hB u).mp hu).1
    obtain ⟨c, hc⟩ := (LinearPresentation.mem_denote_iff _ _).mp hx
    change x = u + ∑ j : Fin P.length, c j • P.get j at hc
    change f x = b
    rw [hc, map_add, map_sum]
    have hz : (∑ j : Fin P.length, f (c j • P.get j)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [map_nsmul, (homogeneousGenerator_spec f ((hP _).mp (List.get_mem P j.val j.isLt))).1, nsmul_zero]
    rw [hz, add_zero, hfu]
  · intro hx
    have hxS : x ∈ S := hx
    obtain ⟨u, hu, hux⟩ := exists_minimalVector_le S hxS
    have hfu : f u = b := hu.1
    have hdiff : f (x - u) = 0 :=
      homogeneous_difference f (fun i => hux i) (hxS.trans hfu.symm)
    obtain ⟨l, hl, hs⟩ := homogeneous_decomposition f (x - u) hdiff
    obtain ⟨c, hc⟩ := list_sum_as_coefficients P l (fun y hy => (hP y).mpr (hl y hy))
    refine ⟨mk u, List.mem_map.mpr ⟨u, (hB u).mpr hu, rfl⟩, ?_⟩
    apply (LinearPresentation.mem_denote_iff _ _).mpr
    refine ⟨c, ?_⟩
    change x = u + ∑ j : Fin P.length, c j • P.get j
    rw [← hc, hs]
    exact (vector_add_sub (fun i => hux i)).symm

#print axioms list_sum_as_coefficients
#print axioms diophantine_fibre_semilinear

/-- Translation preserves semilinearity. -/
theorem semilinear_translate (a : I → ℕ) {S : Set (I → ℕ)}
    (hS : IsSemilinear S) : IsSemilinear ((fun x => a + x) '' S) := by
  obtain ⟨P, rfl⟩ := hS
  let shift : LinearPresentation I → LinearPresentation I :=
    fun Q => ⟨a + Q.base, Q.periods⟩
  refine ⟨P.map shift, ?_⟩
  ext x
  constructor
  · rintro ⟨R, hR, hx⟩
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hR
    obtain ⟨c, hc⟩ := (LinearPresentation.mem_denote_iff _ _).mp hx
    change x = (a + Q.base) + ∑ j : Fin Q.periods.length, c j • Q.periods.get j at hc
    refine ⟨Q.base + ∑ j : Fin Q.periods.length, c j • Q.periods.get j,
      ⟨Q, hQ, (LinearPresentation.mem_denote_iff _ _).mpr ⟨c, rfl⟩⟩, ?_⟩
    rw [hc, add_assoc]
  · rintro ⟨y, ⟨Q, hQ, hy⟩, rfl⟩
    obtain ⟨c, hc⟩ := (LinearPresentation.mem_denote_iff _ _).mp hy
    refine ⟨shift Q, List.mem_map.mpr ⟨Q, hQ, rfl⟩,
      (LinearPresentation.mem_denote_iff _ _).mpr ⟨c, ?_⟩⟩
    change a + y = (a + Q.base) + ∑ j : Fin Q.periods.length, c j • Q.periods.get j
    rw [hc, add_assoc]

/-- The coefficient map of a linear presentation. -/
def LinearPresentation.coeffMap (P : LinearPresentation I) :
    (Fin P.periods.length → ℕ) →+ (I → ℕ) where
  toFun c := ∑ j : Fin P.periods.length, c j • P.periods.get j
  map_zero' := by simp
  map_add' c d := by
    simp only [Pi.add_apply, add_nsmul, Finset.sum_add_distrib]

/-- Restricting one linear component to an additive fibre. -/
theorem linear_inter_fibre {A : Type*} [AddCommGroup A]
    (P : LinearPresentation I) (f : (I → ℕ) →+ A) (b : A) :
    IsSemilinear (P.denote ∩ {x | f x = b}) := by
  let g := P.coeffMap
  let C : Set (Fin P.periods.length → ℕ) := {c | (f.comp g) c = b - f P.base}
  have hC : IsSemilinear C := diophantine_fibre_semilinear (f.comp g) _
  have h := semilinear_translate P.base (semilinear_image g hC)
  have he : ((fun x => P.base + x) '' (g '' C)) = P.denote ∩ {x | f x = b} := by
    ext x
    constructor
    · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩
      change f (g c) = b - f P.base at hc
      refine ⟨(LinearPresentation.mem_denote_iff _ _).mpr ⟨c, rfl⟩, ?_⟩
      change f (P.base + g c) = b
      rw [map_add, hc]
      abel
    · rintro ⟨hx, hf⟩
      obtain ⟨c, hc⟩ := (LinearPresentation.mem_denote_iff _ _).mp hx
      change x = P.base + g c at hc
      change f x = b at hf
      refine ⟨g c, ⟨c, ?_, rfl⟩, hc.symm⟩
      change f (g c) = b - f P.base
      rw [hc, map_add] at hf
      rw [← hf]
      abel
  rwa [he] at h

/-- Semilinear sets are closed under restriction to an additive fibre. -/
theorem semilinear_inter_fibre {A : Type*} [AddCommGroup A]
    {S : Set (I → ℕ)} (hS : IsSemilinear S)
    (f : (I → ℕ) →+ A) (b : A) :
    IsSemilinear (S ∩ {x | f x = b}) := by
  obtain ⟨P, rfl⟩ := hS
  induction P with
  | nil => simpa only [denote_nil, Set.empty_inter] using
      (semilinear_empty : IsSemilinear (∅ : Set (I → ℕ)))
  | cons Q P ih =>
    have he : denote (Q :: P) = Q.denote ∪ denote P := by
      ext x
      simp only [denote, Set.mem_setOf_eq, List.mem_cons, Set.mem_union]
      constructor
      · rintro ⟨R, hR | hR, hx⟩
        · exact Or.inl (hR ▸ hx)
        · exact Or.inr ⟨R, hR, hx⟩
      · rintro (hx | ⟨R, hR, hx⟩)
        · exact ⟨Q, Or.inl rfl, hx⟩
        · exact ⟨R, Or.inr hR, hx⟩
    rw [he, Set.union_inter_distrib_right]
    exact semilinear_union (linear_inter_fibre Q f b) ih

#print axioms semilinear_translate
#print axioms linear_inter_fibre
#print axioms semilinear_inter_fibre

end Arithmetic
end ConnectedSpectra
