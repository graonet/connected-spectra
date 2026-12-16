import ConnectedSpectra.Parikh
import ConnectedSpectra.EffectiveSystems

/-!
Executable Parikh layer via finite supports and the certified integer solver.
No classical choice is used to compute reachability or enumerate subsets.
Finite state/production enumerations and an explicit production indexing
equivalence are inputs. Correctness uses the existing productionHistogram_iff.
This draft awaits compilation against the pinned toolchain.
-/

namespace ConnectedSpectra
namespace Arithmetic
namespace Effective

open scoped BigOperators

/-- All choices of a sublist of a finite list, with an explicit order. -/
def subsetLists {X : Type*} : List X → List (List X)
  | [] => [[]]
  | x :: xs => subsetLists xs ++ (subsetLists xs).map (fun ys => x :: ys)

theorem filter_mem_subsetLists {X : Type*} (f : X → Bool) (xs : List X) :
    xs.filter f ∈ subsetLists xs := by
  induction xs with
  | nil => simp [subsetLists]
  | cons x xs ih =>
    rw [subsetLists]
    apply List.mem_append.mpr
    cases h : f x with
    | false =>
      exact Or.inl (by simpa [List.filter_cons, h] using ih)
    | true =>
      exact Or.inr (List.mem_map.mpr
        ⟨xs.filter f, ih, by simp [List.filter_cons, h]⟩)

/-- Explicit union of presentations over an indexed list. -/
theorem denote_flatMap {I X : Type*} (xs : List X)
    (F : X → SemilinearPresentation I) :
    denote (xs.flatMap F) = {x | ∃ a ∈ xs, x ∈ denote (F a)} := by
  ext x
  constructor
  · rintro ⟨Q, hQ, hx⟩
    obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hQ
    exact ⟨a, ha, Q, hmem, hx⟩
  · rintro ⟨a, ha, Q, hQ, hx⟩
    exact ⟨Q, List.mem_flatMap.mpr ⟨a, ha, hQ⟩, hx⟩

end Effective
end Arithmetic

namespace Trees
namespace Grammar

open Arithmetic
open Arithmetic.Effective

variable {Q A P : Type*} (G : Grammar Q A P)

/-! ### Effective reachability without a search bound -/

/-- A list of states is closed if it contains the initial state and all
children of every enabled production in the support. -/
def SupportClosed (s : Q) (ps : List P) (R : List Q) : Prop :=
  s ∈ R ∧ ∀ p ∈ ps, G.lhs p ∈ R → ∀ q ∈ G.rhs p, q ∈ R

def closedCheck [DecidableEq Q] (s : Q) (ps : List P) (R : List Q) : Bool :=
  decide (s ∈ R) && ps.all (fun p =>
    if G.lhs p ∈ R then (G.rhs p).all (fun q => decide (q ∈ R)) else true)

theorem closedCheck_correct [DecidableEq Q] (s : Q) (ps : List P) (R : List Q) :
    G.closedCheck s ps R = true ↔ G.SupportClosed s ps R := by
  simp only [closedCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, SupportClosed]
  constructor
  · rintro ⟨hs, hc⟩
    refine ⟨hs, ?_⟩
    intro p hp hleft
    have h := hc p hp
    simpa [hleft, List.all_eq_true] using h
  · rintro ⟨hs, hc⟩
    refine ⟨hs, ?_⟩
    intro p hp
    by_cases hleft : G.lhs p ∈ R
    · simpa [hleft, List.all_eq_true] using hc p hp hleft
    · simp [hleft]

theorem reach_mem_closed {s q : Q} {ps : List P} {R : List Q}
    (h : G.Reach ps s q) (hc : G.SupportClosed s ps R) : q ∈ R := by
  obtain ⟨hs, hstep⟩ := hc
  induction h with
  | refl => exact hs
  | step p hp hb h ih => exact hstep p hp ih _ hb

/-- A support is accessible iff every closed set containing the start
contains all active left-hand states. Enumeration of state subsets avoids
having to formalize a shortest-path bound. -/
def accessibleCheck [DecidableEq Q] (states : List Q) (s : Q)
    (ps : List P) : Bool :=
  (subsetLists states).all (fun R =>
    if G.closedCheck s ps R then
      ps.all (fun p => decide (G.lhs p ∈ R))
    else true)

theorem accessibleCheck_correct [DecidableEq Q] (states : List Q)
    (hstates : ∀ q : Q, q ∈ states) (s : Q) (ps : List P) :
    G.accessibleCheck states s ps = true ↔ G.Accessible s ps := by
  constructor
  · intro h
    unfold accessibleCheck at h
    classical
    let R := states.filter (fun q => decide (G.Reach ps s q))
    have hRmem (q : Q) : q ∈ R ↔ G.Reach ps s q := by
      simp [R, hstates q]
    have hRsub : R ∈ subsetLists states := filter_mem_subsetLists _ _
    have hclosed : G.closedCheck s ps R = true := by
      apply (G.closedCheck_correct s ps R).mpr
      refine ⟨(hRmem s).mpr (Reach.refl s), ?_⟩
      intro p hp hl q hq
      exact (hRmem q).mpr (Reach.step p hp hq ((hRmem (G.lhs p)).mp hl))
    have ht := List.all_eq_true.mp h R hRsub
    have ht' : ∀ p ∈ ps, G.lhs p ∈ R := by
      simpa [hclosed, List.all_eq_true] using ht
    intro p hp
    exact (hRmem (G.lhs p)).mp (ht' p hp)
  · intro h
    unfold accessibleCheck
    apply List.all_eq_true.mpr
    intro R _
    by_cases hc : G.closedCheck s ps R = true
    · have hR := (G.closedCheck_correct s ps R).mp hc
      have ht : ∀ p ∈ ps, G.lhs p ∈ R := by
        intro p hp
        exact G.reach_mem_closed (h p hp) hR
      simpa [hc, List.all_eq_true] using ht
    · simp [hc]

/-! ### Computable systems for production counts -/

variable {n : ℕ}

/-- Transport coordinates along an explicit finite enumeration. -/
def unindexMap (ep : Fin n ≃ P) : (Fin n → ℕ) →+ (P → ℕ) where
  toFun x p := x (ep.symm p)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Integer coefficient for the flow equation at q. -/
def flowCoeff [DecidableEq Q] (q : Q) (p : P) : ℤ :=
  (G.parentWeight q p : ℤ) - ((G.rhs p).count q : ℤ)

theorem rowMap_flowCoeff [Fintype P] [DecidableEq Q]
    (ep : Fin n ≃ P) (x : Fin n → ℕ) (q : Q) :
    rowMap (fun j => G.flowCoeff q (ep j)) x =
      G.balanceMap (unindexMap ep x) q := by
  change (∑ j : Fin n, G.flowCoeff q (ep j) * (x j : ℤ)) =
    ∑ p : P, (x (ep.symm p) : ℤ) * G.flowCoeff q p
  have he := ep.sum_comp (fun p => (x (ep.symm p) : ℤ) * G.flowCoeff q p)
  simpa [mul_comm] using he

theorem indexedBalance_iff [Fintype P] [DecidableEq Q]
    (ep : Fin n ≃ P) (s : Q) (x : Fin n → ℕ) :
    G.HistogramBalanced s (unindexMap ep x) ↔
      ∀ q : Q, rowMap (fun j => G.flowCoeff q (ep j)) x =
        (([s] : List Q).count q : ℤ) := by
  rw [G.histogramBalanced_iff_fibre]
  constructor
  · intro h q
    rw [G.rowMap_flowCoeff]
    exact congrFun h q
  · intro h
    funext q
    rw [← G.rowMap_flowCoeff ep x q]
    exact h q

/-- The base and mask implement x_j = 1+w_j on the support and
x_j = 0 outside it. Inactive w_j may be redundant but are harmless. -/
def indexedSupportBase [DecidableEq P] (ep : Fin n ≃ P)
    (ps : List P) : Fin n → ℕ :=
  fun j => if ep j ∈ ps then 1 else 0

def indexedSupportMask [DecidableEq P] (ep : Fin n ≃ P)
    (ps : List P) : (Fin n → ℕ) →+ (Fin n → ℕ) where
  toFun w j := if ep j ∈ ps then w j else 0
  map_zero' := by
    funext j
    simp
  map_add' x y := by
    funext j
    by_cases hj : ep j ∈ ps <;> simp [hj, Pi.add_apply]

theorem rowMap_supportMask [DecidableEq P] (ep : Fin n ≃ P)
    (ps : List P) (a : Fin n → ℤ) (w : Fin n → ℕ) :
    rowMap (fun j => if ep j ∈ ps then a j else 0) w =
      rowMap a (indexedSupportMask ep ps w) := by
  change (∑ j : Fin n, (if ep j ∈ ps then a j else 0) * (w j : ℤ)) =
    ∑ j : Fin n, a j * ((if ep j ∈ ps then w j else 0 : ℕ) : ℤ)
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : ep j ∈ ps <;> simp [hj]

/-- Row for one state, incorporating the affine support shift. -/
def supportedFlowRow [DecidableEq Q] [DecidableEq P]
    (ep : Fin n ≃ P) (s : Q) (ps : List P) (q : Q) : IntegerRow n :=
  (fun j => if ep j ∈ ps then G.flowCoeff q (ep j) else 0,
    (([s] : List Q).count q : ℤ) -
      rowMap (fun j => G.flowCoeff q (ep j)) (indexedSupportBase ep ps))

def solveFixedSupport [DecidableEq Q] [DecidableEq P]
    (states : List Q) (ep : Fin n ≃ P) (s : Q) (ps : List P) :
    SemilinearPresentation (Fin n) :=
  translatePresentation (indexedSupportBase ep ps)
    ((solveSystem (states.map (G.supportedFlowRow ep s ps))).map
      (LinearPresentation.map (indexedSupportMask ep ps)))

theorem solveFixedSupport_correct [DecidableEq Q] [DecidableEq P]
    (states : List Q) (hstates : ∀ q : Q, q ∈ states)
    (ep : Fin n ≃ P) (s : Q) (ps : List P) :
    denote (G.solveFixedSupport states ep s ps) =
      {x | (∀ q : Q, rowMap (fun j => G.flowCoeff q (ep j)) x =
        (([s] : List Q).count q : ℤ)) ∧ ∀ j, 0 < x j ↔ ep j ∈ ps} := by
  rw [solveFixedSupport, denote_translatePresentation, denote_map, solveSystem_correct]
  ext x
  constructor
  · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
    constructor
    · intro q
      have hr := hw (G.supportedFlowRow ep s ps q)
        (List.mem_map.mpr ⟨q, hstates q, rfl⟩)
      change rowMap (fun j => if ep j ∈ ps then G.flowCoeff q (ep j) else 0) w =
        (([s] : List Q).count q : ℤ) -
          rowMap (fun j => G.flowCoeff q (ep j)) (indexedSupportBase ep ps) at hr
      rw [rowMap_supportMask] at hr
      change rowMap (fun j => G.flowCoeff q (ep j))
        (indexedSupportBase ep ps + indexedSupportMask ep ps w) = _
      rw [map_add, hr]
      abel
    · intro j
      change 0 < (if ep j ∈ ps then 1 else 0) +
        (if ep j ∈ ps then w j else 0) ↔ ep j ∈ ps
      by_cases hj : ep j ∈ ps <;> simp [hj]
  · rintro ⟨hflow, hsupport⟩
    let w : Fin n → ℕ := fun j => x j - indexedSupportBase ep ps j
    have hx : indexedSupportBase ep ps + indexedSupportMask ep ps w = x := by
      funext j
      change (if ep j ∈ ps then 1 else 0) +
        (if ep j ∈ ps then x j - indexedSupportBase ep ps j else 0) = x j
      by_cases hj : ep j ∈ ps
      · have hpos := (hsupport j).mpr hj
        simp only [indexedSupportBase, if_pos hj]
        omega
      · have hz : x j = 0 := by
          have hn : ¬ 0 < x j := fun h => hj ((hsupport j).mp h)
          omega
        simp [hj, hz]
    refine ⟨indexedSupportMask ep ps w, ⟨w, ?_, rfl⟩, hx⟩
    intro r hr
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    change rowMap (fun j => if ep j ∈ ps then G.flowCoeff q (ep j) else 0) w =
      (([s] : List Q).count q : ℤ) -
        rowMap (fun j => G.flowCoeff q (ep j)) (indexedSupportBase ep ps)
    rw [rowMap_supportMask]
    have hq := hflow q
    rw [← hx, map_add] at hq
    omega

/-- Compute all production counts in indexed coordinates. All enumerations
are supplied as explicit data; only the proof needs completeness. -/
def computeProductionIndexed [DecidableEq Q] [DecidableEq P]
    (states : List Q) (prods : List P) (ep : Fin n ≃ P) (s : Q) :
    SemilinearPresentation (Fin n) :=
  (subsetLists prods).flatMap (fun ps =>
    if G.accessibleCheck states s ps then G.solveFixedSupport states ep s ps else [])

theorem computeProductionIndexed_correct [Fintype Q] [Fintype P]
    [DecidableEq Q] [DecidableEq P]
    (states : List Q) (hstates : ∀ q : Q, q ∈ states)
    (prods : List P) (hprods : ∀ p : P, p ∈ prods)
    (ep : Fin n ≃ P) (s : Q) :
    denote (G.computeProductionIndexed states prods ep s) =
      {x | ∃ d : G.Tree s, G.productionHistogram d = unindexMap ep x} := by
  rw [computeProductionIndexed, denote_flatMap]
  ext x
  change (∃ ps ∈ subsetLists prods,
      x ∈ denote (if G.accessibleCheck states s ps then
        G.solveFixedSupport states ep s ps else [])) ↔
    (∃ d : G.Tree s, G.productionHistogram d = unindexMap ep x)
  rw [G.productionHistogram_iff, G.indexedBalance_iff ep s x]
  constructor
  · rintro ⟨ps, _, hx⟩
    by_cases hcheck : G.accessibleCheck states s ps = true
    · have hx' : x ∈ denote (G.solveFixedSupport states ep s ps) := by
        simpa [hcheck] using hx
      rw [G.solveFixedSupport_correct states hstates ep s ps] at hx'
      refine ⟨hx'.1, ?_⟩
      have hac := (G.accessibleCheck_correct states hstates s ps).mp hcheck
      have he (p : P) : p ∈ activeProductions (unindexMap ep x) ↔ p ∈ ps := by
        rw [mem_activeProductions]
        simpa [unindexMap] using hx'.2 (ep.symm p)
      exact (G.accessible_congr he s).mpr hac
    · simp [hcheck, denote_nil] at hx
  · rintro ⟨hb, ha⟩
    let ps := prods.filter (fun p => decide (0 < unindexMap ep x p))
    have hps (p : P) : p ∈ ps ↔ 0 < unindexMap ep x p := by
      simp [ps, hprods p]
    have he (p : P) : p ∈ activeProductions (unindexMap ep x) ↔ p ∈ ps := by
      rw [mem_activeProductions, hps]
    have hcheck : G.accessibleCheck states s ps = true :=
      (G.accessibleCheck_correct states hstates s ps).mpr
        ((G.accessible_congr he s).mp ha)
    refine ⟨ps, filter_mem_subsetLists _ _, ?_⟩
    simp only [hcheck, if_true]
    rw [G.solveFixedSupport_correct states hstates ep s ps]
    refine ⟨hb, ?_⟩
    intro j
    have h := hps (ep j)
    simpa [unindexMap] using h.symm

/-! ### Effective projection to emitted labels -/

/-- Computable label projection; its sum ranges over Fin, not a
choice-based enumeration of the production type. -/
def emittedMap [DecidableEq A] (ep : Fin n ≃ P) :
    (Fin n → ℕ) →+ (A → ℕ) where
  toFun x a := ∑ j : Fin n, x j * (if G.label (ep j) = a then 1 else 0)
  map_zero' := by
    funext a
    simp
  map_add' x y := by
    funext a
    change (∑ j : Fin n, (x j + y j) *
        (if G.label (ep j) = a then 1 else 0)) =
      (∑ j : Fin n, x j * (if G.label (ep j) = a then 1 else 0)) +
      (∑ j : Fin n, y j * (if G.label (ep j) = a then 1 else 0))
    simp only [Nat.add_mul, Finset.sum_add_distrib]

theorem emittedMap_eq_labelMap [Fintype P] [DecidableEq A]
    (ep : Fin n ≃ P) (x : Fin n → ℕ) :
    G.emittedMap ep x = G.labelMap (unindexMap ep x) := by
  funext a
  change (∑ j : Fin n, x j * (if G.label (ep j) = a then 1 else 0)) =
    ∑ p : P, x (ep.symm p) * (if G.label p = a then 1 else 0)
  simpa using ep.sum_comp (fun p =>
    x (ep.symm p) * (if G.label p = a then 1 else 0))

def computeLabelHistograms [DecidableEq Q] [DecidableEq P] [DecidableEq A]
    (states : List Q) (prods : List P) (ep : Fin n ≃ P) (s : Q) :
    SemilinearPresentation A :=
  (G.computeProductionIndexed states prods ep s).map
    (LinearPresentation.map (G.emittedMap ep))

theorem computeLabelHistograms_correct [Fintype Q] [Fintype P]
    [DecidableEq Q] [DecidableEq P] [DecidableEq A]
    (states : List Q) (hstates : ∀ q : Q, q ∈ states)
    (prods : List P) (hprods : ∀ p : P, p ∈ prods)
    (ep : Fin n ≃ P) (s : Q) :
    denote (G.computeLabelHistograms states prods ep s) =
      {y | ∃ d : G.Tree s, G.labelHistogram d = y} := by
  rw [computeLabelHistograms, denote_map,
    G.computeProductionIndexed_correct states hstates prods hprods ep s]
  ext y
  constructor
  · rintro ⟨x, ⟨d, hd⟩, rfl⟩
    refine ⟨d, ?_⟩
    rw [G.emittedMap_eq_labelMap, ← hd, G.labelMap_histogram]
  · rintro ⟨d, rfl⟩
    let x : Fin n → ℕ := fun j => G.productionHistogram d (ep j)
    have hx : unindexMap ep x = G.productionHistogram d := by
      funext p
      simp [unindexMap, x]
    refine ⟨x, ⟨d, hx.symm⟩, ?_⟩
    rw [G.emittedMap_eq_labelMap, hx, G.labelMap_histogram]

#print axioms filter_mem_subsetLists
#print axioms denote_flatMap
#print axioms accessibleCheck_correct
#print axioms solveFixedSupport_correct
#print axioms computeProductionIndexed_correct
#print axioms computeLabelHistograms_correct

/-! Smoke tests: two states, two productions, the start points to the
second state only through production 0. No expensive arithmetic eval. -/
private def demoGrammar : Grammar Bool Unit (Fin 2) where
  lhs p := if p = 0 then false else true
  rhs p := if p = 0 then [true] else []
  label _ := ()

#eval demoGrammar.accessibleCheck [false, true] false ([0, 1] : List (Fin 2))
#eval demoGrammar.accessibleCheck [false, true] false ([1] : List (Fin 2))
#eval demoGrammar.accessibleCheck [false, true] false ([] : List (Fin 2))

-- End-to-end test: the only tree consists of one leaf, emitting one label.
private def singletonGrammar : Grammar Unit Unit (Fin 1) where
  lhs _ := ()
  rhs _ := []
  label _ := ()

#eval (singletonGrammar.computeLabelHistograms [()] [0]
  (Equiv.refl (Fin 1)) ()).map (fun Q => Q.base ())

end Grammar
end Trees
end ConnectedSpectra
