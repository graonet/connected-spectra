import ConnectedSpectra.EffectiveFinite

/-!
Final executable certificate compiler. Its checks are Boolean computations
over the explicit finite lists, rather than classical decisions about
the corresponding propositions. Completeness and soundness are inherited
from the verified certificate encoding and the effective Parikh solver.
-/

namespace ConnectedSpectra
namespace Arithmetic
namespace Effective

namespace FiniteList

variable {A : Type*}

def allCheck (E : FiniteList A) (f : A → Bool) : Bool :=
  E.values.all f

theorem allCheck_correct (E : FiniteList A) (f : A → Bool) :
    E.allCheck f = true ↔ ∀ a, f a = true := by
  simp only [allCheck, List.all_eq_true]
  exact ⟨fun h a => h a (E.complete a), fun h a _ => h a⟩

end FiniteList

def impliesCheck (p q : Bool) : Bool :=
  if p then q else true

theorem impliesCheck_correct (p q : Bool) :
    impliesCheck p q = true ↔ (p = true → q = true) := by
  cases p <;> cases q <;> decide

def iffCheck (p q : Bool) : Bool :=
  decide (p = q)

theorem iffCheck_correct (p q : Bool) :
    iffCheck p q = true ↔ (p = true ↔ q = true) := by
  cases p <;> cases q <;> decide

def pairwiseCheck {A : Type*} (f : A → A → Bool) : List A → Bool
  | [] => true
  | a :: xs => xs.all (f a) && pairwiseCheck f xs

theorem pairwiseCheck_correct {A : Type*} (f : A → A → Bool) (xs : List A) :
    pairwiseCheck f xs = true ↔ xs.Pairwise (fun a b => f a b = true) := by
  induction xs with
  | nil => simp [pairwiseCheck]
  | cons a xs ih =>
    simp [pairwiseCheck, List.pairwise_cons, List.all_eq_true, ih]

/-- Recover executable decidability from a certified Boolean check. -/
def decOfCheck {p : Prop} (b : Bool) (h : b = true ↔ p) : Decidable p :=
  if hb : b = true then isTrue (h.mp hb) else isFalse (fun hp => hb (h.mpr hp))

end Effective
end Arithmetic

namespace Encoding
namespace Effective

open scoped BigOperators
open Arithmetic Arithmetic.Effective

variable {L : LCS}

namespace LCSLists
variable (D : LCSLists L)

/-! ### Rare configurations -/

/-- Count active slots of each colour directly in the finite configuration.
The original colorSlots uses a classical predicate and is proof-only here. -/
def rareSmallCheck (C : RareConfig L) : Bool :=
  D.colors.allCheck (fun e =>
    decide ((C.1.filter (fun k => k.1 = e)).card < thresholdExec L))

theorem rareSmallCheck_correct (C : RareConfig L) :
    D.rareSmallCheck C = true ↔ RareSmall (fun e i => (e, i) ∈ C.1) := by
  classical
  letI : DecidableEq L.E := L.dE
  have hs : activeSlots (fun e i => (e, i) ∈ C.1) = C.1 := by
    ext k
    exact mem_activeSlots k
  have hc (e : L.E) :
      ((C.1.filter (fun k => k.1 = e)).card) =
        (colorSlots (fun f i => (f, i) ∈ C.1) e).card := by
    have h := activeSlots_color_card (fun f i => (f, i) ∈ C.1) e
    rw [hs] at h
    exact h
  simp only [rareSmallCheck, FiniteList.allCheck_correct, decide_eq_true_eq,
    thresholdExec_eq, RareSmall, hc]

def validCheck (C : RareConfig L) : Bool :=
  D.rareSmallCheck C &&
  D.colors.allCheck (fun e => (slotIndices L).allCheck (fun i =>
    impliesCheck (decide ((e, i) ∈ C.1))
      (decide (C.2.1 (e, i, false) ≠ C.2.1 (e, i, true))))) &&
  D.colors.allCheck (fun e => (slotIndices L).allCheck (fun i =>
    impliesCheck (decide ((e, i) ∈ C.1))
      (decide (s(C.2.2 (e, i, false), C.2.2 (e, i, true)) = L.ends e)))) &&
  D.colors.allCheck (fun e => (slotIndices L).allCheck (fun i =>
    D.colors.allCheck (fun f => (slotIndices L).allCheck (fun j =>
      impliesCheck (decide ((e, i) ∈ C.1))
        (impliesCheck (decide ((f, j) ∈ C.1))
          (impliesCheck
            (decide (s(C.2.1 (e, i, false), C.2.1 (e, i, true)) =
              s(C.2.1 (f, j, false), C.2.1 (f, j, true))))
            (decide (e = f ∧ i = j)))))))) &&
  D.marks.allCheck (fun m => D.marks.allCheck (fun n =>
    impliesCheck (decide ((m.1, m.2.1) ∈ C.1))
      (impliesCheck (decide ((n.1, n.2.1) ∈ C.1))
        (impliesCheck (decide (C.2.1 m = C.2.1 n))
          (decide (C.2.2 m = C.2.2 n))))))

theorem validCheck_correct (C : RareConfig L) :
    D.validCheck C = true ↔ C.Valid := by
  simp only [validCheck, Bool.and_eq_true, rareSmallCheck_correct,
    FiniteList.allCheck_correct, impliesCheck_correct, decide_eq_true_eq,
    RareConfig.Valid, RareConfig.blockPair, RareConfig.block,
    RareConfig.endpointType, RareConfig.active, and_assoc]

/-! ### Local grammar compatibility -/

def marksMatchCheck (a : LocalLabel L) : Bool :=
  D.colors.allCheck (fun e =>
    decide ((a.rareInc e).val = (a.marks.filter fun m => m.1 = e).card))

theorem marksMatchCheck_correct (a : LocalLabel L) :
    D.marksMatchCheck a = true ↔ a.MarksMatch := by
  simp only [marksMatchCheck, FiniteList.allCheck_correct, decide_eq_true_eq,
    LocalLabel.MarksMatch]

def childCompatibleCheck (a b : LocalLabel L) : Bool :=
  D.colors.values.any (fun e =>
    decide (b.parentColor = some e) &&
    decide (s(a.atomType, b.atomType) = L.ends e))

theorem childCompatibleCheck_correct (a b : LocalLabel L) :
    D.childCompatibleCheck a b = true ↔ ChildCompatible a b := by
  simp only [childCompatibleCheck, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, ChildCompatible]
  constructor
  · rintro ⟨e, _, he⟩
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    exact ⟨e, D.colors.complete e, he⟩

def treeIncMatchCheck (a : LocalLabel L) (cs : List (TreeState L)) : Bool :=
  D.colors.allCheck (fun e =>
    decide ((a.treeInc e).val =
      (if a.parentColor = some e then 1 else 0) +
      (cs.filter (fun c => decide (c.1.val.parentColor = some e))).length))

theorem treeIncMatchCheck_correct (a : LocalLabel L) (cs : List (TreeState L)) :
    D.treeIncMatchCheck a cs = true ↔ TreeIncMatch a cs := by
  simp only [treeIncMatchCheck, FiniteList.allCheck_correct, decide_eq_true_eq,
    TreeIncMatch, parentInc]

/-- Explicit disjointness decision: test all possible marks. -/
def disjointCheck (S T : Finset (Mark L)) : Bool :=
  D.marks.allCheck (fun m =>
    impliesCheck (decide (m ∈ S)) (decide (m ∉ T)))

theorem disjointCheck_correct (S T : Finset (Mark L)) :
    D.disjointCheck S T = true ↔ Disjoint S T := by
  simp only [disjointCheck, FiniteList.allCheck_correct,
    impliesCheck_correct, decide_eq_true_eq, Finset.disjoint_left]

def marksDisjointCheck (a : LocalLabel L) (cs : List (TreeState L)) : Bool :=
  cs.all (fun c => D.disjointCheck a.marks c.2) &&
    pairwiseCheck D.disjointCheck (cs.map Prod.snd)

theorem marksDisjointCheck_correct (a : LocalLabel L) (cs : List (TreeState L)) :
    D.marksDisjointCheck a cs = true ↔ MarksDisjoint a cs := by
  simp only [marksDisjointCheck, Bool.and_eq_true, List.all_eq_true,
    pairwiseCheck_correct, disjointCheck_correct, MarksDisjoint]

def marksUnionCheck (q : TreeState L) (cs : List (TreeState L)) : Bool :=
  D.marks.allCheck (fun m =>
    iffCheck (decide (m ∈ q.2))
      (decide (m ∈ q.1.val.marks) || cs.any (fun c => decide (m ∈ c.2))))

theorem marksUnionCheck_correct (q : TreeState L) (cs : List (TreeState L)) :
    D.marksUnionCheck q cs = true ↔ MarksUnion q cs := by
  simp only [marksUnionCheck, FiniteList.allCheck_correct, iffCheck_correct,
    Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, MarksUnion]

def transitionCheck (q : TreeState L) (cs : List (TreeState L)) : Bool :=
  decide (cs.length ≤ deltaExec L) &&
    D.marksMatchCheck q.1.val &&
    cs.all (fun c => D.childCompatibleCheck q.1.val c.1.val) &&
    D.treeIncMatchCheck q.1.val cs &&
    D.marksDisjointCheck q.1.val cs &&
    D.marksUnionCheck q cs

theorem transitionCheck_correct (q : TreeState L) (cs : List (TreeState L)) :
    D.transitionCheck q cs = true ↔ TransitionCompatible q cs := by
  simp only [transitionCheck, Bool.and_eq_true, decide_eq_true_eq,
    deltaExec_eq, marksMatchCheck_correct, List.all_eq_true,
    childCompatibleCheck_correct, treeIncMatchCheck_correct,
    marksDisjointCheck_correct, marksUnionCheck_correct, TransitionCompatible, and_assoc]

def labelCompatibleCheck (C : RareConfig L) (a : LocalLabel L) : Bool :=
  D.marks.allCheck (fun m =>
    impliesCheck (decide (m ∈ a.marks))
      (decide ((m.1, m.2.1) ∈ C.1) && decide (C.2.2 m = a.atomType))) &&
  D.marks.allCheck (fun m =>
    impliesCheck (decide (m ∈ a.marks))
      (D.marks.allCheck (fun n =>
        iffCheck (decide (n ∈ a.marks))
          (decide ((n.1, n.2.1) ∈ C.1) && decide (C.2.1 n = C.2.1 m))))) &&
  D.colors.allCheck (fun e => (slotIndices L).allCheck (fun i =>
    impliesCheck (decide ((e, i) ∈ C.1))
      (decide ((a.abundantInc e).val = 0))))

theorem labelCompatibleCheck_correct (C : RareConfig L) (a : LocalLabel L) :
    D.labelCompatibleCheck C a = true ↔ C.LabelCompatible a := by
  simp only [labelCompatibleCheck, Bool.and_eq_true, FiniteList.allCheck_correct,
    impliesCheck_correct, iffCheck_correct, decide_eq_true_eq,
    RareConfig.LabelCompatible, RareConfig.active, RareConfig.block,
    RareConfig.endpointType, and_assoc]

def edgeCompatibleCheck (C : RareConfig L) (a b : LocalLabel L) : Bool :=
  D.marks.allCheck (fun m => impliesCheck (decide (m ∈ a.marks))
    (D.marks.allCheck (fun n => impliesCheck (decide (n ∈ b.marks))
      (D.colors.allCheck (fun e => (slotIndices L).allCheck (fun i =>
        impliesCheck (decide ((e, i) ∈ C.1))
          (decide (s(C.2.1 m, C.2.1 n) ≠
            s(C.2.1 (e, i, false), C.2.1 (e, i, true))))))))))

theorem edgeCompatibleCheck_correct (C : RareConfig L) (a b : LocalLabel L) :
    D.edgeCompatibleCheck C a b = true ↔ C.EdgeCompatible a b := by
  simp only [edgeCompatibleCheck, FiniteList.allCheck_correct, impliesCheck_correct,
    decide_eq_true_eq, RareConfig.EdgeCompatible, RareConfig.blockPair, RareConfig.block]

def acceptsCheck (C : RareConfig L) (q : TreeState L) : Bool :=
  decide (q.1.val.parentColor = none) &&
  D.marks.allCheck (fun m =>
    iffCheck (decide (m ∈ q.2)) (decide ((m.1, m.2.1) ∈ C.1)))

theorem acceptsCheck_correct (C : RareConfig L) (q : TreeState L) :
    D.acceptsCheck C q = true ↔ C.Accepts q := by
  simp only [acceptsCheck, Bool.and_eq_true, decide_eq_true_eq,
    FiniteList.allCheck_correct, iffCheck_correct, RareConfig.Accepts, RareConfig.active]

def compatibleCheck (C : RareConfig L) (q : TreeState L)
    (cs : List (TreeState L)) : Bool :=
  D.transitionCheck q cs &&
    D.labelCompatibleCheck C q.1.val &&
    cs.all (fun c => D.edgeCompatibleCheck C q.1.val c.1.val)

theorem compatibleCheck_correct (C : RareConfig L) (q : TreeState L)
    (cs : List (TreeState L)) :
    D.compatibleCheck C q cs = true ↔ C.Compatible q cs := by
  simp only [compatibleCheck, Bool.and_eq_true, transitionCheck_correct,
    labelCompatibleCheck_correct, List.all_eq_true, edgeCompatibleCheck_correct,
    RareConfig.Compatible, and_assoc]

/-! ### Executable enumeration and indexing of productions -/

def productionValidDec (C : RareConfig L) (p : TreeState L × ChildCode L) :
    Decidable (C.Compatible p.1 p.2.decode) :=
  decOfCheck (D.compatibleCheck C p.1 (List.ofFn p.2.2))
    (D.compatibleCheck_correct C p.1 (List.ofFn p.2.2))

def productions (C : RareConfig L) : FiniteList (Production C) := by
  letI : DecidablePred (fun p : TreeState L × ChildCode L => C.Compatible p.1 p.2.decode) :=
    D.productionValidDec C
  exact (D.states.prod D.childCodes).subtypes (fun p => C.Compatible p.1 p.2.decode)

def productionDecEq (C : RareConfig L) : DecidableEq (Production C) := by
  letI : DecidableEq (TreeState L) := D.stateDecEq
  letI : DecidableEq (ChildCode L) := D.childCodeDecEq
  intro a b
  exact if h : a.val.1 = b.val.1 ∧ a.val.2 = b.val.2 then
    isTrue (Subtype.ext (Prod.ext h.1 h.2))
  else isFalse (fun he => h (by subst b; exact ⟨rfl, rfl⟩))

def productionSize (C : RareConfig L) : ℕ := by
  letI : DecidableEq (Production C) := D.productionDecEq C
  exact (D.productions C).size

def productionIndex (C : RareConfig L) : Fin (D.productionSize C) ≃ Production C := by
  letI : DecidableEq (Production C) := D.productionDecEq C
  exact (D.productions C).indexing

/-! ### Accepted histograms, using the executable Parikh theorem -/

/-- The existing certificate grammar has these executable projections. -/
def grammarExec (C : RareConfig L) :
    Trees.Grammar (TreeState L) (LocalLabel.Alphabet L) (Production C) where
  lhs p := p.val.1
  rhs p := List.ofFn p.val.2.2
  label p := p.val.1.1

theorem grammarExec_eq (C : RareConfig L) :
    grammarExec C = certificateGrammar C := rfl

def computeAtRoot (C : RareConfig L) (q : TreeState L) :
    SemilinearPresentation (LocalLabel.Alphabet L) := by
  letI : DecidableEq (TreeState L) := D.stateDecEq
  letI : DecidableEq (Production C) := D.productionDecEq C
  letI : DecidableEq (LocalLabel.Alphabet L) := D.alphabetDecEq
  exact (grammarExec C).computeLabelHistograms D.states.values
    (D.productions C).values (D.productionIndex C) q

/-- A histogram evaluated with the explicitly executable equality decision. -/
def treeHistogram (C : RareConfig L) {q : TreeState L}
    (t : (certificateGrammar C).Tree q) : LocalLabel.Alphabet L → ℕ := by
  letI : DecidableEq (LocalLabel.Alphabet L) := D.alphabetDecEq
  exact (grammarExec C).labelHistogram t

theorem computeAtRoot_correct (C : RareConfig L) (q : TreeState L) :
    denote (D.computeAtRoot C q) =
      {y | ∃ t : (certificateGrammar C).Tree q, D.treeHistogram C t = y} := by
  letI : DecidableEq (TreeState L) := D.stateDecEq
  letI : DecidableEq (Production C) := D.productionDecEq C
  letI : DecidableEq (LocalLabel.Alphabet L) := D.alphabetDecEq
  exact (certificateGrammar C).computeLabelHistograms_correct
    D.states.values D.states.complete (D.productions C).values
    (D.productions C).complete (D.productionIndex C) q

theorem histogram_eq_treeHistogram (C : RareConfig L) (d : AcceptedDerivation C) :
    d.histogram = D.treeHistogram C d.tree := by
  classical
  have he : D.alphabetDecEq = Classical.decEq (LocalLabel.Alphabet L) :=
    Subsingleton.elim _ _
  simp [AcceptedDerivation.histogram, treeHistogram, grammarExec_eq, he]
  exact congrArg (fun dec : DecidableEq (LocalLabel.Alphabet L) =>
    @Trees.Grammar.labelHistogram _ _ _ (certificateGrammar C) dec [d.root] d.tree)
    (Subsingleton.elim _ _)

def computeAccepted : SemilinearPresentation (LocalLabel.Alphabet L) :=
  D.configurations.values.flatMap (fun C =>
    if D.validCheck C then
      D.states.values.flatMap (fun q =>
        if D.acceptsCheck C q then D.computeAtRoot C q else [])
    else [])

theorem computeAccepted_correct :
    denote D.computeAccepted = acceptedHistograms L := by
  rw [computeAccepted, denote_flatMap]
  ext y
  constructor
  · rintro ⟨C, _, hy⟩
    by_cases hc : D.validCheck C = true
    · simp only [hc, if_true] at hy
      rw [denote_flatMap] at hy
      obtain ⟨q, _, hy⟩ := hy
      by_cases hq : D.acceptsCheck C q = true
      · simp only [hq, if_true] at hy
        rw [D.computeAtRoot_correct C q] at hy
        obtain ⟨t, ht⟩ := hy
        let d : AcceptedDerivation C :=
          ⟨(D.validCheck_correct C).mp hc, q, (D.acceptsCheck_correct C q).mp hq, t⟩
        refine ⟨C, d, ?_⟩
        rw [D.histogram_eq_treeHistogram C d]
        exact ht
      · simp [hq, denote_nil] at hy
    · simp [hc, denote_nil] at hy
  · rintro ⟨C, d, hd⟩
    have hc := (D.validCheck_correct C).mpr d.config_valid
    have hq := (D.acceptsCheck_correct C d.root).mpr d.root_accepts
    refine ⟨C, D.configurations.complete C, ?_⟩
    simp only [hc, if_true]
    rw [denote_flatMap]
    refine ⟨d.root, D.states.complete d.root, ?_⟩
    simp only [hq, if_true]
    rw [D.computeAtRoot_correct]
    exact ⟨d.tree, (D.histogram_eq_treeHistogram C d).symm.trans hd⟩

/-! ### The effective spectrum theorem -/

def computeSpectrum : SemilinearPresentation L.Profile :=
  computeSpectrumFromAccepted D.alphabetIndex D.colorIndex
    (inferInstance : DecidableEq (Sym2 L.T)) D.profileDecEq
    D.balanceIndices.values (thresholdExec L) D.computeAccepted

/-- The presentation is calculated from L and its explicit input lists;
there are no assumptions about derived certificates or presentations. -/
theorem computeSpectrum_correct :
    denote D.computeSpectrum = spectrum L :=
  computeSpectrumFromAccepted_correct D.alphabetIndex D.colorIndex
    (inferInstance : DecidableEq (Sym2 L.T)) D.profileDecEq
    D.balanceIndices.values D.balanceIndices.complete (thresholdExec L)
    (thresholdExec_eq L) D.computeAccepted D.computeAccepted_correct

/-! ### Explicit finite output coordinates

Every admissible profile is the projection of an alphabet element:
put all its incidence in the abundant field, with no parent or marks.
This is only an enumeration of coordinates, not a realizability claim.
-/

theorem toProfileExec_surjective :
    Function.Surjective (toProfileExec (L := L)) := by
  intro p
  rcases p with ⟨t, ⟨q, hq⟩⟩
  have hsum : (∑ e : L.E, q e) ≤ L.Delta := by
    unfold LCS.Delta
    exact le_trans
      (Finset.le_sup (f := fun r : L.E → ℕ => ∑ e : L.E, r e) hq)
      (Finset.le_sup (f := fun u : L.T => (L.Q u).sup fun r => ∑ e : L.E, r e)
        (Finset.mem_univ t))
  have hcoord (e : L.E) : q e ≤ L.Delta := by
    apply le_trans _ hsum
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ e)
  let a : LocalLabel L :=
    ⟨t, fun _ => ⟨0, Nat.zero_lt_succ _⟩, fun _ => ⟨0, Nat.zero_lt_succ _⟩,
      fun e => ⟨q e, Nat.lt_succ_of_le (hcoord e)⟩, none, ∅⟩
  have ha : a.Valid := by
    change (fun e => (a.treeInc e).val + (a.rareInc e).val +
      (a.abundantInc e).val) ∈ L.Q a.atomType
    simpa [a] using hq
  refine ⟨⟨a, ha⟩, ?_⟩
  simp [toProfileExec, a]

def profiles : FiniteList L.Profile :=
  D.alphabet.mapSurj toProfileExec toProfileExec_surjective

def profileSize : ℕ := by
  letI : DecidableEq L.Profile := D.profileDecEq
  exact D.profiles.size

def profileIndex : Fin D.profileSize ≃ L.Profile := by
  letI : DecidableEq L.Profile := D.profileDecEq
  exact D.profiles.indexing

def indexProfileMap {n : ℕ} (e : Fin n ≃ L.Profile) :
    (L.Profile → ℕ) →+ (Fin n → ℕ) where
  toFun x j := x (e j)
  map_zero' := rfl
  map_add' _ _ := rfl

def computeSpectrumIndexed : SemilinearPresentation (Fin D.profileSize) :=
  D.computeSpectrum.map (LinearPresentation.map (indexProfileMap D.profileIndex))

theorem computeSpectrumIndexed_correct :
    denote D.computeSpectrumIndexed =
      {x | Trees.Grammar.unindexMap D.profileIndex x ∈ spectrum L} := by
  rw [computeSpectrumIndexed, denote_map, D.computeSpectrum_correct]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change Trees.Grammar.unindexMap D.profileIndex (indexProfileMap D.profileIndex y)
      ∈ spectrum L
    have he : Trees.Grammar.unindexMap D.profileIndex
        (indexProfileMap D.profileIndex y) = y := by
      funext p
      simp [Trees.Grammar.unindexMap, indexProfileMap]
    rw [he]
    exact hy
  · intro hx
    refine ⟨Trees.Grammar.unindexMap D.profileIndex x, hx, ?_⟩
    funext j
    simp [Trees.Grammar.unindexMap, indexProfileMap]

/-- Ordinary finite lists of integer vectors, in profileIndex order. -/
def exportSpectrum : List (List ℕ × List (List ℕ)) :=
  D.computeSpectrumIndexed.map (fun Q => (List.ofFn Q.base, Q.periods.map List.ofFn))

#print axioms validCheck_correct
#print axioms transitionCheck_correct
#print axioms compatibleCheck_correct
#print axioms acceptsCheck_correct
#print axioms productions
#print axioms computeAtRoot_correct
#print axioms computeAccepted_correct
#print axioms computeSpectrum_correct
#print axioms computeSpectrumIndexed_correct

end LCSLists

/-! End-to-end smoke test: one isolated vertex is the only connected
admissible graph for this input. Thus its sole histogram is [1]. -/

private def demoLCS : LCS where
  T := Unit
  E := Fin 0
  fT := inferInstance
  fE := inferInstance
  dT := inferInstance
  dE := inferInstance
  ends e := Fin.elim0 e
  Q _ := {fun e => Fin.elim0 e}
  supported := by
    intro t q hq e
    exact Fin.elim0 e

private def demoData : LCSLists demoLCS where
  types := ⟨[()], fun t => by cases t; simp⟩
  colors := FiniteList.fins 0

private def demoProfile : demoLCS.Profile :=
  ⟨(), ⟨fun e => Fin.elim0 e, by simp [demoLCS]⟩⟩

#eval demoData.configurations.values.map (fun C => demoData.validCheck C)
#eval demoData.configurations.values.map (fun C => (demoData.productions C).values.length)
#eval demoData.computeSpectrum.map (fun Q => Q.base demoProfile)
#eval demoData.computeSpectrum.all (fun Q =>
  Q.base demoProfile == 1 && Q.periods.all (fun v => v demoProfile == 0))
#eval demoData.exportSpectrum.map Prod.fst

end Effective
end Encoding
end ConnectedSpectra
