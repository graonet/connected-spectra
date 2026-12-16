import ConnectedSpectra.EffectiveBalances

/-!
Explicit finite enumeration for the certificate compiler. A complete list
contains executable data and a proof of coverage, without any use of
Classical.choose in the data. The downstream indexing equivalences are
constructed by a bounded search of a duplicate-free list.
-/

namespace ConnectedSpectra
namespace Arithmetic
namespace Effective

universe u v

/-- An executable enumeration; repetitions are allowed. -/
structure FiniteList (A : Type u) where
  values : List A
  complete : ∀ a : A, a ∈ values

namespace FiniteList

variable {A : Type u} {B : Type v}

def ofEquiv {n : ℕ} (e : Fin n ≃ A) : FiniteList A where
  values := List.ofFn e
  complete a := by
    rw [List.mem_ofFn]
    exact ⟨e.symm a, e.apply_symm_apply a⟩

def fins (n : ℕ) : FiniteList (Fin n) :=
  ofEquiv (Equiv.refl _)

def bools : FiniteList Bool where
  values := [false, true]
  complete b := by cases b <;> simp

def mapSurj (E : FiniteList A) (f : A → B) (hf : Function.Surjective f) :
    FiniteList B where
  values := E.values.map f
  complete b := by
    obtain ⟨a, rfl⟩ := hf b
    exact List.mem_map.mpr ⟨a, E.complete a, rfl⟩

def prod (E : FiniteList A) (F : FiniteList B) : FiniteList (A × B) where
  values := E.values.flatMap (fun a => F.values.map (fun b => (a, b)))
  complete p := by
    exact List.mem_flatMap.mpr ⟨p.1, E.complete p.1,
      List.mem_map.mpr ⟨p.2, F.complete p.2, by cases p; rfl⟩⟩

def options (E : FiniteList A) : FiniteList (Option A) where
  values := none :: E.values.map some
  complete a := by
    cases a with
    | none => simp
    | some a => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, E.complete a, rfl⟩)

def sigmas {B : A → Type v} (E : FiniteList A)
    (F : ∀ a, FiniteList (B a)) : FiniteList (Σ a, B a) where
  values := E.values.flatMap (fun a => (F a).values.map (fun b => ⟨a, b⟩))
  complete p := by
    exact List.mem_flatMap.mpr ⟨p.1, E.complete p.1,
      List.mem_map.mpr ⟨p.2, (F p.1).complete p.2, by cases p; rfl⟩⟩

/-- Executable finite universal quantification, even when the ambient
Fintype instance was originally defined noncomputably. -/
def decForall (E : FiniteList A) (p : A → Prop)
    (d : DecidablePred p) : Decidable (∀ a, p a) := by
  letI := d
  exact if h : E.values.all (fun a => decide (p a)) = true then
    isTrue (fun a => decide_eq_true_eq.mp (List.all_eq_true.mp h a (E.complete a)))
  else isFalse (fun hp => h (List.all_eq_true.mpr (fun a _ => decide_eq_true_eq.mpr (hp a))))

def funDecEq (E : FiniteList A) [DecidableEq B] : DecidableEq (A → B) :=
  fun f g => match E.decForall (fun a => f a = g a) (fun _ => inferInstance) with
    | isTrue h => isTrue (funext h)
    | isFalse h => isFalse (fun he => h (fun a => congrFun he a))

def decEqOfInjection [DecidableEq B] (f : A → B)
    (hf : Function.Injective f) : DecidableEq A :=
  fun a b => if h : f a = f b then isTrue (hf h)
    else isFalse (fun he => h (congrArg f he))

/-! Removing duplicates and locating a value, with no choice. -/

def uniqueList [DecidableEq A] : List A → List A
  | [] => []
  | a :: xs =>
    let ys := uniqueList xs
    if a ∈ ys then ys else a :: ys

theorem mem_uniqueList [DecidableEq A] (xs : List A) (a : A) :
    a ∈ uniqueList xs ↔ a ∈ xs := by
  induction xs generalizing a with
  | nil => simp [uniqueList]
  | cons b xs ih =>
    by_cases h : b ∈ uniqueList xs
    · have h' : b ∈ xs := (ih b).mp h
      rw [uniqueList, if_pos h, ih a, List.mem_cons]
      exact ⟨Or.inr, fun ha => ha.elim (fun he => he.symm ▸ h') id⟩
    · simp [uniqueList, h, ih]

theorem uniqueList_nodup [DecidableEq A] (xs : List A) :
    (uniqueList xs).Nodup := by
  induction xs with
  | nil => simp [uniqueList]
  | cons a xs ih =>
    by_cases h : a ∈ uniqueList xs <;> simp [uniqueList, h, ih]

def position [DecidableEq A] (a : A) :
    (xs : List A) → a ∈ xs → Fin xs.length
  | [], h => False.elim (by simp at h)
  | b :: xs, h =>
    if he : a = b then ⟨0, by simp⟩
    else (position a xs ((List.mem_cons.mp h).resolve_left he)).succ

theorem get_position [DecidableEq A] (a : A) (xs : List A) (ha : a ∈ xs) :
    xs.get (position a xs ha) = a := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    by_cases h : a = b
    · subst b
      simp [position]
    · have ht : a ∈ xs := (List.mem_cons.mp ha).resolve_left h
      simpa [position, h] using ih ht

theorem get_injective_of_nodup (xs : List A) (h : xs.Nodup) :
    Function.Injective xs.get := by
  induction xs with
  | nil =>
    intro i
    exact Fin.elim0 i
  | cons a xs ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp h
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro _
        rfl
      · intro he
        have he' : a = xs.get j := by simpa using he
        apply False.elim
        apply ha
        rw [he']
        exact List.get_mem xs j.val j.isLt
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro he
        have he' : xs.get i = a := by simpa using he
        apply False.elim
        apply ha
        rw [← he']
        exact List.get_mem xs i.val i.isLt
      · intro he
        have he' : xs.get i = xs.get j := by simpa using he
        exact congrArg Fin.succ (ih hn he')

def size [DecidableEq A] (E : FiniteList A) : ℕ :=
  (uniqueList E.values).length

def indexing [DecidableEq A] (E : FiniteList A) : Fin E.size ≃ A where
  toFun i := (uniqueList E.values).get i
  invFun a := position a (uniqueList E.values) ((mem_uniqueList _ _).mpr (E.complete a))
  left_inv i := by
    apply get_injective_of_nodup _ (uniqueList_nodup _)
    exact get_position _ _ _
  right_inv a := get_position _ _ _

/-- A computable Fintype when needed for finite decisions. -/
def asFintype [DecidableEq A] (E : FiniteList A) : Fintype A where
  elems := E.values.toFinset
  complete a := by simpa using E.complete a

/-! All subsets, dependent subtypes and finite functions. -/

def finsets [DecidableEq A] (E : FiniteList A) : FiniteList (Finset A) where
  values := (subsetLists E.values).map List.toFinset
  complete S := by
    let xs := E.values.filter (fun a => decide (a ∈ S))
    have hs : xs.toFinset = S := by
      ext a
      simp [xs, E.complete a]
    exact List.mem_map.mpr ⟨xs, filter_mem_subsetLists _ _, hs⟩

def filterSubtype (p : A → Prop) [DecidablePred p] :
    List A → List {a // p a}
  | [] => []
  | a :: xs => if h : p a then ⟨a, h⟩ :: filterSubtype p xs else filterSubtype p xs

theorem mem_filterSubtype (p : A → Prop) [DecidablePred p]
    (xs : List A) (a : {a // p a}) :
    a ∈ filterSubtype p xs ↔ a.val ∈ xs := by
  induction xs with
  | nil => simp [filterSubtype]
  | cons b xs ih =>
    by_cases h : p b
    · simp [filterSubtype, h, ih, Subtype.ext_iff]
    · have hne : a.val ≠ b := by
        intro he
        exact h (he ▸ a.property)
      simp [filterSubtype, h, ih, hne]

def subtypes (E : FiniteList A) (p : A → Prop) [DecidablePred p] :
    FiniteList {a // p a} where
  values := filterSubtype p E.values
  complete a := (mem_filterSubtype p _ a).mpr (E.complete a.val)

def tupleList (xs : List B) : (n : ℕ) → List (Fin n → B)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => xs.flatMap (fun b => (tupleList xs n).map (fun v => Fin.cases b v))

theorem mem_tupleList (xs : List B) {n : ℕ} (v : Fin n → B) :
    v ∈ tupleList xs n ↔ ∀ i, v i ∈ xs := by
  induction n with
  | zero =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      have h : (fun i : Fin 0 => (Fin.elim0 i : B)) = v := by
        funext i
        exact Fin.elim0 i
      simp [tupleList, h]
  | succ n ih =>
    rw [tupleList, List.mem_flatMap]
    constructor
    · rintro ⟨b, hb, hm⟩
      obtain ⟨w, hw, he⟩ := List.mem_map.mp hm
      rw [← he]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hb
      · simpa using (ih w).mp hw j
    · intro h
      refine ⟨v 0, h 0, List.mem_map.mpr
        ⟨fun i => v i.succ, (ih _).mpr (fun i => h i.succ), ?_⟩⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp

def tuples (F : FiniteList B) (n : ℕ) : FiniteList (Fin n → B) where
  values := tupleList F.values n
  complete v := (mem_tupleList _ _).mpr (fun i => F.complete (v i))

def functions [DecidableEq A] (E : FiniteList A) (F : FiniteList B) :
    FiniteList (A → B) :=
  (F.tuples E.size).mapSurj
    (fun v a => v (E.indexing.symm a)) (by
      intro f
      refine ⟨fun j => f (E.indexing j), ?_⟩
      funext a
      simp)

#print axioms get_position
#print axioms get_injective_of_nodup
#print axioms indexing
#print axioms mem_filterSubtype
#print axioms mem_tupleList
#print axioms functions

-- Three explicitly indexed, duplicate-free values.
private def demoList : FiniteList (Fin 3) where
  values := [2, 0, 1, 0]
  complete a := by fin_cases a <;> decide

#eval List.ofFn demoList.indexing
#eval (demoList.indexing.symm 0).val
#eval ((fins 2).functions bools).values.map (fun f => List.ofFn f)

end FiniteList
end Effective
end Arithmetic

namespace Encoding
namespace Effective

open scoped BigOperators
open Arithmetic.Effective

/-- The finite input encoding: the only additional data are explicit lists
of the atom types and edge colours. L already stores the local constraints.
No alphabet, production, rare configuration, or degree bound is supplied. -/
structure LCSLists (L : LCS) where
  types : FiniteList L.T
  colors : FiniteList L.E

variable {L : LCS}

/-- The degree calculation of Basic.lean, copied with its executable body. -/
def deltaExec (L : LCS) : ℕ :=
  Finset.sup Finset.univ fun t : L.T =>
    (L.Q t).sup fun q => ∑ e : L.E, q e

theorem deltaExec_eq (L : LCS) : deltaExec L = L.Delta := rfl

def thresholdExec (L : LCS) : ℕ :=
  if deltaExec L ≤ 1 then 1 else 2 * deltaExec L * (deltaExec L - 1) + 1

theorem thresholdExec_eq (L : LCS) :
    thresholdExec L = TGraph.switchThreshold L.Delta := rfl

/-- Transport a computed finite bound into the existing dependent types. -/
def degreeIndices (L : LCS) : FiniteList (Fin (L.Delta + 1)) :=
  ((FiniteList.fins (deltaExec L + 1))).mapSurj
    (finCongr (congrArg (fun n => n + 1) (deltaExec_eq L)))
    (finCongr (congrArg (fun n => n + 1) (deltaExec_eq L))).surjective

def slotIndices (L : LCS) : FiniteList (Fin (TGraph.switchThreshold L.Delta)) :=
  (FiniteList.fins (thresholdExec L)).mapSurj
    (finCongr (thresholdExec_eq L)) (finCongr (thresholdExec_eq L)).surjective

namespace LCSLists

variable (D : LCSLists L)

def slots : FiniteList (L.E × Fin (TGraph.switchThreshold L.Delta)) :=
  D.colors.prod (slotIndices L)

def marks : FiniteList (Mark L) :=
  D.colors.prod ((slotIndices L).prod FiniteList.bools)

def incidenceCodes : FiniteList (L.E → Fin (L.Delta + 1)) :=
  D.colors.functions (degreeIndices L)

abbrev LabelCode (L : LCS) :=
  L.T × (L.E → Fin (L.Delta + 1)) ×
    (L.E → Fin (L.Delta + 1)) × (L.E → Fin (L.Delta + 1)) ×
    Option L.E × Finset (Mark L)

def encodeLabel (a : LocalLabel L) : LabelCode L :=
  (a.atomType, a.treeInc, a.rareInc, a.abundantInc, a.parentColor, a.marks)

def decodeLabel (q : LabelCode L) : LocalLabel L :=
  ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2⟩

theorem encodeLabel_injective : Function.Injective (encodeLabel (L := L)) := by
  intro a b h
  have he := congrArg (decodeLabel (L := L)) h
  cases a
  cases b
  exact he

theorem decodeLabel_surjective : Function.Surjective (decodeLabel (L := L)) := by
  intro a
  exact ⟨encodeLabel a, by cases a; rfl⟩

def labelCodes : FiniteList (LabelCode L) :=
  D.types.prod (D.incidenceCodes.prod (D.incidenceCodes.prod
    (D.incidenceCodes.prod (D.colors.options.prod D.marks.finsets))))

def localLabels : FiniteList (LocalLabel L) :=
  D.labelCodes.mapSurj decodeLabel decodeLabel_surjective

def localLabelDecEq (D : LCSLists L) : DecidableEq (LocalLabel L) := by
  letI : DecidableEq (L.E → Fin (L.Delta + 1)) := D.colors.funDecEq
  intro a b
  exact if h : a.atomType = b.atomType ∧ a.treeInc = b.treeInc ∧
      a.rareInc = b.rareInc ∧ a.abundantInc = b.abundantInc ∧
      a.parentColor = b.parentColor ∧ a.marks = b.marks then
    isTrue (by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply encodeLabel_injective
      simp only [encodeLabel, h1, h2, h3, h4, h5, h6])
  else isFalse (fun he => h (by
    subst b
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))

/-- Validity of a local label only requires membership in the finite
constraint set stored by the input. -/
def labelValidDec (a : LocalLabel L) : Decidable a.Valid := by
  letI : DecidableEq (L.E → ℕ) := D.colors.funDecEq
  change (Decidable ((fun e =>
    (a.treeInc e).val + (a.rareInc e).val + (a.abundantInc e).val) ∈ L.Q a.atomType))
  infer_instance

def alphabet : FiniteList (LocalLabel.Alphabet L) := by
  letI : DecidablePred (LocalLabel.Valid (L := L)) := D.labelValidDec
  exact D.localLabels.subtypes LocalLabel.Valid

def alphabetDecEq (D : LCSLists L) : DecidableEq (LocalLabel.Alphabet L) := by
  letI : DecidableEq (LocalLabel L) := D.localLabelDecEq
  change DecidableEq {a : LocalLabel L // a.Valid}
  infer_instance

def states : FiniteList (TreeState L) :=
  D.alphabet.prod D.marks.finsets

def stateDecEq (D : LCSLists L) : DecidableEq (TreeState L) := by
  letI : DecidableEq (LocalLabel.Alphabet L) := D.alphabetDecEq
  change DecidableEq (LocalLabel.Alphabet L × Finset (Mark L))
  infer_instance

def configurations : FiniteList (RareConfig L) :=
  D.slots.finsets.prod ((D.marks.functions D.marks).prod (D.marks.functions D.types))

def childCodes : FiniteList (ChildCode L) :=
  (degreeIndices L).sigmas (fun i => D.states.tuples i.val)

def childCodeDecEq (D : LCSLists L) : DecidableEq (ChildCode L) := by
  letI : DecidableEq (TreeState L) := D.stateDecEq
  letI : ∀ i : Fin (L.Delta + 1), DecidableEq (Fin i.val → TreeState L) :=
    fun i => (FiniteList.fins i.val).funDecEq
  change DecidableEq (Σ i : Fin (L.Delta + 1), Fin i.val → TreeState L)
  infer_instance

def profileDecEq : DecidableEq L.Profile := by
  letI : DecidableEq (L.E → ℕ) := D.colors.funDecEq
  letI : ∀ t : L.T, DecidableEq {q : L.E → ℕ // q ∈ L.Q t} :=
    fun _ => inferInstance
  change DecidableEq (Σ t : L.T, {q : L.E → ℕ // q ∈ L.Q t})
  infer_instance

def balanceIndices : FiniteList (BalanceIndex L) :=
  D.colors.prod (D.types.prod (D.types.prod FiniteList.bools))

/-- The rows and the alphabet indexing needed by EffectiveBalances. -/
def alphabetSize (D : LCSLists L) : ℕ := by
  letI : DecidableEq (LocalLabel.Alphabet L) := D.alphabetDecEq
  exact D.alphabet.size

def alphabetIndex : Fin D.alphabetSize ≃ LocalLabel.Alphabet L := by
  letI : DecidableEq (LocalLabel.Alphabet L) := D.alphabetDecEq
  exact D.alphabet.indexing

def colorIndex : Fin D.colors.size ≃ L.E := D.colors.indexing

#print axioms deltaExec_eq
#print axioms thresholdExec_eq
#print axioms alphabet
#print axioms states
#print axioms configurations
#print axioms childCodes
#print axioms alphabetIndex

end LCSLists

-- End-to-end enumeration smoke test: one atom type, no colours,
-- one allowed (zero-dimensional) incidence profile.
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

#eval (deltaExec demoLCS, thresholdExec demoLCS)
#eval (demoData.alphabet.values.length, demoData.states.values.length,
  demoData.configurations.values.length, demoData.childCodes.values.length,
  demoData.balanceIndices.values.length, demoData.alphabetSize)

end Effective
end Encoding
end ConnectedSpectra
