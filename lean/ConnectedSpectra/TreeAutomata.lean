import ConnectedSpectra.Semilinear

namespace ConnectedSpectra
namespace Trees

/-- A production records a parent state, an ordered list of child states,
    and the emitted label. The finite type P indexes the available productions. -/
structure Grammar (Q A P : Type*) where
  lhs : P → Q
  rhs : P → List Q
  label : P → A

namespace Grammar

variable {Q A P : Type*} (G : Grammar Q A P)

/-- Finite derivations, represented by a forest and a single production node.
    The index records the ordered list of root states. -/
inductive Derivation : List Q → Type _ where
  | nil : Derivation []
  | cons (p : P) (children : Derivation (G.rhs p))
      {qs : List Q} (rest : Derivation qs) : Derivation (G.lhs p :: qs)

/-- Preorder list of all production occurrences. -/
def productions {qs : List Q} : G.Derivation qs → List P
  | .nil => []
  | .cons p children rest => p :: (productions children ++ productions rest)

/-- Preorder list of emitted labels. -/
def labels {qs : List Q} (d : G.Derivation qs) : List A :=
  (G.productions d).map G.label

@[simp] theorem productions_nil : G.productions (.nil) = [] := rfl

@[simp] theorem productions_cons (p : P) {qs : List Q}
    (children : G.Derivation (G.rhs p)) (rest : G.Derivation qs) :
    G.productions (.cons p children rest) =
      p :: (G.productions children ++ G.productions rest) := rfl

@[simp] theorem labels_nil : G.labels (.nil) = [] := rfl

@[simp] theorem labels_cons (p : P) {qs : List Q}
    (children : G.Derivation (G.rhs p)) (rest : G.Derivation qs) :
    G.labels (.cons p children rest) =
      G.label p :: (G.labels children ++ G.labels rest) := by
  simp [labels]

/-- A derivation from a single start state. -/
abbrev Tree (q : Q) := G.Derivation [q]

/-- Multiplicity of each production in a derivation. -/
def productionHistogram [DecidableEq P] {qs : List Q}
    (d : G.Derivation qs) : P → ℕ := fun p => (G.productions d).count p

/-- Multiplicity of each emitted label. -/
def labelHistogram [DecidableEq A] {qs : List Q}
    (d : G.Derivation qs) : A → ℕ := fun a => (G.labels d).count a

#print axioms productions_nil
#print axioms productions_cons
#print axioms labels_nil
#print axioms labels_cons

/-- Number of production nodes with parent state q. -/
def parentCount [DecidableEq Q] (ps : List P) (q : Q) : ℕ :=
  (ps.map G.lhs).count q

/-- Number of child slots requiring state q. -/
def childCount [DecidableEq Q] (ps : List P) (q : Q) : ℕ :=
  (ps.map fun p => (G.rhs p).count q).sum

/-- Every node is either a root or occupies exactly one child slot. -/
theorem forest_balance [DecidableEq Q] {qs : List Q}
    (d : G.Derivation qs) (q : Q) :
    G.parentCount (G.productions d) q =
      qs.count q + G.childCount (G.productions d) q := by
  induction d with
  | nil => simp [parentCount, childCount]
  | cons p children rest ihc ihr =>
    simp only [parentCount, childCount, productions_cons, List.map_cons,
      List.map_append, List.count_cons, List.count_append, List.sum_cons,
      List.sum_append] at *
    omega

/-- Balance for a single rooted derivation. -/
theorem tree_balance [DecidableEq Q] {s : Q} (d : G.Tree s) (q : Q) :
    G.parentCount (G.productions d) q =
      ([s] : List Q).count q + G.childCount (G.productions d) q :=
  G.forest_balance d q

#print axioms forest_balance
#print axioms tree_balance

/-- Reachability using only productions in the supplied support. -/
inductive Reach (ps : List P) : Q → Q → Prop where
  | refl (q : Q) : Reach ps q q
  | step {a b : Q} (p : P) (hp : p ∈ ps)
      (hb : b ∈ G.rhs p) (h : Reach ps a (G.lhs p)) : Reach ps a b

theorem reach_mono {ps ts : List P} (hsub : ∀ p ∈ ps, p ∈ ts)
    {a b : Q} (h : G.Reach ps a b) : G.Reach ts a b := by
  induction h with
  | refl => exact Reach.refl _
  | step p hp hb h ih => exact Reach.step p (hsub p hp) hb ih

theorem reach_trans {ps : List P} {a b c : Q}
    (hab : G.Reach ps a b) (hbc : G.Reach ps b c) : G.Reach ps a c := by
  induction hbc with
  | refl => exact hab
  | step p hp hb h ih => exact Reach.step p hp hb ih

/-- Each production occurrence is reachable from some root of its forest. -/
theorem forest_accessible {qs : List Q} (d : G.Derivation qs)
    (p : P) (hp : p ∈ G.productions d) :
    ∃ q ∈ qs, G.Reach (G.productions d) q (G.lhs p) := by
  induction d with
  | nil => simp at hp
  | cons r children rest ihc ihr =>
    simp only [productions_cons, List.mem_cons, List.mem_append] at hp ⊢
    rcases hp with heq | hc | hr
    · subst p
      exact ⟨G.lhs r, Or.inl rfl, Reach.refl _⟩
    · obtain ⟨q, hq, hreach⟩ := ihc hc
      have hm := G.reach_mono (ts := r :: (G.productions children ++ G.productions rest))
        (ps := G.productions children) (fun t ht => List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl ht))) hreach
      have hstep : G.Reach (r :: (G.productions children ++ G.productions rest)) (G.lhs r) q :=
        Reach.step r (by simp) hq (Reach.refl _)
      exact ⟨G.lhs r, Or.inl rfl, G.reach_trans hstep hm⟩
    · obtain ⟨q, hq, hreach⟩ := ihr hr
      exact ⟨q, Or.inr hq, G.reach_mono
        (fun t ht => List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr ht))) hreach⟩

theorem tree_accessible {s : Q} (d : G.Tree s) (p : P)
    (hp : p ∈ G.productions d) : G.Reach (G.productions d) s (G.lhs p) := by
  obtain ⟨q, hq, hr⟩ := G.forest_accessible d p hp
  have heq : q = s := by simpa using hq
  subst q
  exact hr

#print axioms reach_mono
#print axioms reach_trans
#print axioms forest_accessible
#print axioms tree_accessible

end Grammar
end Trees
end ConnectedSpectra
