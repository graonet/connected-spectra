import ConnectedSpectra.Certificate
import ConnectedSpectra.TreeAutomata

namespace ConnectedSpectra
namespace Encoding
open scoped BigOperators
noncomputable section

/-- Potential rare-edge endpoints, indexed by color, edge slot and side. -/
abbrev Mark (L : LCS) := L.E × Fin (TGraph.switchThreshold L.Delta) × Bool

/-- Bounded local data. The profile constraint is imposed separately. -/
structure LocalLabel (L : LCS) where
  atomType : L.T
  treeInc : L.E → Fin (L.Delta + 1)
  rareInc : L.E → Fin (L.Delta + 1)
  abundantInc : L.E → Fin (L.Delta + 1)
  parentColor : Option L.E
  marks : Finset (Mark L)

/-- Use classical decidable equality for the finite product encoding. -/
noncomputable instance (L : LCS) : Fintype (LocalLabel L) := by
  classical
  let f : LocalLabel L →
      L.T × (L.E → Fin (L.Delta + 1)) ×
      (L.E → Fin (L.Delta + 1)) × (L.E → Fin (L.Delta + 1)) ×
      Option L.E × Finset (Mark L) :=
    fun a => (a.atomType, a.treeInc, a.rareInc, a.abundantInc,
      a.parentColor, a.marks)
  exact Fintype.ofInjective f (by
    intro a b h
    cases a
    cases b
    simp [f] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    subst_vars
    rfl)

namespace LocalLabel
variable {L : LCS}

def total (a : LocalLabel L) (e : L.E) : ℕ :=
  (a.treeInc e).val + (a.rareInc e).val + (a.abundantInc e).val

def Valid (a : LocalLabel L) : Prop := a.total ∈ L.Q a.atomType

/-- The actual alphabet is a finite subtype of the bounded local data. -/
abbrev Alphabet (L : LCS) := {a : LocalLabel L // a.Valid}

noncomputable instance (L : LCS) : Fintype (Alphabet L) := by
  classical
  unfold Alphabet
  infer_instance

def toProfile (a : Alphabet L) : L.Profile :=
  ⟨a.val.atomType, ⟨a.val.total, a.property⟩⟩

 theorem total_le_Delta (a : Alphabet L) :
    (∑ e : L.E, a.val.total e) ≤ L.Delta := by
  classical
  unfold LCS.Delta
  exact le_trans (Finset.le_sup (f := fun q : L.E → ℕ => ∑ e : L.E, q e) a.property)
    (Finset.le_sup (f := fun t : L.T => (L.Q t).sup fun q => ∑ e : L.E, q e)
      (Finset.mem_univ a.val.atomType))

#print axioms total_le_Delta

/-- Rare incidences are exactly the number of marks of each color. -/
def MarksMatch (a : LocalLabel L) : Prop :=
  ∀ e : L.E, (a.rareInc e).val = (a.marks.filter fun m => m.1 = e).card

end LocalLabel

section RareMarks
variable {L : LCS} {V : Type*}

/-- The selected rare slots have two distinct owners. Unselected slots
    carry no marks. Each selected endpoint has exactly one owner. -/
def UniqueOwners (labels : V → LocalLabel L)
    (active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop)
    (owner : Mark L → V) : Prop :=
  ∀ (v : V) (m : Mark L),
    m ∈ (labels v).marks ↔ active m.1 m.2.1 ∧ owner m = v

/-- Reconstructed unordered endpoints of a rare slot. -/
def rarePair (owner : Mark L → V) (e : L.E)
    (i : Fin (TGraph.switchThreshold L.Delta)) : Sym2 V :=
  s(owner (e, i, false), owner (e, i, true))

/-- Global constraints on selected slots, including cross-color simplicity. -/
def RareValid (labels : V → LocalLabel L)
    (active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop)
    (owner : Mark L → V) : Prop :=
  UniqueOwners labels active owner ∧
  (∀ e i, active e i → owner (e, i, false) ≠ owner (e, i, true)) ∧
  (∀ e i, active e i →
    Sym2.map (fun v => (labels v).atomType) (rarePair owner e i) = L.ends e) ∧
  (∀ e i f j, active e i → active f j →
    rarePair owner e i = rarePair owner f j → e = f ∧ i = j) ∧
  (∀ v, (labels v).MarksMatch)

theorem mark_unique {labels : V → LocalLabel L} {active owner}
    (h : UniqueOwners labels active owner) {m : Mark L} {v w : V}
    (hv : m ∈ (labels v).marks) (hw : m ∈ (labels w).marks) : v = w :=
  ((h v m).mp hv).2.symm.trans ((h w m).mp hw).2

theorem mark_exists {labels : V → LocalLabel L} {active owner}
    (h : UniqueOwners labels active owner) (m : Mark L)
    (hm : active m.1 m.2.1) : m ∈ (labels (owner m)).marks :=
  (h (owner m) m).mpr ⟨hm, rfl⟩

#print axioms mark_unique
#print axioms mark_exists

/-- Finite set of selected color/slot pairs. -/
noncomputable def activeSlots (active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop) :
    Finset (L.E × Fin (TGraph.switchThreshold L.Delta)) := by
  classical
  exact Finset.univ.filter fun k => active k.1 k.2

@[simp] theorem mem_activeSlots {active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop}
    (k : L.E × Fin (TGraph.switchThreshold L.Delta)) :
    k ∈ activeSlots active ↔ active k.1 k.2 := by
  classical
  simp [activeSlots]

/-- The selected slots for a single color. -/
noncomputable def colorSlots (active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop)
    (e : L.E) : Finset (Fin (TGraph.switchThreshold L.Delta)) := by
  classical
  exact Finset.univ.filter (active e)

/-- Strict rarity is an additional constraint, not a consequence of the alphabet. -/
def RareSmall (active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop) : Prop :=
  ∀ e, (colorSlots active e).card < TGraph.switchThreshold L.Delta

private theorem mem_colorSlots_local
    (active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop)
    (e : L.E) (i : Fin (TGraph.switchThreshold L.Delta))
    (hi : i ∈ colorSlots active e) : active e i := by
  classical
  unfold colorSlots at hi
  exact (Finset.mem_filter.mp hi).2

theorem colorSlots_card_le (active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop)
    (e : L.E) : (colorSlots active e).card ≤ TGraph.switchThreshold L.Delta := by
  classical
  simpa using (Finset.card_le_univ (colorSlots active e))

/-- The reconstructed pairs are injective on active slots, across all colors. -/
theorem rarePair_injOn {labels : V → LocalLabel L} {active owner}
    (h : RareValid labels active owner) :
    Set.InjOn (fun k : L.E × Fin (TGraph.switchThreshold L.Delta) =>
      rarePair owner k.1 k.2) {k | active k.1 k.2} := by
  intro k hk j hj heq
  obtain ⟨he, hi⟩ := h.2.2.2.1 k.1 k.2 j.1 j.2 hk hj heq
  exact Prod.ext he hi

/-- Each selected slot has distinct endpoints. -/
theorem rare_endpoints_ne {labels : V → LocalLabel L} {active owner}
    (h : RareValid labels active owner) {e i} (hi : active e i) :
    owner (e, i, false) ≠ owner (e, i, true) := h.2.1 e i hi

/-- Each selected slot has the prescribed endpoint types. -/
theorem rare_pair_legal {labels : V → LocalLabel L} {active owner}
    (h : RareValid labels active owner) {e i} (hi : active e i) :
    Sym2.map (fun v => (labels v).atomType) (rarePair owner e i) = L.ends e :=
  h.2.2.1 e i hi

/-- Tree pairs must avoid every selected rare pair, regardless of color. -/
def RareTreeDisjoint (active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop)
    (owner : Mark L → V) (tree : Multiset (L.E × Sym2 V)) : Prop :=
  ∀ p ∈ tree, ∀ e i, active e i → p.2 ≠ rarePair owner e i

#print axioms mem_activeSlots
#print axioms colorSlots_card_le
#print axioms rarePair_injOn
#print axioms rare_endpoints_ne
#print axioms rare_pair_legal

/-- Reconstruct the rare multiset, retaining the color of each slot. -/
def rareEdges (active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop)
    (owner : Mark L → V) : Multiset (L.E × Sym2 V) :=
  (activeSlots active).val.map fun k => (k.1, rarePair owner k.1 k.2)

theorem mem_rareEdges {active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop}
    {owner : Mark L → V} {p : L.E × Sym2 V} :
    p ∈ rareEdges active owner ↔
      ∃ e i, active e i ∧ (e, rarePair owner e i) = p := by
  classical
  unfold rareEdges
  constructor
  · intro hp
    obtain ⟨k, hk, heq⟩ := Multiset.mem_map.mp hp
    exact ⟨k.1, k.2, (mem_activeSlots k).mp (show k ∈ activeSlots active from hk), heq⟩
  · rintro ⟨e, i, hi, rfl⟩
    exact Multiset.mem_map.mpr ⟨(e, i),
      (show (e, i) ∈ (activeSlots active).val from (mem_activeSlots (e, i)).mpr hi), rfl⟩

theorem rareEdges_card (active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop)
    (owner : Mark L → V) :
    (rareEdges active owner).card = (activeSlots active).card := by
  unfold rareEdges
  rw [Multiset.card_map]
  rfl

theorem rareEdges_legal {labels : V → LocalLabel L} {active owner}
    (h : RareValid labels active owner) :
    ∀ p ∈ rareEdges active owner,
      Sym2.map (fun v => (labels v).atomType) p.2 = L.ends p.1 := by
  intro p hp
  obtain ⟨e, i, hi, rfl⟩ := mem_rareEdges.mp hp
  exact rare_pair_legal h hi

theorem rareEdges_tree_disjoint {active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop}
    {owner : Mark L → V} {tree : Multiset (L.E × Sym2 V)}
    (h : RareTreeDisjoint active owner tree) :
    ∀ p ∈ tree, ∀ q ∈ rareEdges active owner, p.2 ≠ q.2 := by
  intro p hp q hq
  obtain ⟨e, i, hi, rfl⟩ := mem_rareEdges.mp hq
  exact h p hp e i hi

#print axioms mem_rareEdges
#print axioms rareEdges_card
#print axioms rareEdges_legal
#print axioms rareEdges_tree_disjoint

/-- Reconstructed rare edges have no loops. -/
theorem rareEdges_noDiag {labels : V → LocalLabel L} {active owner}
    (h : RareValid labels active owner) :
    ∀ p ∈ rareEdges active owner, ¬ p.2.IsDiag := by
  intro p hp
  obtain ⟨e, i, hi, rfl⟩ := mem_rareEdges.mp hp
  simpa [rarePair] using rare_endpoints_ne h hi

/-- Mapping an injective-on-support function preserves absence of duplicates. -/
private theorem nodup_map_on {X Y : Type*} (f : X → Y) (m : Multiset X)
    (hn : m.Nodup) (hi : ∀ x ∈ m, ∀ y ∈ m, f x = f y → x = y) :
    (m.map f).Nodup := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.nodup_cons] at hn
    rw [Multiset.map_cons, Multiset.nodup_cons]
    constructor
    · intro hm
      obtain ⟨b, hb, heq⟩ := Multiset.mem_map.mp hm
      have hab := hi b (Multiset.mem_cons_of_mem hb) a
        (Multiset.mem_cons_self _ _) heq
      exact hn.1 (hab ▸ hb)
    · exact ih hn.2 (fun x hx y hy => hi x
        (Multiset.mem_cons_of_mem hx) y (Multiset.mem_cons_of_mem hy))

/-- Simplicity is across all colors, not merely within each color. -/
theorem rareEdges_pairs_nodup {labels : V → LocalLabel L} {active owner}
    (h : RareValid labels active owner) :
    ((rareEdges active owner).map Prod.snd).Nodup := by
  unfold rareEdges
  rw [Multiset.map_map]
  apply nodup_map_on
  · exact (activeSlots active).nodup
  · intro x hx y hy heq
    exact rarePair_injOn h
      ((mem_activeSlots x).mp (show x ∈ activeSlots active from hx))
      ((mem_activeSlots y).mp (show y ∈ activeSlots active from hy)) heq

#print axioms rareEdges_noDiag
#print axioms rareEdges_pairs_nodup

/-- Filtering reconstructed edges by color is the same as filtering slots. -/
private theorem filter_map_color {X Y : Type*} [DecidableEq X]
    (f : X → Y) (m : Multiset X) (c : X → L.E) (d : Y → L.E)
    (hc : ∀ x, d (f x) = c x) (e : L.E) :
    (m.map f).filter (fun y => d y = e) =
      (m.filter (fun x => c x = e)).map f := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    by_cases ha : c a = e
    · simp [Multiset.map_cons, hc, ha, ih]
    · simp [Multiset.map_cons, hc, ha, ih]

/-- The selected slots of color e are in bijection with their slot indices. -/
theorem activeSlots_color_card
    (active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop)
    (e : L.E) :
    ((activeSlots active).filter fun k => k.1 = e).card =
      (colorSlots active e).card := by
  classical
  apply Finset.card_bij (fun k _ => k.2)
  · intro k hk
    have h := Finset.mem_filter.mp hk
    have ha := (mem_activeSlots k).mp h.1
    unfold colorSlots
    rw [h.2] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  · intro k hk j hj heq
    exact Prod.ext ((Finset.mem_filter.mp hk).2.trans
      (Finset.mem_filter.mp hj).2.symm) heq
  · intro i hi
    unfold colorSlots at hi
    have ha : active e i := (Finset.mem_filter.mp hi).2
    exact ⟨(e, i), Finset.mem_filter.mpr
      ⟨(mem_activeSlots (e, i)).mpr ha, rfl⟩, rfl⟩

/-- Exact number of reconstructed rare edges of each color. -/
theorem rareEdges_color_card
    (active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop)
    (owner : Mark L → V) (e : L.E) :
    ((rareEdges active owner).filter fun p => p.1 = e).card =
      (colorSlots active e).card := by
  classical
  unfold rareEdges
  rw [filter_map_color (fun k => (k.1, rarePair owner k.1 k.2))
    _ Prod.fst Prod.fst (fun _ => rfl) e, Multiset.card_map]
  exact activeSlots_color_card active e

/-- The reconstructed multiset satisfies the strict rarity bound. -/
theorem rareEdges_color_small {active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop}
    (h : RareSmall active) (owner : Mark L → V) (e : L.E) :
    ((rareEdges active owner).filter fun p => p.1 = e).card <
      TGraph.switchThreshold L.Delta := by
  rw [rareEdges_color_card]
  exact h e

#print axioms activeSlots_color_card
#print axioms rareEdges_color_card
#print axioms rareEdges_color_small

/-- The incidence contribution of one rare slot is the sum of its two
    endpoint indicators, including the case of coincident endpoints. -/
theorem rarePair_smult [DecidableEq V] (owner : Mark L → V)
    (e : L.E) (i : Fin (TGraph.switchThreshold L.Delta)) (v : V) :
    smult v (rarePair owner e i) =
      (if owner (e, i, false) = v then 1 else 0) +
      (if owner (e, i, true) = v then 1 else 0) := by
  rfl

/-- On an active slot, each endpoint indicator is exactly its mark indicator. -/
theorem rarePair_smult_marks [DecidableEq V]
    {labels : V → LocalLabel L} {active owner}
    (h : RareValid labels active owner) {e i} (hi : active e i) (v : V) :
    smult v (rarePair owner e i) =
      (if (e, i, false) ∈ (labels v).marks then 1 else 0) +
      (if (e, i, true) ∈ (labels v).marks then 1 else 0) := by
  classical
  rw [rarePair_smult]
  have hf : (e, i, false) ∈ (labels v).marks ↔
      owner (e, i, false) = v := by
    exact (h.1 v (e, i, false)).trans (and_iff_right hi)
  have ht : (e, i, true) ∈ (labels v).marks ↔
      owner (e, i, true) = v := by
    exact (h.1 v (e, i, true)).trans (and_iff_right hi)
  by_cases hfalse : owner (e, i, false) = v <;>
    by_cases htrue : owner (e, i, true) = v <;>
    simp only [hf, ht, hfalse, htrue, if_true, if_false]

/-- Every mark of a vertex belongs to an active slot. -/
theorem mark_activeSlot {labels : V → LocalLabel L} {active owner}
    (h : RareValid labels active owner) {v : V} {m : Mark L}
    (hm : m ∈ (labels v).marks) :
    (m.1, m.2.1) ∈ activeSlots active :=
  (mem_activeSlots _).mpr ((h.1 v m).mp hm).1

#print axioms rarePair_smult
#print axioms rarePair_smult_marks
#print axioms mark_activeSlot

/-- The incidence sum over reconstructed edges is the sum over active slots. -/
theorem rareEdges_inc_sum [DecidableEq V]
    (labels : V → LocalLabel L) (active : L.E → Fin (TGraph.switchThreshold L.Delta) → Prop)
    (owner : Mark L → V) (e : L.E) (v : V) :
    (mk' (fun w => (labels w).atomType) (rareEdges active owner)).inc e v =
      ∑ k ∈ (activeSlots active).filter (fun k => k.1 = e),
        smult v (rarePair owner k.1 k.2) := by
  classical
  unfold TGraph.inc rareEdges
  change (Multiset.map (fun p => smult v p.2)
    (Multiset.filter (fun p => p.1 = e)
      (Multiset.map (fun k => (k.1, rarePair owner k.1 k.2))
        (activeSlots active).val))).sum = _
  rw [filter_map_color (fun k => (k.1, rarePair owner k.1 k.2))
    _ Prod.fst Prod.fst (fun _ => rfl) e, Multiset.map_map]
  rfl

/-- Aggregate the two endpoint indicators over the active slots of a color. -/
theorem rareEdges_inc_marks [DecidableEq V]
    {labels : V → LocalLabel L} {active owner}
    (h : RareValid labels active owner) (e : L.E) (v : V) :
    (mk' (fun w => (labels w).atomType) (rareEdges active owner)).inc e v =
      ∑ k ∈ (activeSlots active).filter (fun k => k.1 = e),
        ((if (k.1, k.2, false) ∈ (labels v).marks then 1 else 0) +
         (if (k.1, k.2, true) ∈ (labels v).marks then 1 else 0)) := by
  classical
  rw [rareEdges_inc_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact rarePair_smult_marks h
    ((mem_activeSlots k).mp (Finset.mem_filter.mp hk).1) v

#print axioms rareEdges_inc_sum
#print axioms rareEdges_inc_marks

/-- For either side, marked slots correspond bijectively to local marks. -/
theorem markedSlots_card {labels : V → LocalLabel L} {active owner}
    (h : RareValid labels active owner) (e : L.E) (v : V) (side : Bool) :
    (((activeSlots active).filter (fun k => k.1 = e)).filter
      (fun k => (k.1, k.2, side) ∈ (labels v).marks)).card =
    (((labels v).marks.filter (fun m => m.1 = e)).filter
      (fun m => m.2.2 = side)).card := by
  classical
  apply Finset.card_bij (fun k _ => (k.1, k.2, side))
  · intro k hk
    obtain ⟨hk, hm⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hm, (Finset.mem_filter.mp hk).2⟩, rfl⟩
  · intro k hk j hj heq
    exact Prod.ext (congrArg (fun m : Mark L => m.1) heq)
      (congrArg (fun m : Mark L => m.2.1) heq)
  · intro m hm
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hm
    have heq : (m.1, m.2.1, side) = m := by
      rcases m with ⟨c, i, b⟩
      change b = side at hs
      subst b
      rfl
    refine ⟨(m.1, m.2.1), Finset.mem_filter.mpr ⟨?_, ?_⟩, heq⟩
    · exact Finset.mem_filter.mpr ⟨mark_activeSlot h hm, he⟩
    · change (m.1, m.2.1, side) ∈ (labels v).marks
      rw [heq]
      exact hm

/-- Counting indicators is the same as counting the filtered finite set. -/
theorem sum_indicator_card {X : Type*} (S : Finset X) (p : X → Prop)
    [DecidablePred p] :
    (∑ x ∈ S, (if p x then 1 else 0 : ℕ)) = (S.filter p).card := by
  rw [← Finset.sum_filter]
  simp

/-- The reconstructed rare incidence agrees exactly with the local label. -/
theorem rareEdges_inc_exact [DecidableEq V]
    {labels : V → LocalLabel L} {active owner}
    (h : RareValid labels active owner) (e : L.E) (v : V) :
    (mk' (fun w => (labels w).atomType) (rareEdges active owner)).inc e v =
      ((labels v).rareInc e).val := by
  classical
  rw [rareEdges_inc_marks h, Finset.sum_add_distrib,
    sum_indicator_card, sum_indicator_card,
    markedSlots_card h e v false, markedSlots_card h e v true]
  rw [h.2.2.2.2 v e]
  rw [← sum_indicator_card, ← sum_indicator_card, ← Finset.sum_add_distrib]
  calc
    _ = ∑ m ∈ (labels v).marks.filter (fun m => m.1 = e), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro m hm
      cases hb : m.2.2 <;> simp [hb]
    _ = _ := by simp

#print axioms markedSlots_card
#print axioms sum_indicator_card
#print axioms rareEdges_inc_exact

end RareMarks


/-- A state records the root label and all marks in its subtree. -/
abbrev TreeState (L : LCS) := LocalLabel.Alphabet L × Finset (Mark L)

noncomputable instance (L : LCS) : Fintype (TreeState L) := by
  classical
  unfold TreeState
  infer_instance

section Transitions
variable {L : LCS}

/-- The parent edge contributes one incidence of its color. -/
def parentInc (a : LocalLabel L) (e : L.E) : ℕ :=
  if a.parentColor = some e then 1 else 0

/-- Each child must have a parent edge, legal at both endpoints. -/
def ChildCompatible (a b : LocalLabel L) : Prop :=
  ∃ e : L.E, b.parentColor = some e ∧
    s(a.atomType, b.atomType) = L.ends e

/-- The local tree profile counts the parent edge and all child edges. -/
def TreeIncMatch (a : LocalLabel L) (cs : List (TreeState L)) : Prop :=
  ∀ e : L.E, (a.treeInc e).val = parentInc a e +
    (cs.filter fun c => c.1.val.parentColor = some e).length

/-- Local marks and child subtree marks must be mutually disjoint. -/
def MarksDisjoint (a : LocalLabel L) (cs : List (TreeState L)) : Prop :=
  (∀ c ∈ cs, Disjoint a.marks c.2) ∧
    (cs.map Prod.snd).Pairwise Disjoint

/-- The state stores exactly the marks occurring at the root or in a child. -/
def MarksUnion (q : TreeState L) (cs : List (TreeState L)) : Prop :=
  ∀ m : Mark L, m ∈ q.2 ↔ m ∈ q.1.val.marks ∨ ∃ c ∈ cs, m ∈ c.2

/-- Local transition conditions; global rare-slot constraints will be
    incorporated separately. -/
def TransitionCompatible (q : TreeState L) (cs : List (TreeState L)) : Prop :=
  cs.length ≤ L.Delta ∧ q.1.val.MarksMatch ∧
    (∀ c ∈ cs, ChildCompatible q.1.val c.1.val) ∧
    TreeIncMatch q.1.val cs ∧ MarksDisjoint q.1.val cs ∧ MarksUnion q cs

theorem transition_local_marks {q : TreeState L} {cs : List (TreeState L)}
    (h : TransitionCompatible q cs) {m : Mark L}
    (hm : m ∈ q.1.val.marks) : m ∈ q.2 :=
  (h.2.2.2.2.2 m).mpr (Or.inl hm)

theorem transition_child_marks {q c : TreeState L} {cs : List (TreeState L)}
    (h : TransitionCompatible q cs) (hc : c ∈ cs) {m : Mark L}
    (hm : m ∈ c.2) : m ∈ q.2 :=
  (h.2.2.2.2.2 m).mpr (Or.inr ⟨c, hc, hm⟩)

#print axioms transition_local_marks
#print axioms transition_child_marks

end Transitions


section GlobalConfiguration
variable {L : LCS}

/-- Finite global data: active slots, a representative for each endpoint
    block, and the prescribed type of each endpoint. -/
abbrev RareConfig (L : LCS) :=
  Finset (L.E × Fin (TGraph.switchThreshold L.Delta)) ×
    (Mark L → Mark L) × (Mark L → L.T)

noncomputable instance (L : LCS) : Fintype (RareConfig L) := by
  classical
  unfold RareConfig
  infer_instance

namespace RareConfig

def active (C : RareConfig L) (m : Mark L) : Prop :=
  (m.1, m.2.1) ∈ C.1

def block (C : RareConfig L) (m : Mark L) : Mark L := C.2.1 m

def endpointType (C : RareConfig L) (m : Mark L) : L.T := C.2.2 m

def blockPair (C : RareConfig L) (e : L.E)
    (i : Fin (TGraph.switchThreshold L.Delta)) : Sym2 (Mark L) :=
  s(C.block (e, i, false), C.block (e, i, true))

/-- All constraints on rare slots are finite. Block representatives need
    not themselves be active endpoints. -/
def Valid (C : RareConfig L) : Prop :=
  RareSmall (fun e i => (e, i) ∈ C.1) ∧
  (∀ e i, (e, i) ∈ C.1 → C.block (e, i, false) ≠ C.block (e, i, true)) ∧
  (∀ e i, (e, i) ∈ C.1 →
    s(C.endpointType (e, i, false), C.endpointType (e, i, true)) = L.ends e) ∧
  (∀ e i f j, (e, i) ∈ C.1 → (f, j) ∈ C.1 →
    C.blockPair e i = C.blockPair f j → e = f ∧ i = j) ∧
  (∀ m n, C.active m → C.active n → C.block m = C.block n →
    C.endpointType m = C.endpointType n)

/-- A marked vertex carries exactly one complete block of active endpoints. -/
def LabelCompatible (C : RareConfig L) (a : LocalLabel L) : Prop :=
  (∀ m ∈ a.marks, C.active m ∧ C.endpointType m = a.atomType) ∧
  (∀ m ∈ a.marks, ∀ n : Mark L,
    n ∈ a.marks ↔ C.active n ∧ C.block n = C.block m) ∧
  (∀ e i, (e, i) ∈ C.1 → (a.abundantInc e).val = 0)

/-- A tree edge cannot coincide with any selected rare edge. -/
def EdgeCompatible (C : RareConfig L) (a b : LocalLabel L) : Prop :=
  ∀ m ∈ a.marks, ∀ n ∈ b.marks, ∀ e i, (e, i) ∈ C.1 →
    s(C.block m, C.block n) ≠ C.blockPair e i

/-- Acceptance requires exactly the active endpoints and a root label. -/
def Accepts (C : RareConfig L) (q : TreeState L) : Prop :=
  q.1.val.parentColor = none ∧ ∀ m : Mark L, m ∈ q.2 ↔ C.active m

def Compatible (C : RareConfig L) (q : TreeState L)
    (cs : List (TreeState L)) : Prop :=
  TransitionCompatible q cs ∧ C.LabelCompatible q.1.val ∧
    ∀ c ∈ cs, C.EdgeCompatible q.1.val c.1.val

theorem same_block_of_marks {C : RareConfig L} {a : LocalLabel L}
    (h : C.LabelCompatible a) {m n : Mark L}
    (hm : m ∈ a.marks) (hn : n ∈ a.marks) : C.block n = C.block m :=
  ((h.2.1 m hm n).mp hn).2

theorem complete_block {C : RareConfig L} {a : LocalLabel L}
    (h : C.LabelCompatible a) {m n : Mark L}
    (hm : m ∈ a.marks) (hn : C.active n)
    (heq : C.block n = C.block m) : n ∈ a.marks :=
  (h.2.1 m hm n).mpr ⟨hn, heq⟩

theorem rare_abundant_zero {C : RareConfig L} {a : LocalLabel L}
    (h : C.LabelCompatible a) {e : L.E}
    {i : Fin (TGraph.switchThreshold L.Delta)} (hi : (e, i) ∈ C.1) :
    (a.abundantInc e).val = 0 := h.2.2 e i hi

#print axioms same_block_of_marks
#print axioms complete_block
#print axioms rare_abundant_zero

end RareConfig
end GlobalConfiguration

section FiniteProductions
variable {L : LCS}

/-- Ordered child lists are encoded by a bounded length and a tuple. -/
abbrev ChildCode (L : LCS) :=
  Σ n : Fin (L.Delta + 1), Fin n.val → TreeState L

noncomputable instance (L : LCS) : Fintype (ChildCode L) := by
  classical
  unfold ChildCode
  infer_instance

def ChildCode.decode (c : ChildCode L) : List (TreeState L) :=
  List.ofFn c.2

theorem ChildCode.decode_length (c : ChildCode L) :
    c.decode.length = c.1.val := by
  simp [ChildCode.decode]

theorem ChildCode.decode_bounded (c : ChildCode L) :
    c.decode.length ≤ L.Delta := by
  rw [ChildCode.decode_length]
  exact Nat.le_of_lt_succ c.1.isLt

/-- Every bounded ordered list has a code. -/
theorem ChildCode.exists_decode (cs : List (TreeState L))
    (h : cs.length ≤ L.Delta) : ∃ c : ChildCode L, c.decode = cs := by
  let n : Fin (L.Delta + 1) := ⟨cs.length, Nat.lt_succ_of_le h⟩
  refine ⟨⟨n, fun i => cs.get i⟩, ?_⟩
  change List.ofFn (fun i : Fin cs.length => cs.get i) = cs
  simp

/-- A production consists of a parent state and a bounded child code. -/
abbrev Production (C : RareConfig L) :=
  {p : TreeState L × ChildCode L // C.Compatible p.1 p.2.decode}

noncomputable instance (C : RareConfig L) : Fintype (Production C) := by
  classical
  unfold Production
  infer_instance

theorem production_complete (C : RareConfig L) (q : TreeState L)
    (cs : List (TreeState L)) (h : C.Compatible q cs) :
    ∃ p : Production C, p.val.1 = q ∧ p.val.2.decode = cs := by
  obtain ⟨c, hc⟩ := ChildCode.exists_decode cs h.1.1
  have hp : C.Compatible q c.decode := by rw [hc]; exact h
  exact ⟨⟨(q, c), hp⟩, rfl, hc⟩

#print axioms ChildCode.decode_length
#print axioms ChildCode.decode_bounded
#print axioms ChildCode.exists_decode
#print axioms production_complete

end FiniteProductions


section CertificateGrammar
variable {L : LCS}

/-- The finite grammar associated with a fixed rare configuration. -/
def certificateGrammar (C : RareConfig L) :
    Trees.Grammar (TreeState L) (LocalLabel.Alphabet L) (Production C) where
  lhs := fun p => p.val.1
  rhs := fun p => p.val.2.decode
  label := fun p => p.val.1.1

/-- Every grammar production satisfies the full compatibility predicate. -/
theorem grammar_production_compatible (C : RareConfig L) (p : Production C) :
    C.Compatible ((certificateGrammar C).lhs p) ((certificateGrammar C).rhs p) :=
  p.property

/-- Conversely, every compatible transition occurs in the grammar. -/
theorem grammar_production_complete (C : RareConfig L) (q : TreeState L)
    (cs : List (TreeState L)) (h : C.Compatible q cs) :
    ∃ p : Production C, (certificateGrammar C).lhs p = q ∧
      (certificateGrammar C).rhs p = cs := by
  obtain ⟨p, hp, hc⟩ := production_complete C q cs h
  exact ⟨p, hp, hc⟩

/-- The emitted label is the local label of the parent state. -/
theorem grammar_label_eq (C : RareConfig L) (p : Production C) :
    (certificateGrammar C).label p = ((certificateGrammar C).lhs p).1 := rfl

/-- Finite set of accepting root states. -/
def acceptingStates (C : RareConfig L) : Finset (TreeState L) := by
  classical
  exact Finset.univ.filter C.Accepts

theorem mem_acceptingStates (C : RareConfig L) (q : TreeState L) :
    q ∈ acceptingStates C ↔ C.Accepts q := by
  classical
  simp [acceptingStates]

/-- An accepted derivation includes validity of the global configuration. -/
structure AcceptedDerivation (C : RareConfig L) where
  config_valid : C.Valid
  root : TreeState L
  root_accepts : C.Accepts root
  tree : (certificateGrammar C).Tree root

/-- The emitted label histogram of an accepted derivation. -/
def AcceptedDerivation.histogram {C : RareConfig L}
    (d : AcceptedDerivation C) : LocalLabel.Alphabet L → ℕ := by
  classical
  exact (certificateGrammar C).labelHistogram d.tree

#print axioms grammar_production_compatible
#print axioms grammar_production_complete
#print axioms grammar_label_eq
#print axioms mem_acceptingStates

end CertificateGrammar


section DerivationMarks
variable {L : LCS} {C : RareConfig L}

/-- The marks stored at forest roots are exactly those emitted by its nodes. -/
theorem forest_marks_iff {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (m : Mark L) :
    (∃ q ∈ qs, m ∈ q.2) ↔
      (∃ a ∈ (certificateGrammar C).labels d, m ∈ a.val.marks) := by
  induction d with
  | nil => simp
  | cons p children rest ihc ihr =>
    have h := grammar_production_compatible C p
    have hu := h.1.2.2.2.2.2 m
    simp only [List.mem_cons, Trees.Grammar.labels_cons, List.mem_append]
    constructor
    · rintro ⟨q, hq, hm⟩
      rcases hq with hq | hq
      · subst q
        rcases hu.mp hm with hl | hc
        · exact ⟨_, Or.inl rfl, hl⟩
        · obtain ⟨a, ha, ham⟩ := ihc.mp hc
          exact ⟨a, Or.inr (Or.inl ha), ham⟩
      · obtain ⟨a, ha, ham⟩ := ihr.mp ⟨q, hq, hm⟩
        exact ⟨a, Or.inr (Or.inr ha), ham⟩
    · rintro ⟨a, ha, hm⟩
      rcases ha with ha | ha | ha
      · subst a
        exact ⟨_, Or.inl rfl, hu.mpr (Or.inl hm)⟩
      · exact ⟨_, Or.inl rfl, hu.mpr (Or.inr (ihc.mpr ⟨a, ha, hm⟩))⟩
      · obtain ⟨q, hq, hqm⟩ := ihr.mpr ⟨a, ha, hm⟩
        exact ⟨q, Or.inr hq, hqm⟩

/-- Acceptance guarantees coverage of exactly the active marks. -/
theorem accepted_marks_iff (d : AcceptedDerivation C) (m : Mark L) :
    C.active m ↔ ∃ a ∈ (certificateGrammar C).labels d.tree,
      m ∈ a.val.marks := by
  rw [← d.root_accepts.2 m]
  constructor
  · intro hm
    exact (forest_marks_iff d.tree m).mp ⟨d.root, by simp, hm⟩
  · intro hm
    obtain ⟨q, hq, hqm⟩ := (forest_marks_iff d.tree m).mpr hm
    have heq : q = d.root := by simpa using hq
    subst q
    exact hqm

#print axioms forest_marks_iff
#print axioms accepted_marks_iff

/-- Pairwise disjoint root mark sets imply at most one occurrence of
    any given mark among the emitted labels. -/
theorem forest_mark_count_le_one {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (m : Mark L)
    (hd : (qs.map Prod.snd).Pairwise Disjoint) :
    (((certificateGrammar C).labels d).filter (fun a => m ∈ a.val.marks)).length ≤ 1 := by
  classical
  induction d with
  | nil => simp
  | cons p children rest ihc ihr =>
    have h := grammar_production_compatible C p
    have hdis := h.1.2.2.2.2.1
    rw [List.map_cons, List.pairwise_cons] at hd
    have hc := ihc hdis.2
    have hr := ihr hd.2
    have hcr : ¬ ((∃ a ∈ (certificateGrammar C).labels children, m ∈ a.val.marks) ∧
        (∃ a ∈ (certificateGrammar C).labels rest, m ∈ a.val.marks)) := by
      rintro ⟨ha, hb⟩
      obtain ⟨q, hq, hm⟩ := (forest_marks_iff children m).mpr ha
      obtain ⟨r, hr', hn⟩ := (forest_marks_iff rest m).mpr hb
      have hh := hd.1 r.2 (List.mem_map.mpr ⟨r, hr', rfl⟩)
      exact (Finset.disjoint_left.mp hh) (transition_child_marks h.1 hq hm) hn
    have hlocalc : m ∈ ((certificateGrammar C).label p).val.marks →
        ¬ ∃ a ∈ (certificateGrammar C).labels children, m ∈ a.val.marks := by
      intro hm ha
      obtain ⟨q, hq, hn⟩ := (forest_marks_iff children m).mpr ha
      exact (Finset.disjoint_left.mp (hdis.1 q hq)) hm hn
    have hlocalr : m ∈ ((certificateGrammar C).label p).val.marks →
        ¬ ∃ a ∈ (certificateGrammar C).labels rest, m ∈ a.val.marks := by
      intro hm ha
      obtain ⟨q, hq, hn⟩ := (forest_marks_iff rest m).mpr ha
      exact (Finset.disjoint_left.mp (hd.1 q.2 (List.mem_map.mpr ⟨q, hq, rfl⟩)))
        (transition_local_marks h.1 hm) hn
    have zero_of_absent (l : List (LocalLabel.Alphabet L))
        (hl : ¬ ∃ a ∈ l, m ∈ a.val.marks) :
        (l.filter (fun a => m ∈ a.val.marks)).length = 0 := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        have ha : m ∉ a.val.marks := fun hm => hl ⟨a, by simp, hm⟩
        have ht : ¬ ∃ b ∈ l, m ∈ b.val.marks := by
          rintro ⟨b, hb, hm⟩
          exact hl ⟨b, List.mem_cons_of_mem _ hb, hm⟩
        simp [List.filter_cons, ha, ih ht]
    rw [Trees.Grammar.labels_cons, List.filter_cons, List.filter_append]
    by_cases hm : m ∈ ((certificateGrammar C).label p).val.marks
    · have hz := zero_of_absent _ (hlocalc hm)
      have hw := zero_of_absent _ (hlocalr hm)
      simp [hm, hz, hw]
    · by_cases ha : ∃ a ∈ (certificateGrammar C).labels children, m ∈ a.val.marks
      · have hz := zero_of_absent _ (fun hb => hcr ⟨ha, hb⟩)
        simpa [hm, hz] using hc
      · have hz := zero_of_absent _ ha
        simpa [hm, hz] using hr

/-- In an accepted tree each mark occurs at most once. -/
theorem accepted_mark_count_le_one (d : AcceptedDerivation C) (m : Mark L) :
    (((certificateGrammar C).labels d.tree).filter (fun a => m ∈ a.val.marks)).length ≤ 1 := by
  apply forest_mark_count_le_one
  simp

#print axioms forest_mark_count_le_one
#print axioms accepted_mark_count_le_one

end DerivationMarks

section ForestEnumeration
variable {L : LCS} {C : RareConfig L}

/-- Preorder indices of the roots of a forest, starting at offset n. -/
def forestRoots {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n : ℕ) : List ℕ :=
  match d with
  | .nil => []
  | .cons _ children rest =>
    n :: forestRoots rest (n + 1 + ((certificateGrammar C).labels children).length)

/-- Parent-child edges on preorder indices. The child's label supplies
    its parent color; colors are recovered separately. -/
def forestPairs {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n : ℕ) : List (ℕ × ℕ) :=
  match d with
  | .nil => []
  | .cons _ children rest =>
    ((forestRoots children (n + 1)).map fun j => (n, j)) ++
      forestPairs children (n + 1) ++
      forestPairs rest (n + 1 + ((certificateGrammar C).labels children).length)

/-- There is exactly one enumerated root per root state. -/
theorem forestRoots_length {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n : ℕ) :
    (forestRoots d n).length = qs.length := by
  induction d generalizing n with
  | nil => rfl
  | cons p children rest ihc ihr =>
    simp only [forestRoots, List.length_cons]
    rw [ihr]

/-- The number of emitted labels is the number of vertices. -/
def forestSize {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) : ℕ :=
  ((certificateGrammar C).labels d).length

/-- Each nonempty forest has at least one vertex. -/
theorem forestSize_pos {q : TreeState L} {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation (q :: qs)) : 0 < forestSize d := by
  cases d with
  | cons p children rest =>
    simp [forestSize, Trees.Grammar.labels_cons]

/-- An accepted derivation has a nonempty finite vertex set. -/
theorem accepted_size_pos (d : AcceptedDerivation C) : 0 < forestSize d.tree :=
  forestSize_pos d.tree

/-- Local labels indexed by the finite preorder vertex set. -/
def vertexLabel (d : AcceptedDerivation C) (v : Fin (forestSize d.tree)) :
    LocalLabel.Alphabet L :=
  ((certificateGrammar C).labels d.tree).get v

#print axioms forestRoots_length
#print axioms forestSize_pos
#print axioms accepted_size_pos

/-- The size of a forest splits into its first root and two subforests. -/
theorem forestSize_cons (p : Production C)
    (children : (certificateGrammar C).Derivation ((certificateGrammar C).rhs p))
    {qs : List (TreeState L)} (rest : (certificateGrammar C).Derivation qs) :
    forestSize (.cons p children rest) = 1 + forestSize children + forestSize rest := by
  simp only [forestSize, Trees.Grammar.labels_cons, List.length_cons, List.length_append]
  omega

/-- Every root index lies in the interval occupied by its forest. -/
theorem forestRoots_bounds {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n j : ℕ)
    (hj : j ∈ forestRoots d n) : n ≤ j ∧ j < n + forestSize d := by
  induction d generalizing n j with
  | nil => simp [forestRoots] at hj
  | cons p children rest ihc ihr =>
    rw [forestRoots, List.mem_cons] at hj
    rw [forestSize_cons]
    rcases hj with rfl | hj
    · omega
    · have h := ihr _ _ hj
      change n + 1 + forestSize children ≤ j ∧
        j < n + 1 + forestSize children + forestSize rest at h
      omega

/-- Every enumerated edge is forward and both endpoints lie in the forest. -/
theorem forestPairs_bounds {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n u v : ℕ)
    (h : (u, v) ∈ forestPairs d n) :
    n ≤ u ∧ u < v ∧ v < n + forestSize d := by
  induction d generalizing n u v with
  | nil => simp [forestPairs] at h
  | cons p children rest ihc ihr =>
    simp only [forestPairs, List.mem_append] at h
    rw [forestSize_cons]
    rcases h with (h | h) | h
    · obtain ⟨j, hj, heq⟩ := List.mem_map.mp h
      have hu : n = u := congrArg (fun z : ℕ × ℕ => z.1) heq
      have hv : j = v := congrArg (fun z : ℕ × ℕ => z.2) heq
      have hb := forestRoots_bounds children (n + 1) j hj
      omega
    · have hb := ihc (n + 1) u v h
      omega
    · have hb := ihr _ u v h
      change n + 1 + forestSize children ≤ u ∧ u < v ∧
        v < n + 1 + forestSize children + forestSize rest at hb
      omega

#print axioms forestSize_cons
#print axioms forestRoots_bounds
#print axioms forestPairs_bounds

/-- Roots have no incoming edge in their own forest. -/
theorem forestRoots_no_parent {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n u v : ℕ)
    (hr : v ∈ forestRoots d n) (he : (u, v) ∈ forestPairs d n) : False := by
  induction d generalizing n u v with
  | nil => simp [forestRoots] at hr
  | cons p children rest ihc ihr =>
    rw [forestRoots, List.mem_cons] at hr
    rcases hr with hv | hr
    · have hb := forestPairs_bounds (.cons p children rest) n u v he
      omega
    · have hb := forestRoots_bounds rest _ v hr
      change n + 1 + forestSize children ≤ v ∧
        v < n + 1 + forestSize children + forestSize rest at hb
      simp only [forestPairs, List.mem_append] at he
      rcases he with (he | he) | he
      · obtain ⟨j, hj, hjv⟩ := List.mem_map.mp he
        have hv : j = v := congrArg (fun z : ℕ × ℕ => z.2) hjv
        have hc := forestRoots_bounds children (n + 1) j hj
        omega
      · have hc := forestPairs_bounds children (n + 1) u v he
        omega
      · exact ihr _ u v hr he

/-- An incoming edge determines its parent uniquely. -/
theorem forestPairs_parent_unique {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n u w v : ℕ)
    (hu : (u, v) ∈ forestPairs d n)
    (hw : (w, v) ∈ forestPairs d n) : u = w := by
  induction d generalizing n u w v with
  | nil => simp [forestPairs] at hu
  | cons p children rest ihc ihr =>
    simp only [forestPairs, List.mem_append] at hu hw
    have top (a : ℕ) (h : (a, v) ∈
        (forestRoots children (n + 1)).map (fun j => (n, j))) :
        a = n ∧ v ∈ forestRoots children (n + 1) := by
      obtain ⟨j, hj, heq⟩ := List.mem_map.mp h
      have ha : n = a := congrArg (fun z : ℕ × ℕ => z.1) heq
      have hv : j = v := congrArg (fun z : ℕ × ℕ => z.2) heq
      exact ⟨ha.symm, hv ▸ hj⟩
    have late (a : ℕ) (h : (a, v) ∈ forestPairs rest
        (n + 1 + ((certificateGrammar C).labels children).length)) :
        n + 1 + forestSize children ≤ v := by
      have hb := forestPairs_bounds rest _ a v h
      change n + 1 + forestSize children ≤ a ∧ a < v ∧
        v < n + 1 + forestSize children + forestSize rest at hb
      omega
    rcases hu with (hu | hu) | hu <;> rcases hw with (hw | hw) | hw
    · exact (top u hu).1.trans (top w hw).1.symm
    · exact False.elim (forestRoots_no_parent children (n + 1) w v (top u hu).2 hw)
    · have h := forestRoots_bounds children (n + 1) v (top u hu).2
      have h' := late w hw
      omega
    · exact False.elim (forestRoots_no_parent children (n + 1) u v (top w hw).2 hu)
    · exact ihc (n + 1) u w v hu hw
    · have h := forestPairs_bounds children (n + 1) u v hu
      have h' := late w hw
      omega
    · have h := forestRoots_bounds children (n + 1) v (top w hw).2
      have h' := late u hu
      omega
    · have h := forestPairs_bounds children (n + 1) w v hw
      have h' := late u hu
      omega
    · exact ihr _ u w v hu hw

#print axioms forestRoots_no_parent
#print axioms forestPairs_parent_unique

/-- Every vertex in the forest interval that is not a root has a parent. -/
theorem forestPairs_parent_exists {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n v : ℕ)
    (hlo : n ≤ v) (hhi : v < n + forestSize d)
    (hr : v ∉ forestRoots d n) :
    ∃ u, (u, v) ∈ forestPairs d n := by
  induction d generalizing n v with
  | nil =>
    have hz : forestSize (C := C) (.nil) = 0 := rfl
    omega
  | cons p children rest ihc ihr =>
    rw [forestSize_cons] at hhi
    have hv : v ≠ n := by
      intro heq
      apply hr
      rw [forestRoots, List.mem_cons]
      exact Or.inl heq
    have hrest : v ∉ forestRoots rest
        (n + 1 + forestSize children) := by
      intro hm
      apply hr
      rw [forestRoots, List.mem_cons]
      exact Or.inr hm
    by_cases hc : v < n + 1 + forestSize children
    · by_cases hm : v ∈ forestRoots children (n + 1)
      · refine ⟨n, ?_⟩
        simp only [forestPairs, List.mem_append]
        exact Or.inl (Or.inl (List.mem_map.mpr ⟨v, hm, rfl⟩))
      · obtain ⟨u, hu⟩ := ihc (n + 1) v (by omega) hc hm
        refine ⟨u, ?_⟩
        simp only [forestPairs, List.mem_append]
        exact Or.inl (Or.inr hu)
    · obtain ⟨u, hu⟩ := ihr (n + 1 + forestSize children) v
        (by omega) (by omega) hrest
      refine ⟨u, ?_⟩
      simp only [forestPairs, List.mem_append]
      exact Or.inr hu

/-- The parent of a nonroot vertex exists and is unique. -/
theorem forestPairs_parent_exists_unique {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n v : ℕ)
    (hlo : n ≤ v) (hhi : v < n + forestSize d)
    (hr : v ∉ forestRoots d n) :
    ∃! u, (u, v) ∈ forestPairs d n := by
  obtain ⟨u, hu⟩ := forestPairs_parent_exists d n v hlo hhi hr
  exact ⟨u, hu, fun w hw => forestPairs_parent_unique d n w u v hw hu⟩

#print axioms forestPairs_parent_exists
#print axioms forestPairs_parent_exists_unique

/-- A singleton forest has precisely its initial index as root. -/
theorem treeRoots_eq {q : TreeState L}
    (d : (certificateGrammar C).Tree q) (n : ℕ) :
    forestRoots d n = [n] := by
  cases d with
  | cons p children rest =>
    cases rest
    rfl

/-- Directed paths along the enumerated parent-child edges. -/
inductive ForestPath (edges : List (ℕ × ℕ)) : ℕ → ℕ → Prop where
  | refl (v : ℕ) : ForestPath edges v v
  | step {r u v : ℕ} : ForestPath edges r u →
      (u, v) ∈ edges → ForestPath edges r v

/-- Every vertex is reachable from some root of its forest. -/
theorem forest_reachable_from_root {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n v : ℕ)
    (hlo : n ≤ v) (hhi : v < n + forestSize d) :
    ∃ r ∈ forestRoots d n, ForestPath (forestPairs d n) r v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hr : v ∈ forestRoots d n
    · exact ⟨v, hr, ForestPath.refl v⟩
    · obtain ⟨u, hu⟩ := forestPairs_parent_exists d n v hlo hhi hr
      obtain ⟨hul, huv, _⟩ := forestPairs_bounds d n u v hu
      obtain ⟨r, hr, hp⟩ := ih u huv hul (by omega)
      exact ⟨r, hr, ForestPath.step hp hu⟩

/-- Every vertex of a singleton derivation is reachable from its root. -/
theorem tree_reachable_from_root {q : TreeState L}
    (d : (certificateGrammar C).Tree q) (n v : ℕ)
    (hlo : n ≤ v) (hhi : v < n + forestSize d) :
    ForestPath (forestPairs d n) n v := by
  obtain ⟨r, hr, hp⟩ := forest_reachable_from_root d n v hlo hhi
  rw [treeRoots_eq] at hr
  have heq : r = n := by simpa using hr
  simpa only [heq] using hp

/-- In particular, all finite preorder vertices of an accepted tree
    are reachable from index zero. -/
theorem accepted_reachable_from_root (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) :
    ForestPath (forestPairs d.tree 0) 0 v.val := by
  exact tree_reachable_from_root d.tree 0 v.val (Nat.zero_le _) (by simpa using v.isLt)

#print axioms treeRoots_eq
#print axioms forest_reachable_from_root
#print axioms tree_reachable_from_root
#print axioms accepted_reachable_from_root

/-- The enumerated roots contain no repeated indices. -/
theorem forestRoots_nodup {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n : ℕ) :
    (forestRoots d n).Nodup := by
  induction d generalizing n with
  | nil => simp [forestRoots]
  | cons p children rest ihc ihr =>
    rw [forestRoots, List.nodup_cons]
    refine ⟨?_, ihr _⟩
    intro hm
    have hb := forestRoots_bounds rest _ n hm
    change n + 1 + forestSize children ≤ n ∧ _ at hb
    omega

/-- The list of incoming-edge targets contains no repetitions. -/
theorem forestPairs_targets_nodup {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n : ℕ) :
    ((forestPairs d n).map Prod.snd).Nodup := by
  induction d generalizing n with
  | nil => simp [forestPairs]
  | cons p children rest ihc ihr =>
    simp only [forestPairs, List.map_append, List.map_map]
    have heq : List.map (Prod.snd ∘ (fun j : ℕ => (n, j)))
        (forestRoots children (n + 1)) = forestRoots children (n + 1) := by
      simp [Function.comp_def]
    rw [heq]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨forestRoots_nodup children (n + 1), ihc _, ?_⟩, ihr _, ?_⟩
    · intro v hv hw
      obtain ⟨⟨u, w⟩, he, heq'⟩ := List.mem_map.mp hw
      change w = v at heq'
      subst w
      exact forestRoots_no_parent children (n + 1) u v hv he
    · intro v hv hw
      obtain ⟨⟨u, w⟩, he, heq'⟩ := List.mem_map.mp hw
      change w = v at heq'
      subst w
      have hb := forestPairs_bounds rest _ u v he
      change n + 1 + forestSize children ≤ u ∧ u < v ∧ _ at hb
      rw [List.mem_append] at hv
      rcases hv with hv | hv
      · have hc := forestRoots_bounds children (n + 1) v hv
        omega
      · obtain ⟨⟨a, b⟩, ha, hab⟩ := List.mem_map.mp hv
        change b = v at hab
        subst b
        have hc := forestPairs_bounds children (n + 1) a v ha
        omega

#print axioms forestRoots_nodup
#print axioms forestPairs_targets_nodup

/-- The simple undirected graph underlying the preorder enumeration. -/
def acceptedGraph (d : AcceptedDerivation C) : SimpleGraph (Fin (forestSize d.tree)) where
  Adj u v := (u.val, v.val) ∈ forestPairs d.tree 0 ∨
    (v.val, u.val) ∈ forestPairs d.tree 0
  symm := by
    intro u v h
    exact h.symm
  loopless := by
    intro u h
    rcases h with h | h <;>
      have hb := forestPairs_bounds d.tree 0 u.val u.val h <;> omega

/-- Directed enumerated paths induce walks in the simple graph. -/
theorem acceptedGraph_reachable_of_path (d : AcceptedDerivation C)
    (r v : ℕ) (hr : r < forestSize d.tree) (hv : v < forestSize d.tree)
    (hp : ForestPath (forestPairs d.tree 0) r v) :
    (acceptedGraph d).Reachable ⟨r, hr⟩ ⟨v, hv⟩ := by
  induction hp with
  | refl => exact SimpleGraph.Reachable.refl _
  | @step u v hp he ih =>
    have hb := forestPairs_bounds d.tree 0 u v he
    have hu : u < forestSize d.tree := by omega
    have hru := ih hu
    have huv : (acceptedGraph d).Adj ⟨u, hu⟩ ⟨v, hv⟩ := Or.inl he
    exact hru.trans huv.reachable

/-- Every vertex is reachable from the distinguished root. -/
theorem acceptedGraph_root_reachable (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) :
    (acceptedGraph d).Reachable ⟨0, accepted_size_pos d⟩ v := by
  exact acceptedGraph_reachable_of_path d 0 v.val (accepted_size_pos d)
    v.isLt (accepted_reachable_from_root d v)

/-- The reconstructed graph is connected. -/
theorem acceptedGraph_connected
    (d : AcceptedDerivation C) :
    (acceptedGraph d).Connected := by
  letI : Nonempty (Fin (forestSize d.tree)) :=
    ⟨⟨0, accepted_size_pos d⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro u v
  exact (acceptedGraph_root_reachable d u).symm.trans
    (acceptedGraph_root_reachable d v)
/-- Directed paths are monotone in the preorder enumeration. -/
theorem forestPath_mono
    {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs)
    (n u v : ℕ)
    (hp : ForestPath (forestPairs d n) u v) :
    u ≤ v := by
  induction hp with
  | refl => exact Nat.le_refl _
  | @step a b hp he ih =>
    have hb := forestPairs_bounds d n a b he
    omega
/-- An edge entering the descendants of r from outside
    must have r as its target. -/

theorem forestPath_entering_edge
    {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs)
    (n r u v : ℕ)
    (he : (u, v) ∈ forestPairs d n)
    (hv : ForestPath (forestPairs d n) r v)
    (hu : ¬ ForestPath (forestPairs d n) r u) :
    v = r := by
  induction hv with
  | refl => rfl
  | @step a b hp hab ih =>
    have hea :=
      forestPairs_parent_unique d n u a b he hab
    subst u
    exact (hu hp).elim

#print axioms forestPath_entering_edge
#print axioms forestPath_mono
#print axioms acceptedGraph_connected
#print axioms acceptedGraph
#print axioms acceptedGraph_reachable_of_path
#print axioms acceptedGraph_root_reachable


/-- Removing the incoming edge of r preserves descendant membership. -/
theorem forestPath_edge_invariant
    {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs)
    (n p r u v : ℕ)
    (hpr : (p, r) ∈ forestPairs d n)
    (he : (u, v) ∈ forestPairs d n)
    (hne : (u, v) ≠ (p, r)) :
    ForestPath (forestPairs d n) r u ↔
      ForestPath (forestPairs d n) r v := by
  constructor
  · intro hu
    exact ForestPath.step hu he
  · intro hv
    by_contra hu
    have hvr := forestPath_entering_edge d n r u v he hv hu
    subst v
    have hup := forestPairs_parent_unique d n u p r he hpr
    subst u
    exact hne rfl

/-- Every remaining undirected edge preserves descendant membership. -/
theorem acceptedGraph_cut_invariant (d : AcceptedDerivation C)
    (p r : Fin (forestSize d.tree))
    (hpr : (p.val, r.val) ∈ forestPairs d.tree 0)
    (a b : Fin (forestSize d.tree))
    (hab : (acceptedGraph d \ SimpleGraph.fromEdgeSet {s(p, r)}).Adj a b) :
    ForestPath (forestPairs d.tree 0) r.val a.val ↔
      ForestPath (forestPairs d.tree 0) r.val b.val := by
  change (acceptedGraph d).Adj a b ∧
    ¬ (SimpleGraph.fromEdgeSet {s(p, r)}).Adj a b at hab
  have hne : p ≠ r := by
    intro h
    have hb := forestPairs_bounds d.tree 0 p.val r.val hpr
    rw [h] at hb
    omega
  have hnot : ¬ (a = p ∧ b = r) ∧ ¬ (a = r ∧ b = p) := by
    constructor
    · rintro ⟨ha, hb⟩
      subst a
      subst b
      exact hab.2 (by simp [SimpleGraph.fromEdgeSet, hne])
    · rintro ⟨ha, hb⟩
      subst a
      subst b
      exact hab.2 (by simp [SimpleGraph.fromEdgeSet, Ne.symm hne])
  have heither : (a.val, b.val) ∈ forestPairs d.tree 0 ∨
      (b.val, a.val) ∈ forestPairs d.tree 0 := hab.1
  rcases heither with he | he
  · apply forestPath_edge_invariant d.tree 0 p.val r.val a.val b.val hpr he
    intro h
    exact hnot.1 ⟨Fin.ext (congrArg Prod.fst h), Fin.ext (congrArg Prod.snd h)⟩
  · apply Iff.symm
    apply forestPath_edge_invariant d.tree 0 p.val r.val b.val a.val hpr he
    intro h
    exact hnot.2 ⟨Fin.ext (congrArg Prod.snd h), Fin.ext (congrArg Prod.fst h)⟩

/-- The cut invariant propagates along every walk after deletion. -/
theorem acceptedGraph_cut_walk (d : AcceptedDerivation C)
    (p r : Fin (forestSize d.tree))
    (hpr : (p.val, r.val) ∈ forestPairs d.tree 0)
    {a b : Fin (forestSize d.tree)}
    (w : (acceptedGraph d \ SimpleGraph.fromEdgeSet {s(p, r)}).Walk a b) :
    ForestPath (forestPairs d.tree 0) r.val a.val ↔
      ForestPath (forestPairs d.tree 0) r.val b.val := by
  induction w with
  | nil => exact Iff.rfl
  | cons h w ih =>
    exact (acceptedGraph_cut_invariant d p r hpr _ _ h).trans ih

/-- No alternative route exists after removing a parental edge. -/
theorem acceptedGraph_no_alternative (d : AcceptedDerivation C)
    (p r : Fin (forestSize d.tree))
    (hpr : (p.val, r.val) ∈ forestPairs d.tree 0) :
    ¬ (acceptedGraph d \ SimpleGraph.fromEdgeSet {s(p, r)}).Reachable p r := by
  rintro ⟨w⟩
  have hp := (acceptedGraph_cut_walk d p r hpr w).mpr (ForestPath.refl r.val)
  have hm := forestPath_mono d.tree 0 r.val p.val hp
  have hb := forestPairs_bounds d.tree 0 p.val r.val hpr
  omega

/-- The reconstructed graph is a tree. -/
theorem acceptedGraph_isTree (d : AcceptedDerivation C) :
    (acceptedGraph d).IsTree := by
  refine ⟨acceptedGraph_connected d, ?_⟩
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v huv
  apply SimpleGraph.isBridge_iff.mpr
  refine ⟨huv, ?_⟩
  change (u.val, v.val) ∈ forestPairs d.tree 0 ∨
    (v.val, u.val) ∈ forestPairs d.tree 0 at huv
  rcases huv with he | he
  · exact acceptedGraph_no_alternative d u v he
  · intro hr
    apply acceptedGraph_no_alternative d v u he
    have hs : s(u, v) = s(v, u) := Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)
    rw [← hs]
    exact hr.symm

#print axioms forestPath_edge_invariant
#print axioms acceptedGraph_cut_invariant
#print axioms acceptedGraph_cut_walk
#print axioms acceptedGraph_no_alternative
#print axioms acceptedGraph_isTree

/-- The production list and the vertex enumeration have the same size. -/
theorem forestProductions_length {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) :
    ((certificateGrammar C).productions d).length = forestSize d := by
  simp [forestSize, Trees.Grammar.labels]

/-- The production occurrence at a preorder vertex. -/
def vertexProduction (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) : Production C :=
  ((certificateGrammar C).productions d.tree).get
    ⟨v.val, by rw [forestProductions_length]; exact v.isLt⟩

/-- The emitted label is exactly the label of the indexed production. -/
theorem vertexLabel_eq_production (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) :
    vertexLabel d v = (certificateGrammar C).label (vertexProduction d v) := by
  simp [vertexLabel, vertexProduction, Trees.Grammar.labels]

/-- Every indexed vertex inherits the compatibility of its production. -/
theorem vertexProduction_compatible (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) :
    C.Compatible ((certificateGrammar C).lhs (vertexProduction d v))
      ((certificateGrammar C).rhs (vertexProduction d v)) :=
  grammar_production_compatible C (vertexProduction d v)

/-- The vertex label satisfies the rare-configuration constraints. -/
theorem vertexLabel_compatible (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) :
    C.LabelCompatible (vertexLabel d v).val := by
  rw [vertexLabel_eq_production, grammar_label_eq]
  exact (vertexProduction_compatible d v).2.1

/-- Vertex typing and the optional incoming edge color. -/
def vertexType (d : AcceptedDerivation C) (v : Fin (forestSize d.tree)) : L.T :=
  (vertexLabel d v).val.atomType

def vertexParentColor (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) : Option L.E :=
  (vertexLabel d v).val.parentColor

#print axioms forestProductions_length
#print axioms vertexLabel_eq_production
#print axioms vertexProduction_compatible
#print axioms vertexLabel_compatible

/-- Zipping lists of equal length preserves the length of the first list. -/
private theorem zip_length_of_equal {A B : Type*}
    (xs : List A) (ys : List B) (h : xs.length = ys.length) :
    (xs.zip ys).length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b ys => simp at h
  | cons a xs ih =>
    cases ys with
    | nil => simp at h
    | cons b ys =>
      have ht : xs.length = ys.length := by
        simp only [List.length_cons] at h
        omega
      change ((a, b) :: xs.zip ys).length = (a :: xs).length
      simp only [List.length_cons, ih ys ht]

/-- The root/state zip contains one entry for every enumerated root. -/
theorem forestRoots_states_length
    {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs)
    (n : ℕ) :
    ((forestRoots d n).zip qs).length =
      (forestRoots d n).length := by
  exact zip_length_of_equal _ _ (forestRoots_length d n)

#print axioms forestRoots_states_length

/-- A root/state pair identifies the label at its preorder index.
    The offset is kept explicit so the lemma applies to subforests. -/
theorem forestRoots_label_at {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n j : ℕ)
    (q : TreeState L) (h : (j, q) ∈ (forestRoots d n).zip qs) :
    ((certificateGrammar C).labels d)[j - n]? = some q.1 := by
  induction d generalizing n j with
  | nil => simp [forestRoots] at h
  | cons p children rest ihc ihr =>
    change (j, q) ∈ (n, (certificateGrammar C).lhs p) ::
      (forestRoots rest (n + 1 + forestSize children)).zip _ at h
    rw [List.mem_cons] at h
    rcases h with h | h
    · have hj : j = n := congrArg Prod.fst h
      have hq : q = (certificateGrammar C).lhs p := congrArg Prod.snd h
      subst j
      subst q
      simp [Trees.Grammar.labels_cons, grammar_label_eq]
    · have hj : j ∈ forestRoots rest (n + 1 + forestSize children) := by
        have hm := List.mem_zip h
        exact hm.1
      have hb := forestRoots_bounds rest _ j hj
      have hh := ihr (n + 1 + forestSize children) j h
      have he : j - n = 1 + (forestSize children +
          (j - (n + 1 + forestSize children))) := by omega
      rw [he, Trees.Grammar.labels_cons]
      simp only [Nat.add_comm 1, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by
        change forestSize children ≤ _
        omega)]
      have hs : forestSize children + (j - (n + 1 + forestSize children)) -
          ((certificateGrammar C).labels children).length =
          j - (n + 1 + forestSize children) := by
        change forestSize children + _ - forestSize children = _
        omega
      rw [hs]
      exact hh

#print axioms forestRoots_label_at

/-- Every enumerated root occurs in the root/state zip. -/
theorem forestRoots_zip_exists {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n j : ℕ)
    (hj : j ∈ forestRoots d n) :
    ∃ q, (j, q) ∈ (forestRoots d n).zip qs := by
  induction d generalizing n j with
  | nil => simp [forestRoots] at hj
  | cons p children rest ihc ihr =>
    rw [forestRoots, List.mem_cons] at hj
    rcases hj with hj | hj
    · subst j
      exact ⟨_, List.mem_cons_self _ _⟩
    · obtain ⟨q, hq⟩ := ihr _ j hj
      exact ⟨q, List.mem_cons_of_mem _ hq⟩

/-- Each directed edge inherits both local compatibility conditions. -/
theorem forestPairs_labels_compatible {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n u v : ℕ)
    (he : (u, v) ∈ forestPairs d n) :
    ∃ a b : LocalLabel.Alphabet L,
      ((certificateGrammar C).labels d)[u - n]? = some a ∧
      ((certificateGrammar C).labels d)[v - n]? = some b ∧
      ChildCompatible a.val b.val ∧ C.EdgeCompatible a.val b.val := by
  induction d generalizing n u v with
  | nil => simp [forestPairs] at he
  | cons p children rest ihc ihr =>
    have liftChild (j : ℕ) (a : LocalLabel.Alphabet L)
        (hj : n + 1 ≤ j) (hk : j < n + 1 + forestSize children)
        (ha : ((certificateGrammar C).labels children)[j - (n + 1)]? = some a) :
        ((certificateGrammar C).labels (.cons p children rest))[j - n]? = some a := by
      have hi : j - n = (j - (n + 1)) + 1 := by omega
      rw [hi, Trees.Grammar.labels_cons, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by change _ < forestSize children; omega)]
      exact ha
    have liftRest (j : ℕ) (a : LocalLabel.Alphabet L)
        (hj : n + 1 + forestSize children ≤ j)
        (ha : ((certificateGrammar C).labels rest)[j - (n + 1 + forestSize children)]? = some a) :
        ((certificateGrammar C).labels (.cons p children rest))[j - n]? = some a := by
      have hi : j - n = (forestSize children + (j - (n + 1 + forestSize children))) + 1 := by omega
      rw [hi, Trees.Grammar.labels_cons, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by change forestSize children ≤ _; omega)]
      have hs : forestSize children + (j - (n + 1 + forestSize children)) -
          ((certificateGrammar C).labels children).length = j - (n + 1 + forestSize children) := by
        change forestSize children + _ - forestSize children = _
        omega
      rw [hs]
      exact ha
    simp only [forestPairs, List.mem_append] at he
    rcases he with (he | he) | he
    · obtain ⟨j, hj, hj'⟩ := List.mem_map.mp he
      have hu : n = u := congrArg Prod.fst hj'
      have hv : j = v := congrArg Prod.snd hj'
      subst u
      subst v
      obtain ⟨q, hq⟩ := forestRoots_zip_exists children (n + 1) j hj
      have hmem := (List.mem_zip hq).2
      have hb := forestRoots_bounds children (n + 1) j hj
      have hc := grammar_production_compatible C p
      refine ⟨(certificateGrammar C).label p, q.1, ?_, ?_, ?_, ?_⟩
      · simp [Trees.Grammar.labels_cons]
      · exact liftChild j q.1 hb.1 hb.2 (forestRoots_label_at children (n + 1) j q hq)
      · exact hc.1.2.2.1 q hmem
      · exact hc.2.2 q hmem
    · obtain ⟨a, b, ha, hb, hc, hd⟩ := ihc (n + 1) u v he
      have hh := forestPairs_bounds children (n + 1) u v he
      exact ⟨a, b, liftChild u a hh.1 (by omega) ha,
        liftChild v b (by omega) hh.2.2 hb, hc, hd⟩
    · obtain ⟨a, b, ha, hb, hc, hd⟩ := ihr (n + 1 + forestSize children) u v he
      have hh := forestPairs_bounds rest (n + 1 + forestSize children) u v he
      exact ⟨a, b, liftRest u a hh.1 ha, liftRest v b (by omega) hb, hc, hd⟩

#print axioms forestRoots_zip_exists
#print axioms forestPairs_labels_compatible

/-- Compatibility at finite preorder vertices. -/
theorem acceptedPairs_compatible (d : AcceptedDerivation C)
    (u v : Fin (forestSize d.tree))
    (he : (u.val, v.val) ∈ forestPairs d.tree 0) :
    ChildCompatible (vertexLabel d u).val (vertexLabel d v).val ∧
      C.EdgeCompatible (vertexLabel d u).val (vertexLabel d v).val := by
  obtain ⟨a, b, ha, hb, hc, hd⟩ :=
    forestPairs_labels_compatible d.tree 0 u.val v.val he
  have hu : ((certificateGrammar C).labels d.tree)[u.val]? =
      some (vertexLabel d u) := by
    simp [vertexLabel, List.getElem?_eq_getElem, u.isLt]
  have hv : ((certificateGrammar C).labels d.tree)[v.val]? =
      some (vertexLabel d v) := by
    simp [vertexLabel, List.getElem?_eq_getElem, v.isLt]
  rw [Nat.sub_zero, hu] at ha
  rw [Nat.sub_zero, hv] at hb
  have ea := Option.some.inj ha
  have eb := Option.some.inj hb
  rw [ea, eb]
  exact ⟨hc, hd⟩

/-- The color of a directed edge is uniquely prescribed by its child. -/
theorem acceptedPair_color (d : AcceptedDerivation C)
    (u v : Fin (forestSize d.tree))
    (he : (u.val, v.val) ∈ forestPairs d.tree 0) :
    ∃ e : L.E, vertexParentColor d v = some e ∧
      s(vertexType d u, vertexType d v) = L.ends e :=
  (acceptedPairs_compatible d u v he).1

/-- Finite directed edge occurrences, retaining the original list multiplicities. -/
def acceptedPairOccurrences (d : AcceptedDerivation C) :=
  (forestPairs d.tree 0).attach

/-- Recover a typed edge from an enumerated occurrence. -/
noncomputable def typedPair (d : AcceptedDerivation C)
    (p : {p : ℕ × ℕ // p ∈ forestPairs d.tree 0}) :
    L.E × Sym2 (Fin (forestSize d.tree)) := by
  have hb := forestPairs_bounds d.tree 0 p.val.1 p.val.2 p.property
  let u : Fin (forestSize d.tree) := ⟨p.val.1, by omega⟩
  let v : Fin (forestSize d.tree) := ⟨p.val.2, by omega⟩
  exact (Classical.choose (acceptedPair_color d u v p.property), s(u, v))

/-- The reconstructed tree retains one typed edge per directed occurrence. -/
noncomputable def acceptedTreeEdges (d : AcceptedDerivation C) :
    Multiset (L.E × Sym2 (Fin (forestSize d.tree))) :=
  ((acceptedPairOccurrences d).map (typedPair d) : List _)

/-- Every reconstructed edge has legal endpoint types. -/
theorem typedPair_legal (d : AcceptedDerivation C)
    (p : {p : ℕ × ℕ // p ∈ forestPairs d.tree 0}) :
    Sym2.map (vertexType d) (typedPair d p).2 = L.ends (typedPair d p).1 := by
  unfold typedPair
  exact (Classical.choose_spec (acceptedPair_color d _ _ p.property)).2

theorem acceptedTreeEdges_legal (d : AcceptedDerivation C) :
    ∀ p ∈ acceptedTreeEdges d,
      Sym2.map (vertexType d) p.2 = L.ends p.1 := by
  intro p hp
  change p ∈ (acceptedPairOccurrences d).map (typedPair d) at hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact typedPair_legal d q

#print axioms acceptedPairs_compatible
#print axioms acceptedPair_color
#print axioms typedPair_legal
#print axioms acceptedTreeEdges_legal

/-- The unordered endpoints of an occurrence are its finite preorder indices. -/
theorem typedPair_endpoints (d : AcceptedDerivation C)
    (p : {p : ℕ × ℕ // p ∈ forestPairs d.tree 0}) :
    ∃ u v : Fin (forestSize d.tree), u.val = p.val.1 ∧
      v.val = p.val.2 ∧ (typedPair d p).2 = s(u, v) := by
  have hb := forestPairs_bounds d.tree 0 p.val.1 p.val.2 p.property
  exact ⟨⟨p.val.1, by omega⟩, ⟨p.val.2, by omega⟩, rfl, rfl, rfl⟩

/-- The reconstructed tree has no loops. -/
theorem acceptedTreeEdges_noDiag (d : AcceptedDerivation C) :
    ∀ p ∈ acceptedTreeEdges d, ¬ p.2.IsDiag := by
  intro p hp
  change p ∈ (acceptedPairOccurrences d).map (typedPair d) at hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨u, v, hu, hv, he⟩ := typedPair_endpoints d q
  have hb := forestPairs_bounds d.tree 0 q.val.1 q.val.2 q.property
  have hn : u ≠ v := by
    intro h
    have hh := congrArg Fin.val h
    omega
  rw [he]
  simpa using hn

/-- Forward orientation makes unordered endpoint recovery injective. -/
theorem typedPair_pair_injective (d : AcceptedDerivation C) :
    Function.Injective (fun p : {p : ℕ × ℕ // p ∈ forestPairs d.tree 0} =>
      (typedPair d p).2) := by
  intro p q h
  obtain ⟨u, v, hu, hv, hp⟩ := typedPair_endpoints d p
  obtain ⟨a, b, ha, hb, hq⟩ := typedPair_endpoints d q
  have h₁ := forestPairs_bounds d.tree 0 p.val.1 p.val.2 p.property
  have h₂ := forestPairs_bounds d.tree 0 q.val.1 q.val.2 q.property
  change (typedPair d p).2 = (typedPair d q).2 at h
  rw [hp, hq] at h
  rcases Sym2.eq_iff.mp h with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · apply Subtype.ext
    exact Prod.ext (hu.symm.trans ((congrArg Fin.val h₃).trans ha))
      (hv.symm.trans ((congrArg Fin.val h₄).trans hb))
  · have h₅ := congrArg Fin.val h₃
    have h₆ := congrArg Fin.val h₄
    omega

/-- A list with distinct images has distinct elements. -/
private theorem nodup_of_map_nodup_local {X Y : Type*} (f : X → Y)
    (l : List X) (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun hm => h.1 (List.mem_map.mpr ⟨a, hm, rfl⟩), ih h.2⟩

/-- No unordered pair occurs twice, even across different colors. -/
theorem acceptedTreeEdges_pairs_nodup (d : AcceptedDerivation C) :
    ((acceptedTreeEdges d).map Prod.snd).Nodup := by
  classical
  have hn := nodup_of_map_nodup_local Prod.snd (forestPairs d.tree 0)
    (forestPairs_targets_nodup d.tree 0)
  have hatt : (acceptedPairOccurrences d).Nodup := by
    unfold acceptedPairOccurrences
    simpa using hn
  change (((acceptedPairOccurrences d : Multiset _).map (typedPair d)).map Prod.snd).Nodup
  rw [Multiset.map_map]
  apply nodup_map_on
  · exact hatt
  · intro x hx y hy he
    exact typedPair_pair_injective d he

/-- The typed tree is simple. -/
theorem acceptedTreeEdges_simple (d : AcceptedDerivation C) :
    (mk' (vertexType d) (acceptedTreeEdges d)).IsSimple :=
  ⟨acceptedTreeEdges_pairs_nodup d, acceptedTreeEdges_noDiag d⟩

/-- The underlying graph of the typed tree is the certified preorder tree. -/
theorem acceptedTreeEdges_underlying (d : AcceptedDerivation C) :
    underlying (vertexType d) (acceptedTreeEdges d) = acceptedGraph d := by
  classical
  ext u v
  rw [show (underlying (vertexType d) (acceptedTreeEdges d)).Adj u v ↔
    (mk' (vertexType d) (acceptedTreeEdges d)).Adj u v from
      underlying_adj_iff (mk' (vertexType d) (acceptedTreeEdges d)) u v]
  constructor
  · rintro ⟨_, p, hp, he⟩
    change p ∈ (acceptedPairOccurrences d).map (typedPair d) at hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨a, b, ha, hb, hq⟩ := typedPair_endpoints d q
    rw [hq] at he
    change (u.val, v.val) ∈ forestPairs d.tree 0 ∨
      (v.val, u.val) ∈ forestPairs d.tree 0
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · left
      rw [← h₁, ← h₂, ha, hb]
      exact q.property
    · right
      rw [← h₂, ← h₁, ha, hb]
      exact q.property
  · intro h
    change (u.val, v.val) ∈ forestPairs d.tree 0 ∨
      (v.val, u.val) ∈ forestPairs d.tree 0 at h
    have aux (a b : Fin (forestSize d.tree))
        (he : (a.val, b.val) ∈ forestPairs d.tree 0) :
        ∃ p ∈ acceptedTreeEdges d, p.2 = s(a, b) := by
      let q : {p : ℕ × ℕ // p ∈ forestPairs d.tree 0} := ⟨(a.val, b.val), he⟩
      refine ⟨typedPair d q, ?_, ?_⟩
      · change typedPair d q ∈ (acceptedPairOccurrences d).map (typedPair d)
        exact List.mem_map.mpr ⟨q, by simp [acceptedPairOccurrences], rfl⟩
      · rfl
    rcases h with h | h
    · have hb := forestPairs_bounds d.tree 0 u.val v.val h
      refine ⟨?_, aux u v h⟩
      intro he
      rw [he] at hb
      omega
    · have hb := forestPairs_bounds d.tree 0 v.val u.val h
      refine ⟨?_, ?_⟩
      · intro he
        rw [he] at hb
        omega
      · obtain ⟨p, hp, he⟩ := aux v u h
        exact ⟨p, hp, he.trans Sym2.eq_swap⟩

 theorem acceptedTreeEdges_isTree (d : AcceptedDerivation C) :
    (underlying (vertexType d) (acceptedTreeEdges d)).IsTree := by
  rw [acceptedTreeEdges_underlying]
  exact acceptedGraph_isTree d

#print axioms typedPair_endpoints
#print axioms acceptedTreeEdges_noDiag
#print axioms typedPair_pair_injective
#print axioms acceptedTreeEdges_pairs_nodup
#print axioms acceptedTreeEdges_simple
#print axioms acceptedTreeEdges_underlying
#print axioms acceptedTreeEdges_isTree

/-- The color chosen for an occurrence is exactly its child's parent color. -/
theorem typedPair_parentColor (d : AcceptedDerivation C)
    (p : {p : ℕ × ℕ // p ∈ forestPairs d.tree 0})
    (v : Fin (forestSize d.tree)) (hv : v.val = p.val.2) :
    vertexParentColor d v = some (typedPair d p).1 := by
  have hb := forestPairs_bounds d.tree 0 p.val.1 p.val.2 p.property
  let u' : Fin (forestSize d.tree) := ⟨p.val.1, by omega⟩
  let v' : Fin (forestSize d.tree) := ⟨p.val.2, by omega⟩
  have he : v = v' := Fin.ext hv
  calc
    vertexParentColor d v = vertexParentColor d v' :=
      congrArg (vertexParentColor d) he
    _ = some (typedPair d p).1 := by
      exact (Classical.choose_spec (acceptedPair_color d u' v' p.property)).1

/-- The initial preorder vertex has no parent color. -/
theorem accepted_root_parentColor (d : AcceptedDerivation C) :
    vertexParentColor d ⟨0, accepted_size_pos d⟩ = none := by
  have h : (0, d.root) ∈ (forestRoots d.tree 0).zip [d.root] := by
    rw [treeRoots_eq]
    simp
  have hl := forestRoots_label_at d.tree 0 0 d.root h
  have hv : ((certificateGrammar C).labels d.tree)[0]? =
      some (vertexLabel d ⟨0, accepted_size_pos d⟩) := by
    simp [vertexLabel, List.getElem?_eq_getElem, accepted_size_pos d]
  rw [Nat.sub_zero, hv] at hl
  unfold vertexParentColor
  rw [Option.some.inj hl]
  exact d.root_accepts.1

/-- Each noninitial vertex has exactly one incoming occurrence. -/
theorem accepted_incoming_unique (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) (hv : v.val ≠ 0) :
    ∃! u : ℕ, (u, v.val) ∈ forestPairs d.tree 0 := by
  apply forestPairs_parent_exists_unique d.tree 0 v.val
  · omega
  · simpa using v.isLt
  · rw [treeRoots_eq]
    simpa using hv

/-- No occurrence enters the initial vertex. -/
theorem accepted_no_incoming_root (d : AcceptedDerivation C) (u : ℕ) :
    (u, 0) ∉ forestPairs d.tree 0 := by
  intro h
  have hb := forestPairs_bounds d.tree 0 u 0 h
  omega

#print axioms typedPair_parentColor
#print axioms accepted_root_parentColor
#print axioms accepted_incoming_unique
#print axioms accepted_no_incoming_root

/-- The ordered list of outgoing targets at a preorder index. -/
def outgoingTargets {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n u : ℕ) : List ℕ :=
  ((forestPairs d n).filter fun p => p.1 == u).map Prod.snd

private theorem outgoing_filter_empty (xs : List (ℕ × ℕ)) (u : ℕ)
    (h : ∀ p ∈ xs, p.1 ≠ u) :
    (xs.filter fun p => p.1 == u) = [] := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (List.mem_cons_self _ _)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp [hp, ht]

private theorem outgoing_root_filter (xs : List ℕ) (n u : ℕ) :
    (((xs.map fun j => (n, j)).filter fun p => p.1 == u).map Prod.snd) =
      if n = u then xs else [] := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    by_cases h : n = u
    · subst n
      simp only [if_pos rfl] at ih
      simp [ih]
    · simp [h, ih]

/-- At the first vertex, outgoing targets are exactly the child roots. -/
theorem outgoingTargets_root (p : Production C)
    (children : (certificateGrammar C).Derivation ((certificateGrammar C).rhs p))
    {qs : List (TreeState L)} (rest : (certificateGrammar C).Derivation qs)
    (n : ℕ) :
    outgoingTargets (.cons p children rest) n n = forestRoots children (n + 1) := by
  have hc : ∀ z ∈ forestPairs children (n + 1), z.1 ≠ n := by
    intro z hz
    have hb := forestPairs_bounds children (n + 1) z.1 z.2 hz
    omega
  have hr : ∀ z ∈ forestPairs rest (n + 1 + forestSize children), z.1 ≠ n := by
    intro z hz
    have hb := forestPairs_bounds rest (n + 1 + forestSize children) z.1 z.2 hz
    omega
  simp only [outgoingTargets, forestPairs, List.filter_append, List.map_append]
  change _ ++ ((forestPairs children (n + 1)).filter fun z => z.1 == n).map Prod.snd ++
    ((forestPairs rest (n + 1 + forestSize children)).filter fun z => z.1 == n).map Prod.snd = _
  rw [outgoing_filter_empty _ _ hc, outgoing_filter_empty _ _ hr, outgoing_root_filter]
  simp

/-- Inside the child forest, outgoing targets are unchanged. -/
theorem outgoingTargets_child (p : Production C)
    (children : (certificateGrammar C).Derivation ((certificateGrammar C).rhs p))
    {qs : List (TreeState L)} (rest : (certificateGrammar C).Derivation qs)
    (n u : ℕ) (hu : n < u) (hv : u < n + 1 + forestSize children) :
    outgoingTargets (.cons p children rest) n u = outgoingTargets children (n + 1) u := by
  have hr : ∀ z ∈ forestPairs rest (n + 1 + forestSize children), z.1 ≠ u := by
    intro z hz
    have hb := forestPairs_bounds rest (n + 1 + forestSize children) z.1 z.2 hz
    omega
  have hn : n ≠ u := by omega
  simp only [outgoingTargets, forestPairs, List.filter_append, List.map_append]
  change _ ++ _ ++ ((forestPairs rest (n + 1 + forestSize children)).filter fun z => z.1 == u).map Prod.snd = _
  rw [outgoing_filter_empty _ _ hr, outgoing_root_filter]
  simp [hn]

/-- Inside the remaining forest, outgoing targets are unchanged. -/
theorem outgoingTargets_rest (p : Production C)
    (children : (certificateGrammar C).Derivation ((certificateGrammar C).rhs p))
    {qs : List (TreeState L)} (rest : (certificateGrammar C).Derivation qs)
    (n u : ℕ) (hu : n + 1 + forestSize children ≤ u) :
    outgoingTargets (.cons p children rest) n u = outgoingTargets rest (n + 1 + forestSize children) u := by
  have hc : ∀ z ∈ forestPairs children (n + 1), z.1 ≠ u := by
    intro z hz
    have hb := forestPairs_bounds children (n + 1) z.1 z.2 hz
    omega
  have hn : n ≠ u := by omega
  simp only [outgoingTargets, forestPairs, List.filter_append, List.map_append]
  change _ ++ ((forestPairs children (n + 1)).filter fun z => z.1 == u).map Prod.snd ++ _ = _
  rw [outgoing_filter_empty _ _ hc, outgoing_root_filter]
  simp [hn, forestSize]

#print axioms outgoingTargets_root
#print axioms outgoingTargets_child
#print axioms outgoingTargets_rest

/-- The ordered child labels at the roots of a forest. -/
private theorem map_zip_labels (xs : List ℕ) (qs : List (TreeState L))
    (f : ℕ → Option (LocalLabel.Alphabet L))
    (hlen : xs.length = qs.length)
    (h : ∀ j q, (j,q) ∈ xs.zip qs → f j = some q.1) :
    xs.map f = qs.map (fun q => some q.1) := by
  induction xs generalizing qs with
  | nil => cases qs with
    | nil => rfl
    | cons q qs => simp at hlen
  | cons j js ih =>
    cases qs with
    | nil => simp at hlen
    | cons q qs =>
      have hh := h j q (List.mem_cons_self _ _)
      have ht := ih qs (by simpa using hlen)
        (fun k r hr => h k r (List.mem_cons_of_mem _ hr))
      simp only [List.map_cons, hh, ht]

 theorem forestRoots_labels_ordered {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n : ℕ) :
    (forestRoots d n).map (fun j => ((certificateGrammar C).labels d)[j-n]?) =
      qs.map (fun q => some q.1) := by
  apply map_zip_labels
  · exact forestRoots_length d n
  · intro j q h
    exact forestRoots_label_at d n j q h

/-- Ordered outgoing labels at any production occurrence. -/
theorem outgoingTargets_labels {qs : List (TreeState L)}
    (d : (certificateGrammar C).Derivation qs) (n u : ℕ)
    (p : Production C) (hu : n ≤ u) (hv : u < n + forestSize d)
    (hp : ((certificateGrammar C).productions d)[u-n]? = some p) :
    (outgoingTargets d n u).map (fun j => ((certificateGrammar C).labels d)[j-n]?) =
      ((certificateGrammar C).rhs p).map (fun q => some q.1) := by
  induction d generalizing n u p with
  | nil => simp [forestSize] at hv; omega
  | cons r children rest ihc ihr =>
    have liftChild (j : ℕ) (hj : n+1 ≤ j) (hk : j < n+1+forestSize children) :
        ((certificateGrammar C).labels (.cons r children rest))[j-n]? =
        ((certificateGrammar C).labels children)[j-(n+1)]? := by
      have hi : j-n = (j-(n+1))+1 := by omega
      rw [hi, Trees.Grammar.labels_cons, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by change _ < forestSize children; omega)]
    have liftRest (j : ℕ) (hj : n+1+forestSize children ≤ j) :
        ((certificateGrammar C).labels (.cons r children rest))[j-n]? =
        ((certificateGrammar C).labels rest)[j-(n+1+forestSize children)]? := by
      have hi : j-n = (forestSize children + (j-(n+1+forestSize children)))+1 := by omega
      rw [hi, Trees.Grammar.labels_cons, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by change forestSize children ≤ _; omega)]
      congr 1
      change forestSize children + _ - forestSize children = _
      omega
    by_cases hroot : u = n
    · subst u
      simp [Trees.Grammar.productions_cons] at hp
      subst p
      rw [outgoingTargets_root]
      calc
        _ = (forestRoots children (n+1)).map (fun j => ((certificateGrammar C).labels children)[j-(n+1)]?) := by
          apply List.map_congr_left
          intro j hj
          have hb := forestRoots_bounds children (n+1) j hj
          exact liftChild j hb.1 hb.2
        _ = _ := forestRoots_labels_ordered children (n+1)
    · by_cases hc : u < n+1+forestSize children
      · have hi : u-n = (u-(n+1))+1 := by omega
        rw [hi, Trees.Grammar.productions_cons, List.getElem?_cons_succ,
          List.getElem?_append_left (by rw [forestProductions_length]; omega)] at hp
        rw [outgoingTargets_child r children rest n u (by omega) hc]
        calc
          _ = (outgoingTargets children (n+1) u).map (fun j => ((certificateGrammar C).labels children)[j-(n+1)]?) := by
            apply List.map_congr_left
            intro j hj
            obtain ⟨z,hz,hj'⟩ := List.mem_map.mp hj
            have hz' := (List.mem_filter.mp hz).1
            have hb := forestPairs_bounds children (n+1) z.1 z.2 hz'
            rw [← hj']
            exact liftChild _ (by omega) hb.2.2
          _ = _ := ihc (n+1) u p (by omega) (by omega) hp
      · have hi : u-n = (forestSize children + (u-(n+1+forestSize children)))+1 := by omega
        rw [hi, Trees.Grammar.productions_cons, List.getElem?_cons_succ,
          List.getElem?_append_right (by rw [forestProductions_length]; omega), forestProductions_length] at hp
        have hs : forestSize children + (u-(n+1+forestSize children)) - forestSize children = u-(n+1+forestSize children) := by omega
        rw [hs] at hp
        rw [outgoingTargets_rest r children rest n u (by omega)]
        have hsize := forestSize_cons r children rest
        calc
          _ = (outgoingTargets rest (n+1+forestSize children) u).map (fun j => ((certificateGrammar C).labels rest)[j-(n+1+forestSize children)]?) := by
            apply List.map_congr_left
            intro j hj
            obtain ⟨z,hz,hj'⟩ := List.mem_map.mp hj
            have hz' := (List.mem_filter.mp hz).1
            have hb := forestPairs_bounds rest (n+1+forestSize children) z.1 z.2 hz'
            rw [← hj']
            exact liftRest _ (by omega)
          _ = _ := ihr _ u p (by omega) (by omega) hp

#print axioms forestRoots_labels_ordered
#print axioms outgoingTargets_labels

/-- Read the parent color of an optional emitted label. -/
def emittedParentColor (a : Option (LocalLabel.Alphabet L)) : Option L.E :=
  a.bind (fun b => b.val.parentColor)

/-- The ordered list of child colors is the list prescribed by the production. -/
theorem outgoingTargets_colors (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) :
    (outgoingTargets d.tree 0 v.val).map
      (fun j => emittedParentColor (((certificateGrammar C).labels d.tree)[j]?)) =
    ((certificateGrammar C).rhs (vertexProduction d v)).map
      (fun q => q.1.val.parentColor) := by
  have hp : ((certificateGrammar C).productions d.tree)[v.val]? =
      some (vertexProduction d v) := by
    simp [vertexProduction, List.getElem?_eq_getElem,
      forestProductions_length, v.isLt]
  have h := outgoingTargets_labels d.tree 0 v.val (vertexProduction d v)
    (Nat.zero_le _) (by simpa using v.isLt) (by simpa using hp)
  have hh := congrArg (List.map (emittedParentColor (L := L))) h
  simpa [List.map_map, Function.comp_def, emittedParentColor] using hh

private theorem filter_map_length_eq {A B : Type*} (f : A → B)
    (test : B → Bool) (xs : List A) :
    ((xs.map f).filter test).length = (xs.filter (fun x => test (f x))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : test (f x) <;> simp [h, ih]

/-- The number of outgoing targets of a given color equals the RHS count. -/
theorem outgoingTargets_color_count (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) (e : L.E) :
    ((outgoingTargets d.tree 0 v.val).filter (fun j =>
      emittedParentColor (((certificateGrammar C).labels d.tree)[j]?) == some e)).length =
    (((certificateGrammar C).rhs (vertexProduction d v)).filter
      (fun q => q.1.val.parentColor = some e)).length := by
  have h := congrArg (fun xs : List (Option L.E) =>
    (xs.filter (fun c => c == some e)).length) (outgoingTargets_colors d v)
  dsimp only at h
  rw [filter_map_length_eq, filter_map_length_eq] at h
  have hpred : (fun q : TreeState L => q.1.val.parentColor == some e) =
      (fun q : TreeState L => decide (q.1.val.parentColor = some e)) := by
    funext q
    by_cases he : q.1.val.parentColor = some e
    · simp [he]
    · have hb : (q.1.val.parentColor == some e) = false := by
        cases hh : (q.1.val.parentColor == some e) with
        | false => rfl
        | true => exact False.elim (he (beq_iff_eq.mp hh))
      simp [hb, he]
  rw [hpred] at h
  exact h

#print axioms outgoingTargets_colors
#print axioms outgoingTargets_color_count

/-- Each typed occurrence contributes once at each of its directed endpoints. -/
theorem typedPair_smult (d : AcceptedDerivation C)
    (p : {p : ℕ × ℕ // p ∈ forestPairs d.tree 0})
    (v : Fin (forestSize d.tree)) :
    smult v (typedPair d p).2 =
      (if p.val.1 = v.val then 1 else 0) +
      (if p.val.2 = v.val then 1 else 0) := by
  obtain ⟨u, w, hu, hw, hp⟩ := typedPair_endpoints d p
  rw [hp, smult_mk]
  have h₁ : u = v ↔ p.val.1 = v.val := by
    rw [← hu]
    exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  have h₂ : w = v ↔ p.val.2 = v.val := by
    rw [← hw]
    exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  rw [if_congr h₁ rfl rfl, if_congr h₂ rfl rfl]

/-- The color read from an emitted child label is the occurrence color. -/
theorem typedPair_emittedColor (d : AcceptedDerivation C)
    (p : {p : ℕ × ℕ // p ∈ forestPairs d.tree 0}) :
    emittedParentColor (((certificateGrammar C).labels d.tree)[p.val.2]?) =
      some (typedPair d p).1 := by
  have hb := forestPairs_bounds d.tree 0 p.val.1 p.val.2 p.property
  let v : Fin (forestSize d.tree) := ⟨p.val.2, by omega⟩
  have hv : ((certificateGrammar C).labels d.tree)[p.val.2]? =
      some (vertexLabel d v) := by
    simp [v, vertexLabel, List.getElem?_eq_getElem, show p.val.2 < forestSize d.tree by omega]
  rw [hv]
  exact typedPair_parentColor d p v rfl

/-- The local profile equals the parent indicator plus the enumerated child count. -/
theorem treeInc_eq_parent_add_outgoing (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) (e : L.E) :
    ((vertexLabel d v).val.treeInc e).val =
      parentInc (vertexLabel d v).val e +
      ((outgoingTargets d.tree 0 v.val).filter (fun j =>
        emittedParentColor (((certificateGrammar C).labels d.tree)[j]?) == some e)).length := by
  rw [outgoingTargets_color_count]
  rw [vertexLabel_eq_production, grammar_label_eq]
  exact (vertexProduction_compatible d v).1.2.2.2.1 e

#print axioms typedPair_smult
#print axioms typedPair_emittedColor
#print axioms treeInc_eq_parent_add_outgoing

/-- Split a colored incidence sum into its two directed endpoint counts. -/
private theorem split_colored_sum {X : Type*} (m : Multiset X)
    (color : X → L.E) (weight : X → ℕ) (src dst : X → ℕ)
    (e : L.E) (j : ℕ)
    (hw : ∀ x, weight x = (if src x = j then 1 else 0) +
      (if dst x = j then 1 else 0)) :
    ((m.filter (fun x => color x = e)).map weight).sum =
      (m.filter (fun x => color x = e ∧ src x = j)).card +
      (m.filter (fun x => color x = e ∧ dst x = j)).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    by_cases hc : color x = e <;>
      by_cases hs : src x = j <;> by_cases ht : dst x = j <;>
      simp only [Multiset.filter_cons, hc, hs, ht,
        true_and, false_and, and_false, and_true, if_true, if_false,
        zero_add, Multiset.map_add, Multiset.map_singleton,
        Multiset.sum_add, Multiset.sum_singleton, Multiset.card_add,
        Multiset.card_singleton] <;>
      rw [ih] <;>
      simp only [hw x, hs, ht, if_true, if_false] <;> omega

/-- The actual multigraph incidence is the sum of the two colored occurrence counts. -/
theorem acceptedTreeEdges_inc_counts (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) (e : L.E) :
    (mk' (vertexType d) (acceptedTreeEdges d)).inc e v =
      ((acceptedPairOccurrences d : Multiset _).filter
        (fun p => (typedPair d p).1 = e ∧ p.val.1 = v.val)).card +
      ((acceptedPairOccurrences d : Multiset _).filter
        (fun p => (typedPair d p).1 = e ∧ p.val.2 = v.val)).card := by
  classical
  unfold TGraph.inc acceptedTreeEdges
  change (Multiset.map (fun p => smult v p.2)
    (Multiset.filter (fun p => p.1 = e)
      (Multiset.map (typedPair d) (acceptedPairOccurrences d : Multiset _)))).sum = _
  rw [filter_map_color (typedPair d) _ (fun p => (typedPair d p).1)
    Prod.fst (fun _ => rfl) e, Multiset.map_map]
  exact split_colored_sum _ (fun p => (typedPair d p).1)
    (fun p => smult v (typedPair d p).2) (fun p => p.val.1)
    (fun p => p.val.2) e v.val (fun p => typedPair_smult d p v)

#print axioms acceptedTreeEdges_inc_counts

/-- Filtering twice is filtering by the conjunction of the tests. -/
private theorem filter_twice_local {A : Type*} (xs : List A) (p q : A → Bool) :
    ((xs.filter p).filter q) = xs.filter (fun x => p x && q x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, ih]

/-- The outgoing occurrence count is the enumerated child count. -/
theorem accepted_outgoing_count (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) (e : L.E) :
    ((acceptedPairOccurrences d : Multiset _).filter
      (fun p => (typedPair d p).1 = e ∧ p.val.1 = v.val)).card =
    ((outgoingTargets d.tree 0 v.val).filter (fun j =>
      emittedParentColor (((certificateGrammar C).labels d.tree)[j]?) == some e)).length := by
  classical
  let test : ℕ × ℕ → Bool := fun p =>
    (p.1 == v.val) && (emittedParentColor (((certificateGrammar C).labels d.tree)[p.2]?) == some e)
  have hm : (acceptedPairOccurrences d).map Subtype.val = forestPairs d.tree 0 := by
    simp [acceptedPairOccurrences]
  have h := filter_map_length_eq Subtype.val test (acceptedPairOccurrences d)
  rw [hm] at h
  have hp : (fun p : {p : ℕ × ℕ // p ∈ forestPairs d.tree 0} => test p.val) =
      (fun p => decide ((typedPair d p).1 = e ∧ p.val.1 = v.val)) := by
    funext p
    unfold test
    rw [typedPair_emittedColor]
    by_cases hc : (typedPair d p).1 = e <;> by_cases hs : p.val.1 = v.val <;>
      simp [hc, hs]
  rw [hp] at h
  change ((acceptedPairOccurrences d).filter (fun p => decide ((typedPair d p).1 = e ∧ p.val.1 = v.val))).length = _
  rw [← h]
  unfold outgoingTargets
  rw [filter_map_length_eq, filter_twice_local]

#print axioms accepted_outgoing_count

/-- A nodup multiset with a unique possible member has cardinality one. -/
private theorem card_unique_member_local {X : Type*} (m : Multiset X)
    (hn : m.Nodup) (x : X) (hx : x ∈ m)
    (hu : ∀ y ∈ m, y = x) : m.card = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp at hx
  | cons a m ih =>
    rw [Multiset.nodup_cons] at hn
    have ha := hu a (Multiset.mem_cons_self _ _)
    have hm : m = 0 := by
      by_contra hne
      obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne
      have he := hu b (Multiset.mem_cons_of_mem hb)
      exact hn.1 (by simpa [ha, he] using hb)
    simp [hm]

/-- The incoming colored count equals the prescribed parent indicator. -/
theorem accepted_incoming_count (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) (e : L.E) :
    ((acceptedPairOccurrences d : Multiset _).filter
      (fun p => (typedPair d p).1 = e ∧ p.val.2 = v.val)).card =
      parentInc (vertexLabel d v).val e := by
  classical
  let m := (acceptedPairOccurrences d : Multiset _).filter
    (fun p => (typedPair d p).1 = e ∧ p.val.2 = v.val)
  change m.card = _
  have hm : ∀ p ∈ m, (typedPair d p).1 = e ∧ p.val.2 = v.val := by
    intro p hp
    exact (Multiset.mem_filter.mp hp).2
  have hz : (∀ p, p ∉ m) → m.card = 0 := by
    intro h
    have he : m = 0 := by
      by_contra hne
      obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
      exact h p hp
    simp [he]
  change m.card = if vertexParentColor d v = some e then 1 else 0
  by_cases hc : vertexParentColor d v = some e
  · rw [if_pos hc]
    have hv : v.val ≠ 0 := by
      intro h
      have he : v = ⟨0, accepted_size_pos d⟩ := Fin.ext h
      rw [he, accepted_root_parentColor] at hc
      cases hc
    obtain ⟨u, hu, huniq⟩ := accepted_incoming_unique d v hv
    let p : {p : ℕ × ℕ // p ∈ forestPairs d.tree 0} := ⟨(u, v.val), hu⟩
    have hcol : (typedPair d p).1 = e := by
      have h := typedPair_parentColor d p v rfl
      rw [hc] at h
      exact (Option.some.inj h).symm
    have hp : p ∈ m := by
      apply Multiset.mem_filter.mpr
      constructor
      · change p ∈ acceptedPairOccurrences d
        simp [acceptedPairOccurrences]
      · exact ⟨hcol, rfl⟩
    apply card_unique_member_local m _ p hp
    · intro q hq
      have ht := (hm q hq).2
      apply Subtype.ext
      apply Prod.ext
      · apply huniq q.val.1
        rw [← ht]
        exact q.property
      · exact ht
    · apply Multiset.nodup_of_le (Multiset.filter_le _ _)
      have hn := nodup_of_map_nodup_local Prod.snd (forestPairs d.tree 0)
        (forestPairs_targets_nodup d.tree 0)
      change (acceptedPairOccurrences d).Nodup
      simpa [acceptedPairOccurrences] using hn
  · rw [if_neg hc]
    apply hz
    intro p hp
    obtain ⟨he, ht⟩ := hm p hp
    exact hc ((typedPair_parentColor d p v ht.symm).trans (congrArg some he))

/-- The reconstructed tree has exactly the prescribed local incidences. -/
theorem acceptedTreeEdges_inc_exact (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) (e : L.E) :
    (mk' (vertexType d) (acceptedTreeEdges d)).inc e v =
      ((vertexLabel d v).val.treeInc e).val := by
  rw [acceptedTreeEdges_inc_counts, accepted_outgoing_count,
    accepted_incoming_count, treeInc_eq_parent_add_outgoing]
  exact Nat.add_comm _ _

#print axioms accepted_incoming_count
#print axioms acceptedTreeEdges_inc_exact

/-- A predicate occurring at most once in a list identifies a unique index. -/
private theorem unique_filtered_index {A : Type*} (xs : List A)
    (P : A → Prop) [DecidablePred P]
    (h : (xs.filter fun a => P a).length ≤ 1)
    (i j : Fin xs.length) (hi : P (xs.get i)) (hj : P (xs.get j)) : i = j := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    refine Fin.ext ?_
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        have ha : P a := by simpa using hi
        have hb : P (xs.get j) := by simpa using hj
        have hm : xs.get j ∈ xs.filter (fun a => P a) :=
          List.mem_filter.mpr ⟨List.get_mem xs j.val j.isLt, by simpa using hb⟩
        have hp : 0 < (xs.filter fun a => P a).length := by
          cases he : xs.filter (fun a => P a) with
          | nil => simp [he] at hm
          | cons b bs => simp
        simp only [List.filter_cons, show decide (P a) = true from by simp [ha], if_true, List.length_cons] at h
        omega
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have ha : P a := by simpa using hj
        have hb : P (xs.get i) := by simpa using hi
        have hm : xs.get i ∈ xs.filter (fun a => P a) :=
          List.mem_filter.mpr ⟨List.get_mem xs i.val i.isLt, by simpa using hb⟩
        have hp : 0 < (xs.filter fun a => P a).length := by
          cases he : xs.filter (fun a => P a) with
          | nil => simp [he] at hm
          | cons b bs => simp
        simp only [List.filter_cons, show decide (P a) = true from by simp [ha], if_true, List.length_cons] at h
        omega
      | succ j =>
        have ht : (xs.filter fun a => P a).length ≤ 1 := by
          by_cases ha : P a
          · simp only [List.filter_cons, show decide (P a) = true from by simp [ha], if_true, List.length_cons] at h
            omega
          · simpa only [List.filter_cons, show (decide (P a) = true) = False from by simp [ha], if_false] using h
        have he := ih ht i j (by simpa using hi) (by simpa using hj)
        exact congrArg (fun k : Fin xs.length => k.val + 1) he

/-- Every active mark is carried by an indexed vertex. -/
theorem accepted_mark_vertex_exists (d : AcceptedDerivation C) (m : Mark L)
    (hm : C.active m) : ∃ v : Fin (forestSize d.tree),
      m ∈ (vertexLabel d v).val.marks := by
  obtain ⟨a, ha, ham⟩ := (accepted_marks_iff d m).mp hm
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
  exact ⟨i, by simpa only [vertexLabel, hi] using ham⟩

/-- Two indexed vertices carrying the same mark coincide. -/
theorem accepted_mark_vertex_unique (d : AcceptedDerivation C) (m : Mark L)
    (v w : Fin (forestSize d.tree))
    (hv : m ∈ (vertexLabel d v).val.marks)
    (hw : m ∈ (vertexLabel d w).val.marks) : v = w := by
  exact unique_filtered_index ((certificateGrammar C).labels d.tree)
    (fun a => m ∈ a.val.marks) (accepted_mark_count_le_one d m) v w hv hw

#print axioms accepted_mark_vertex_exists
#print axioms accepted_mark_vertex_unique


/-- Owner of an active mark; inactive marks use the root as a default. -/
noncomputable def acceptedOwner (d : AcceptedDerivation C) (m : Mark L) :
    Fin (forestSize d.tree) := by
  classical
  exact if h : C.active m then Classical.choose (accepted_mark_vertex_exists d m h)
    else ⟨0, accepted_size_pos d⟩

theorem acceptedOwner_mem (d : AcceptedDerivation C) (m : Mark L)
    (hm : C.active m) : m ∈ (vertexLabel d (acceptedOwner d m)).val.marks := by
  classical
  unfold acceptedOwner
  rw [dif_pos hm]
  exact Classical.choose_spec (accepted_mark_vertex_exists d m hm)

theorem accepted_uniqueOwners (d : AcceptedDerivation C) :
    UniqueOwners (fun v => (vertexLabel d v).val)
      (fun e i => (e, i) ∈ C.1) (acceptedOwner d) := by
  intro v m
  constructor
  · intro hm
    have ha := ((vertexLabel_compatible d v).1 m hm).1
    exact ⟨ha, accepted_mark_vertex_unique d m _ _ (acceptedOwner_mem d m ha) hm⟩
  · rintro ⟨ha, he⟩
    rw [← he]
    exact acceptedOwner_mem d m ha

theorem acceptedOwner_block_iff (d : AcceptedDerivation C) (m n : Mark L)
    (hm : C.active m) (hn : C.active n) :
    acceptedOwner d m = acceptedOwner d n ↔ C.block m = C.block n := by
  have hmem := acceptedOwner_mem d m hm
  have hnmem := acceptedOwner_mem d n hn
  constructor
  · intro he
    rw [← he] at hnmem
    exact (RareConfig.same_block_of_marks
      (vertexLabel_compatible d (acceptedOwner d m)) hmem hnmem).symm
  · intro he
    have h := RareConfig.complete_block
      (vertexLabel_compatible d (acceptedOwner d m)) hmem hn he.symm
    exact accepted_mark_vertex_unique d n _ _ h hnmem

theorem acceptedOwner_type (d : AcceptedDerivation C) (m : Mark L)
    (hm : C.active m) : vertexType d (acceptedOwner d m) = C.endpointType m :=
  ((vertexLabel_compatible d (acceptedOwner d m)).1 m
    (acceptedOwner_mem d m hm)).2.symm

theorem accepted_marksMatch (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) : (vertexLabel d v).val.MarksMatch := by
  rw [vertexLabel_eq_production, grammar_label_eq]
  exact (vertexProduction_compatible d v).1.2.1

#print axioms acceptedOwner_mem
#print axioms accepted_uniqueOwners
#print axioms acceptedOwner_block_iff
#print axioms acceptedOwner_type
#print axioms accepted_marksMatch

/-- Equality of reconstructed rare pairs transports to equality of block pairs. -/
theorem acceptedRarePair_block_eq (d : AcceptedDerivation C)
    (e f : L.E) (i j : Fin (TGraph.switchThreshold L.Delta))
    (he : (e, i) ∈ C.1) (hf : (f, j) ∈ C.1)
    (h : rarePair (acceptedOwner d) e i = rarePair (acceptedOwner d) f j) :
    C.blockPair e i = C.blockPair f j := by
  have he0 : C.active (e, i, false) := he
  have he1 : C.active (e, i, true) := he
  have hf0 : C.active (f, j, false) := hf
  have hf1 : C.active (f, j, true) := hf
  unfold rarePair at h
  unfold RareConfig.blockPair
  rcases Sym2.eq_iff.mp h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Sym2.eq_iff.mpr (Or.inl
      ⟨(acceptedOwner_block_iff d _ _ he0 hf0).mp h0,
       (acceptedOwner_block_iff d _ _ he1 hf1).mp h1⟩)
  · exact Sym2.eq_iff.mpr (Or.inr
      ⟨(acceptedOwner_block_iff d _ _ he0 hf1).mp h0,
       (acceptedOwner_block_iff d _ _ he1 hf0).mp h1⟩)

/-- The rare configuration of an accepted derivation is globally valid. -/
theorem accepted_rareValid (d : AcceptedDerivation C) :
    RareValid (fun v => (vertexLabel d v).val)
      (fun e i => (e, i) ∈ C.1) (acceptedOwner d) := by
  refine ⟨accepted_uniqueOwners d, ?_, ?_, ?_, accepted_marksMatch d⟩
  · intro e i hi h
    have h0 : C.active (e, i, false) := hi
    have h1 : C.active (e, i, true) := hi
    exact d.config_valid.2.1 e i hi
      ((acceptedOwner_block_iff d _ _ h0 h1).mp h)
  · intro e i hi
    have h0 : C.active (e, i, false) := hi
    have h1 : C.active (e, i, true) := hi
    change s(vertexType d (acceptedOwner d (e, i, false)),
      vertexType d (acceptedOwner d (e, i, true))) = L.ends e
    rw [acceptedOwner_type d _ h0, acceptedOwner_type d _ h1]
    exact d.config_valid.2.2.1 e i hi
  · intro e i f j he hf h
    exact d.config_valid.2.2.2.1 e i f j he hf
      (acceptedRarePair_block_eq d e f i j he hf h)

theorem accepted_rareSmall (d : AcceptedDerivation C) :
    RareSmall (fun e i => (e, i) ∈ C.1) :=
  d.config_valid.1

#print axioms acceptedRarePair_block_eq
#print axioms accepted_rareValid
#print axioms accepted_rareSmall

/-- No reconstructed rare edge duplicates a tree edge, regardless of color. -/
theorem accepted_rareTreeDisjoint (d : AcceptedDerivation C) :
    RareTreeDisjoint (fun e i => (e, i) ∈ C.1)
      (acceptedOwner d) (acceptedTreeEdges d) := by
  intro p hp e i hi h
  change p ∈ (acceptedPairOccurrences d).map (typedPair d) at hp
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  obtain ⟨u, v, hu, hv, hq⟩ := typedPair_endpoints d q
  have he : (u.val, v.val) ∈ forestPairs d.tree 0 := by
    rw [hu, hv]
    exact q.property
  have hc := (acceptedPairs_compatible d u v he).2
  have h0 : C.active (e, i, false) := hi
  have h1 : C.active (e, i, true) := hi
  have hm0 := acceptedOwner_mem d (e, i, false) h0
  have hm1 := acceptedOwner_mem d (e, i, true) h1
  rw [hq] at h
  unfold rarePair at h
  rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha] at hm0
    rw [← hb] at hm1
    exact hc (e, i, false) hm0 (e, i, true) hm1 e i hi rfl
  · rw [← ha] at hm1
    rw [← hb] at hm0
    apply hc (e, i, true) hm1 (e, i, false) hm0 e i hi
    unfold RareConfig.blockPair
    exact Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩)

/-- The two reconstructed edge multisets have disjoint unordered pairs. -/
theorem accepted_rareEdges_tree_disjoint (d : AcceptedDerivation C) :
    ∀ p ∈ acceptedTreeEdges d,
      ∀ q ∈ rareEdges (fun e i => (e, i) ∈ C.1) (acceptedOwner d),
        p.2 ≠ q.2 :=
  rareEdges_tree_disjoint (accepted_rareTreeDisjoint d)

#print axioms accepted_rareTreeDisjoint
#print axioms accepted_rareEdges_tree_disjoint


/-- Rare edges of an accepted derivation. -/
def acceptedRareEdges (d : AcceptedDerivation C) :=
  rareEdges (fun e i => (e, i) ∈ C.1) (acceptedOwner d)

theorem acceptedRareEdges_legal (d : AcceptedDerivation C) :
    ∀ p ∈ acceptedRareEdges d,
      Sym2.map (vertexType d) p.2 = L.ends p.1 :=
  rareEdges_legal (accepted_rareValid d)

theorem acceptedRareEdges_inc_exact (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) (e : L.E) :
    (mk' (vertexType d) (acceptedRareEdges d)).inc e v =
      ((vertexLabel d v).val.rareInc e).val :=
  rareEdges_inc_exact (accepted_rareValid d) e v

/-- The protected graph consists of the tree and all rare edges. -/
def acceptedProtected (d : AcceptedDerivation C) :=
  mk' (vertexType d) (acceptedTreeEdges d + acceptedRareEdges d)

private theorem nodup_add_of_cross_ne {X : Type*} (A B : Multiset X)
    (ha : A.Nodup) (hb : B.Nodup)
    (hc : ∀ x ∈ A, ∀ y ∈ B, x ≠ y) : (A + B).Nodup := by
  induction A using Multiset.induction_on with
  | empty => simpa using hb
  | cons a A ih =>
    rw [Multiset.nodup_cons] at ha
    rw [Multiset.cons_add, Multiset.nodup_cons]
    constructor
    · intro hm
      rcases Multiset.mem_add.mp hm with hm | hm
      · exact ha.1 hm
      · exact hc a (Multiset.mem_cons_self _ _) a hm rfl
    · exact ih ha.2 (fun x hx y hy => hc x (Multiset.mem_cons_of_mem hx) y hy)

theorem acceptedProtected_simple (d : AcceptedDerivation C) :
    (acceptedProtected d).IsSimple := by
  classical
  constructor
  · change ((acceptedTreeEdges d + acceptedRareEdges d).map Prod.snd).Nodup
    rw [Multiset.map_add]
    apply nodup_add_of_cross_ne
    · exact acceptedTreeEdges_pairs_nodup d
    · exact rareEdges_pairs_nodup (accepted_rareValid d)
    · intro x hx y hy hxy
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hy
      exact accepted_rareEdges_tree_disjoint d p hp q hq hxy
  · intro p hp
    change p ∈ acceptedTreeEdges d + acceptedRareEdges d at hp
    rcases Multiset.mem_add.mp hp with hp | hp
    · exact acceptedTreeEdges_noDiag d p hp
    · exact rareEdges_noDiag (accepted_rareValid d) p hp

theorem acceptedProtected_legal (d : AcceptedDerivation C) :
    ∀ p ∈ (acceptedProtected d).edges, (acceptedProtected d).LegalEdge p := by
  intro p hp
  change p ∈ acceptedTreeEdges d + acceptedRareEdges d at hp
  change Sym2.map (vertexType d) p.2 = L.ends p.1
  rcases Multiset.mem_add.mp hp with hp | hp
  · exact acceptedTreeEdges_legal d p hp
  · exact acceptedRareEdges_legal d p hp

theorem acceptedProtected_inc_exact (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) (e : L.E) :
    (acceptedProtected d).inc e v =
      ((vertexLabel d v).val.treeInc e).val +
      ((vertexLabel d v).val.rareInc e).val := by
  unfold acceptedProtected
  rw [inc_add_edges, acceptedTreeEdges_inc_exact, acceptedRareEdges_inc_exact]

#print axioms acceptedRareEdges_legal
#print axioms acceptedRareEdges_inc_exact
#print axioms acceptedProtected_simple
#print axioms acceptedProtected_legal
#print axioms acceptedProtected_inc_exact

/-- Residual abundant incidence prescribed by the vertex label. -/
def acceptedResidual (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) (e : L.E) : ℕ :=
  ((vertexLabel d v).val.abundantInc e).val

theorem acceptedResidual_supported (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) (e : L.E)
    (h : acceptedResidual d v e ≠ 0) : vertexType d v ∈ L.ends e := by
  apply L.supported (vertexType d v) (vertexLabel d v).val.total
  · exact (vertexLabel d v).property
  · unfold LocalLabel.total
    unfold acceptedResidual at h
    omega

theorem acceptedResidual_rare_zero (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) (e : L.E)
    (i : Fin (TGraph.switchThreshold L.Delta)) (hi : (e, i) ∈ C.1) :
    acceptedResidual d v e = 0 :=
  RareConfig.rare_abundant_zero (vertexLabel_compatible d v) hi

theorem acceptedProtected_total (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) (e : L.E) :
    (acceptedProtected d).inc e v + acceptedResidual d v e =
      (vertexLabel d v).val.total e := by
  rw [acceptedProtected_inc_exact]
  rfl

theorem acceptedProtected_profile_ok (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) :
    (fun e => (acceptedProtected d).inc e v + acceptedResidual d v e) ∈
      L.Q (vertexType d v) := by
  have heq : (fun e => (acceptedProtected d).inc e v + acceptedResidual d v e) =
      (vertexLabel d v).val.total := by
    funext e
    exact acceptedProtected_total d v e
  rw [heq]
  exact (vertexLabel d v).property

#print axioms acceptedResidual_supported
#print axioms acceptedResidual_rare_zero
#print axioms acceptedProtected_total
#print axioms acceptedProtected_profile_ok

/-- A nonzero rare count witnesses an active slot of that color. -/
theorem acceptedRareEdges_active_of_nonzero (d : AcceptedDerivation C)
    (e : L.E) (h : ((acceptedRareEdges d).filter fun p => p.1 = e).card ≠ 0) :
    ∃ i : Fin (TGraph.switchThreshold L.Delta), (e, i) ∈ C.1 := by
  classical
  change ((rareEdges (fun e i => (e, i) ∈ C.1) (acceptedOwner d)).filter
    fun p => p.1 = e).card ≠ 0 at h
  rw [rareEdges_color_card] at h
  by_contra hn
  have hz : colorSlots (fun e i => (e, i) ∈ C.1) e = ∅ := by
    ext i
    have hi : (e, i) ∉ C.1 := fun hi => hn ⟨i, hi⟩
    simp [colorSlots, hi]
  rw [hz, Finset.card_empty] at h
  exact h rfl

theorem acceptedRareEdges_small (d : AcceptedDerivation C) (e : L.E) :
    IsRare L.Delta ((acceptedRareEdges d).filter fun p => p.1 = e).card ∧
      (((acceptedRareEdges d).filter fun p => p.1 = e).card ≠ 0 →
        ∀ v, acceptedResidual d v e = 0) := by
  constructor
  · exact rareEdges_color_small (accepted_rareSmall d) (acceptedOwner d) e
  · intro h v
    obtain ⟨i, hi⟩ := acceptedRareEdges_active_of_nonzero d e h
    exact acceptedResidual_rare_zero d v e i hi

/-- Weighted residual count at one endpoint type, on indexed vertices. -/
def acceptedTypedResidual (d : AcceptedDerivation C) (e : L.E) (t : L.T) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v => vertexType d v = t), acceptedResidual d v e

theorem acceptedTypedResidual_rare_zero (d : AcceptedDerivation C)
    (e : L.E) (t : L.T)
    (h : ((acceptedRareEdges d).filter fun p => p.1 = e).card ≠ 0) :
    acceptedTypedResidual d e t = 0 := by
  unfold acceptedTypedResidual
  apply Finset.sum_eq_zero
  intro v hv
  exact (acceptedRareEdges_small d e).2 h v

/-- Global arithmetic conditions, before rewriting them on label histograms. -/
def AcceptedBalances (d : AcceptedDerivation C) (rab : L.E → ℕ) : Prop :=
  (∀ e, rab e = 0 ∨ TGraph.switchThreshold L.Delta ≤ rab e) ∧
  (∀ (e : L.E) (t₁ t₂ : L.T), L.ends e = s(t₁, t₂) → t₁ ≠ t₂ →
    acceptedTypedResidual d e t₁ = rab e ∧ acceptedTypedResidual d e t₂ = rab e) ∧
  (∀ (e : L.E) (t : L.T), L.ends e = s(t, t) →
    acceptedTypedResidual d e t = 2 * rab e)

theorem accepted_rare_abundant_disjoint (d : AcceptedDerivation C)
    (rab : L.E → ℕ) (hb : AcceptedBalances d rab) (e : L.E)
    (h : ((acceptedRareEdges d).filter fun p => p.1 = e).card ≠ 0) :
    rab e = 0 := by
  have hex : ∃ a b : L.T, L.ends e = s(a, b) := by
    refine Sym2.inductionOn (L.ends e) ?_
    intro x y
    exact ⟨x, y, rfl⟩
  obtain ⟨t₁, t₂, ht⟩ := hex
  by_cases he : t₁ = t₂
  · subst t₂
    have hh := hb.2.2 e t₁ ht
    rw [acceptedTypedResidual_rare_zero d e t₁ h] at hh
    omega
  · have hh := (hb.2.1 e t₁ t₂ ht he).1
    rw [acceptedTypedResidual_rare_zero d e t₁ h] at hh
    exact hh.symm

#print axioms acceptedRareEdges_active_of_nonzero
#print axioms acceptedRareEdges_small
#print axioms acceptedTypedResidual_rare_zero
#print axioms accepted_rare_abundant_disjoint


/-- Weighted enumeration of a finite list by its label multiplicities. -/
private theorem sum_get_eq_count_local {A : Type*} [Fintype A] [DecidableEq A]
    (xs : List A) (w : A → ℕ) :
    (∑ i : Fin xs.length, w (xs.get i)) = ∑ a : A, xs.count a * w a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (∑ i : Fin (xs.length + 1), w ((x :: xs).get i)) = _
    rw [Fin.sum_univ_succ]
    change w x + (∑ i : Fin xs.length, w (xs.get i)) = _
    rw [ih]
    have hc (a : A) : (x :: xs).count a = (if a = x then 1 else 0) + xs.count a := by
      by_cases h : a = x
      · subst a
        simp [List.count_cons, Nat.add_comm]
      · have hx : x ≠ a := Ne.symm h
        simp [List.count_cons, h, hx]
    simp only [hc, Nat.add_mul, Finset.sum_add_distrib]
    simp

/-- Residual endpoint count as a linear function of the label histogram. -/
def histogramResidual (y : LocalLabel.Alphabet L → ℕ) (e : L.E) (t : L.T) : ℕ :=
  ∑ a : LocalLabel.Alphabet L, y a *
    (if a.val.atomType = t then (a.val.abundantInc e).val else 0)

/-- Projection from label multiplicities to original local profiles. -/
def histogramProfile (y : LocalLabel.Alphabet L → ℕ) : Histogram L :=
  fun p => ∑ a : LocalLabel.Alphabet L, y a *
    (if LocalLabel.toProfile a = p then 1 else 0)

theorem acceptedTypedResidual_eq_histogram (d : AcceptedDerivation C)
    (e : L.E) (t : L.T) :
    acceptedTypedResidual d e t = histogramResidual d.histogram e t := by
  classical
  unfold acceptedTypedResidual histogramResidual
  rw [Finset.sum_filter]
  exact sum_get_eq_count_local ((certificateGrammar C).labels d.tree)
    (fun a => if a.val.atomType = t then (a.val.abundantInc e).val else 0)

/-- Global balances expressed solely through the emitted histogram. -/
def HistogramBalances (y : LocalLabel.Alphabet L → ℕ) (rab : L.E → ℕ) : Prop :=
  (∀ e, rab e = 0 ∨ TGraph.switchThreshold L.Delta ≤ rab e) ∧
  (∀ (e : L.E) (t₁ t₂ : L.T), L.ends e = s(t₁, t₂) → t₁ ≠ t₂ →
    histogramResidual y e t₁ = rab e ∧ histogramResidual y e t₂ = rab e) ∧
  (∀ (e : L.E) (t : L.T), L.ends e = s(t, t) →
    histogramResidual y e t = 2 * rab e)

theorem acceptedBalances_iff_histogram (d : AcceptedDerivation C) (rab : L.E → ℕ) :
    AcceptedBalances d rab ↔ HistogramBalances d.histogram rab := by
  simp only [AcceptedBalances, HistogramBalances, acceptedTypedResidual_eq_histogram]

theorem acceptedProfile_eq_histogram (d : AcceptedDerivation C) (p : L.Profile) :
    (Finset.univ.filter (fun v : Fin (forestSize d.tree) =>
      LocalLabel.toProfile (vertexLabel d v) = p)).card = histogramProfile d.histogram p := by
  classical
  unfold histogramProfile
  have hc : (∑ v ∈ Finset.univ.filter (fun v : Fin (forestSize d.tree) =>
      LocalLabel.toProfile (vertexLabel d v) = p), (1 : ℕ)) =
      (Finset.univ.filter (fun v : Fin (forestSize d.tree) =>
        LocalLabel.toProfile (vertexLabel d v) = p)).card := by simp
  rw [← hc]
  rw [Finset.sum_filter]
  exact sum_get_eq_count_local ((certificateGrammar C).labels d.tree)
    (fun a => if LocalLabel.toProfile a = p then 1 else 0)

#print axioms acceptedTypedResidual_eq_histogram
#print axioms acceptedBalances_iff_histogram
#print axioms acceptedProfile_eq_histogram

/-- Equality of original profiles is exactly equality of type and total incidence. -/
theorem accepted_profile_predicate (d : AcceptedDerivation C)
    (v : Fin (forestSize d.tree)) (p : L.Profile) :
    (vertexType d v = p.1 ∧
      (fun e => (acceptedProtected d).inc e v + acceptedResidual d v e) =
        (p.2 : L.E → ℕ)) ↔ LocalLabel.toProfile (vertexLabel d v) = p := by
  have ht : (fun e => (acceptedProtected d).inc e v + acceptedResidual d v e) =
      (vertexLabel d v).val.total := funext (acceptedProtected_total d v)
  rw [ht]
  constructor
  · rintro ⟨ha, hb⟩
    cases p with
    | mk t q =>
      change (vertexLabel d v).val.atomType = t at ha
      cases ha
      have hq : (⟨(vertexLabel d v).val.total, (vertexLabel d v).property⟩ :
          {q // q ∈ L.Q (vertexLabel d v).val.atomType}) = q := Subtype.ext hb
      exact congrArg (fun q => (⟨(vertexLabel d v).val.atomType, q⟩ : L.Profile)) hq
  · intro h
    exact ⟨congrArg (fun p : L.Profile => p.1) h,
      congrArg (fun p : L.Profile => (p.2 : L.E → ℕ)) h⟩

/-- Assemble the certificate from the accepted tree and histogram balances. -/
def acceptedCertificate (d : AcceptedDerivation C) (rab : L.E → ℕ)
    (hb : HistogramBalances d.histogram rab) :
    Certificate L (histogramProfile d.histogram) := by
  classical
  have h := (acceptedBalances_iff_histogram d rab).2 hb
  refine {
    n := forestSize d.tree
    nonempty := accepted_size_pos d
    typing := vertexType d
    tree := acceptedTreeEdges d
    rare := acceptedRareEdges d
    b := acceptedResidual d
    rab := rab
    tree_isTree := acceptedTreeEdges_isTree d
    protected_simple := acceptedProtected_simple d
    protected_legal := acceptedProtected_legal d
    rare_small := acceptedRareEdges_small d
    abundant_big := h.1
    rare_abundant_disjoint := accepted_rare_abundant_disjoint d rab h
    stub_supported := acceptedResidual_supported d
    balance_het := h.2.1
    balance_hom := h.2.2
    profile_ok := acceptedProtected_profile_ok d
    hist_ok := ?_ }
  intro p
  rw [← acceptedProfile_eq_histogram d p]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact accepted_profile_predicate d v p

theorem certificate_of_accepted (d : AcceptedDerivation C) (rab : L.E → ℕ)
    (hb : HistogramBalances d.histogram rab) :
    HasCertificate L (histogramProfile d.histogram) :=
  ⟨acceptedCertificate d rab hb⟩

theorem realizable_of_accepted (d : AcceptedDerivation C) (rab : L.E → ℕ)
    (hb : HistogramBalances d.histogram rab) :
    Realizable L (histogramProfile d.histogram) :=
  realizable_of_certificate (histogramProfile d.histogram)
    (certificate_of_accepted d rab hb)

#print axioms accepted_profile_predicate
#print axioms acceptedCertificate
#print axioms certificate_of_accepted
#print axioms realizable_of_accepted

end ForestEnumeration

section ReverseEncoding
variable {L : LCS} {h : Histogram L}

/-- The profile prescribed by a certificate, before pairing abundant stubs. -/
def certificateTotal (c : Certificate L h) (v : Fin c.n) (e : L.E) : ℕ :=
  (mk' c.typing c.tree).inc e v + (mk' c.typing c.rare).inc e v + c.b v e

theorem certificateTotal_eq (c : Certificate L h) (v : Fin c.n) (e : L.E) :
    certificateTotal c v e = (mk' c.typing (c.tree + c.rare)).inc e v + c.b v e := by
  unfold certificateTotal
  rw [inc_add_edges]

theorem certificateTotal_valid (c : Certificate L h) (v : Fin c.n) :
    certificateTotal c v ∈ L.Q (c.typing v) := by
  have he : certificateTotal c v = fun e =>
      (mk' c.typing (c.tree + c.rare)).inc e v + c.b v e :=
    funext (certificateTotal_eq c v)
  rw [he]
  exact c.profile_ok v

theorem certificateTotal_sum_le (c : Certificate L h) (v : Fin c.n) :
    (∑ e : L.E, certificateTotal c v e) ≤ L.Delta := by
  classical
  unfold LCS.Delta
  exact le_trans
    (Finset.le_sup (f := fun q : L.E → ℕ => ∑ e : L.E, q e)
      (certificateTotal_valid c v))
    (Finset.le_sup (f := fun t : L.T => (L.Q t).sup fun q => ∑ e : L.E, q e)
      (Finset.mem_univ (c.typing v)))

theorem certificateTotal_le (c : Certificate L h) (v : Fin c.n) (e : L.E) :
    certificateTotal c v e ≤ L.Delta := by
  classical
  exact le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (certificateTotal c v i))
    (Finset.mem_univ e)) (certificateTotal_sum_le c v)

/-- The bounded alphabet data can be constructed for any choice of parent and marks.
    Their compatibility is established separately. -/
def certificateLabel (c : Certificate L h) (v : Fin c.n)
    (parent : Option L.E) (marks : Finset (Mark L)) : LocalLabel.Alphabet L := by
  let a : LocalLabel L := {
    atomType := c.typing v
    treeInc := fun e => ⟨(mk' c.typing c.tree).inc e v, by
      have hh := certificateTotal_le c v e
      unfold certificateTotal at hh
      omega⟩
    rareInc := fun e => ⟨(mk' c.typing c.rare).inc e v, by
      have hh := certificateTotal_le c v e
      unfold certificateTotal at hh
      omega⟩
    abundantInc := fun e => ⟨c.b v e, by
      have hh := certificateTotal_le c v e
      unfold certificateTotal at hh
      omega⟩
    parentColor := parent
    marks := marks }
  exact ⟨a, certificateTotal_valid c v⟩

theorem certificateLabel_total (c : Certificate L h) (v : Fin c.n)
    (parent : Option L.E) (marks : Finset (Mark L)) :
    (certificateLabel c v parent marks).val.total = certificateTotal c v := rfl

#print axioms certificateTotal_eq
#print axioms certificateTotal_valid
#print axioms certificateTotal_sum_le
#print axioms certificateTotal_le
#print axioms certificateLabel
#print axioms certificateLabel_total

/-- The rare edges of a fixed color, as a finite set of typed edges. -/
def certificateRareColor (c : Certificate L h) (e : L.E) :
    Finset (L.E × Sym2 (Fin c.n)) := by
  classical
  exact (c.rare.filter fun p => p.1 = e).toFinset

theorem certificateRare_nodup (c : Certificate L h) : c.rare.Nodup := by
  have hn := c.protected_simple.1
  change ((c.tree + c.rare).map Prod.snd).Nodup at hn
  have hr : (c.rare.map Prod.snd).Nodup :=
    Multiset.nodup_of_le (Multiset.map_le_map (show c.rare ≤ c.tree + c.rare from by simp)) hn
  suffices aux : ∀ m : Multiset (L.E × Sym2 (Fin c.n)),
      (m.map Prod.snd).Nodup → m.Nodup from aux c.rare hr
  intro m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    intro hr
    rw [Multiset.map_cons, Multiset.nodup_cons] at hr
    rw [Multiset.nodup_cons]
    exact ⟨fun ha => hr.1 (Multiset.mem_map.mpr ⟨a, ha, rfl⟩), ih hr.2⟩

theorem certificateRareColor_mem (c : Certificate L h) (e : L.E)
    (p : L.E × Sym2 (Fin c.n)) :
    p ∈ certificateRareColor c e ↔ p ∈ c.rare ∧ p.1 = e := by
  classical
  simp [certificateRareColor]

theorem certificateRareColor_card (c : Certificate L h) (e : L.E) :
    (certificateRareColor c e).card = (c.rare.filter fun p => p.1 = e).card := by
  classical
  unfold certificateRareColor
  apply Multiset.toFinset_card_of_nodup
  exact Multiset.nodup_of_le (Multiset.filter_le _ _) (certificateRare_nodup c)

theorem certificateRareColor_lt (c : Certificate L h) (e : L.E) :
    (certificateRareColor c e).card < TGraph.switchThreshold L.Delta := by
  rw [certificateRareColor_card]
  exact (c.rare_small e).1

/-- Enumerate each color independently, using only the initial segment of slots. -/
def certificateRareEnum (c : Certificate L h) (e : L.E) :
    {p // p ∈ certificateRareColor c e} ≃ Fin (certificateRareColor c e).card := by
  classical
  have hc : Fintype.card {p // p ∈ certificateRareColor c e} =
      (certificateRareColor c e).card := Fintype.card_coe _
  exact (Fintype.equivFin _).trans (Equiv.cast (congrArg Fin hc))

#print axioms certificateRare_nodup
#print axioms certificateRareColor_mem
#print axioms certificateRareColor_card
#print axioms certificateRareColor_lt
#print axioms certificateRareEnum

/-- Active slots are precisely the initial segment of the enumeration. -/
def certificateSlotActive (c : Certificate L h) (e : L.E)
    (i : Fin (TGraph.switchThreshold L.Delta)) : Prop :=
  i.val < (certificateRareColor c e).card

def certificateSlotEdge (c : Certificate L h) (e : L.E)
    (i : Fin (TGraph.switchThreshold L.Delta))
    (hi : certificateSlotActive c e i) : L.E × Sym2 (Fin c.n) :=
  ((certificateRareEnum c e).symm ⟨i.val, hi⟩).val

theorem certificateSlotEdge_mem (c : Certificate L h) (e : L.E)
    (i : Fin (TGraph.switchThreshold L.Delta)) (hi : certificateSlotActive c e i) :
    certificateSlotEdge c e i hi ∈ c.rare ∧ (certificateSlotEdge c e i hi).1 = e := by
  apply (certificateRareColor_mem c e _).mp
  exact ((certificateRareEnum c e).symm ⟨i.val, hi⟩).property

theorem certificateSlotEdge_injective (c : Certificate L h) (e : L.E)
    (i j : Fin (TGraph.switchThreshold L.Delta))
    (hi : certificateSlotActive c e i) (hj : certificateSlotActive c e j)
    (he : certificateSlotEdge c e i hi = certificateSlotEdge c e j hj) : i = j := by
  have hs : (certificateRareEnum c e).symm ⟨i.val, hi⟩ =
      (certificateRareEnum c e).symm ⟨j.val, hj⟩ := Subtype.ext he
  have hh := (certificateRareEnum c e).symm.injective hs
  apply Fin.ext
  exact congrArg (fun k : Fin (certificateRareColor c e).card => k.val) hh

private theorem certificatePair_exists (c : Certificate L h) (p : Sym2 (Fin c.n)) :
    ∃ a b : Fin c.n, p = s(a,b) := by
  refine Sym2.inductionOn p ?_
  intro a b
  exact ⟨a,b,rfl⟩

/-- Choose an orientation of each unordered pair, solely for naming its marks. -/
def certificatePairEnds (c : Certificate L h) (p : Sym2 (Fin c.n)) :
    Fin c.n × Fin c.n :=
  (Classical.choose (certificatePair_exists c p),
    Classical.choose (Classical.choose_spec (certificatePair_exists c p)))

theorem certificatePairEnds_eq (c : Certificate L h) (p : Sym2 (Fin c.n)) :
    p = s((certificatePairEnds c p).1, (certificatePairEnds c p).2) :=
  Classical.choose_spec (Classical.choose_spec (certificatePair_exists c p))

def certificateMarkOwner (c : Certificate L h) (m : Mark L) : Fin c.n := by
  classical
  exact if hi : certificateSlotActive c m.1 m.2.1 then
    let ab := certificatePairEnds c (certificateSlotEdge c m.1 m.2.1 hi).2
    if m.2.2 then ab.2 else ab.1
  else ⟨0, c.nonempty⟩

theorem certificateMarkOwner_pair (c : Certificate L h) (e : L.E)
    (i : Fin (TGraph.switchThreshold L.Delta)) (hi : certificateSlotActive c e i) :
    s(certificateMarkOwner c (e,i,false), certificateMarkOwner c (e,i,true)) =
      (certificateSlotEdge c e i hi).2 := by
  classical
  simpa [certificateMarkOwner, hi] using
    (certificatePairEnds_eq c (certificateSlotEdge c e i hi).2).symm

def certificateMarks (c : Certificate L h) (v : Fin c.n) : Finset (Mark L) := by
  classical
  exact Finset.univ.filter fun m =>
    certificateSlotActive c m.1 m.2.1 ∧ certificateMarkOwner c m = v

theorem certificateMarks_mem (c : Certificate L h) (v : Fin c.n) (m : Mark L) :
    m ∈ certificateMarks c v ↔
      certificateSlotActive c m.1 m.2.1 ∧ certificateMarkOwner c m = v := by
  classical
  simp [certificateMarks]

#print axioms certificateSlotEdge_mem
#print axioms certificateSlotEdge_injective
#print axioms certificatePairEnds_eq
#print axioms certificateMarkOwner_pair
#print axioms certificateMarks_mem

/-- A representative of the block of marks at a vertex. -/
def certificateBlock (c : Certificate L h) (m : Mark L) : Mark L := by
  classical
  exact if he : (certificateMarks c (certificateMarkOwner c m)).Nonempty then
    Classical.choose he else m

theorem certificateBlock_mem (c : Certificate L h) (m : Mark L)
    (hm : certificateSlotActive c m.1 m.2.1) :
    certificateBlock c m ∈ certificateMarks c (certificateMarkOwner c m) := by
  classical
  have he : (certificateMarks c (certificateMarkOwner c m)).Nonempty :=
    ⟨m, (certificateMarks_mem c _ _).mpr ⟨hm, rfl⟩⟩
  unfold certificateBlock
  rw [dif_pos he]
  exact Classical.choose_spec he

theorem certificateBlock_iff (c : Certificate L h) (m n : Mark L)
    (hm : certificateSlotActive c m.1 m.2.1)
    (hn : certificateSlotActive c n.1 n.2.1) :
    certificateBlock c m = certificateBlock c n ↔
      certificateMarkOwner c m = certificateMarkOwner c n := by
  classical
  constructor
  · intro he
    have h1 := (certificateMarks_mem c _ _).mp (certificateBlock_mem c m hm)
    have h2 := (certificateMarks_mem c _ _).mp (certificateBlock_mem c n hn)
    rw [he] at h1
    exact h1.2.symm.trans h2.2
  · intro he
    have h1 : (certificateMarks c (certificateMarkOwner c m)).Nonempty :=
      ⟨m, (certificateMarks_mem c _ _).mpr ⟨hm, rfl⟩⟩
    have h2 : (certificateMarks c (certificateMarkOwner c n)).Nonempty :=
      ⟨n, (certificateMarks_mem c _ _).mpr ⟨hn, rfl⟩⟩
    let pick (v : Fin c.n) : Mark L :=
      if hv : (certificateMarks c v).Nonempty then Classical.choose hv else m
    have hm' : certificateBlock c m = pick (certificateMarkOwner c m) := by
      unfold certificateBlock pick
      rw [dif_pos h1]
    have hn' : certificateBlock c n = pick (certificateMarkOwner c n) := by
      unfold certificateBlock pick
      simp only [dif_pos h2]
    exact hm'.trans ((congrArg pick he).trans hn'.symm)

/-- The finite rare configuration extracted from a certificate. -/
def certificateRareConfig (c : Certificate L h) : RareConfig L := by
  classical
  exact (Finset.univ.filter fun k : L.E × Fin (TGraph.switchThreshold L.Delta) =>
    certificateSlotActive c k.1 k.2,
    certificateBlock c, fun m => c.typing (certificateMarkOwner c m))

theorem certificateRareConfig_slot (c : Certificate L h) (e : L.E)
    (i : Fin (TGraph.switchThreshold L.Delta)) :
    (e,i) ∈ (certificateRareConfig c).1 ↔ certificateSlotActive c e i := by
  classical
  simp [certificateRareConfig]

theorem certificateRareConfig_block_iff (c : Certificate L h) (m n : Mark L)
    (hm : (certificateRareConfig c).active m)
    (hn : (certificateRareConfig c).active n) :
    (certificateRareConfig c).block m = (certificateRareConfig c).block n ↔
      certificateMarkOwner c m = certificateMarkOwner c n := by
  exact certificateBlock_iff c m n
    ((certificateRareConfig_slot c _ _).mp hm)
    ((certificateRareConfig_slot c _ _).mp hn)

theorem certificateRareConfig_type (c : Certificate L h) (m : Mark L) :
    (certificateRareConfig c).endpointType m = c.typing (certificateMarkOwner c m) := rfl

#print axioms certificateBlock_mem
#print axioms certificateBlock_iff
#print axioms certificateRareConfig_slot
#print axioms certificateRareConfig_block_iff
#print axioms certificateRareConfig_type

/-- A nodup image identifies any two members with equal images. -/
private theorem eq_of_mem_of_map_nodup {X Y : Type*} (f : X → Y)
    (m : Multiset X) (hn : (m.map f).Nodup) :
    ∀ x ∈ m, ∀ y ∈ m, f x = f y → x = y := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.nodup_cons] at hn
    intro x hx y hy he
    rw [Multiset.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact False.elim (hn.1 (Multiset.mem_map.mpr ⟨y, hy, he.symm⟩))
    · exact False.elim (hn.1 (Multiset.mem_map.mpr ⟨x, hx, he⟩))
    · exact ih hn.2 x hx y hy he

theorem certificateRareConfig_valid (c : Certificate L h) :
    (certificateRareConfig c).Valid := by
  classical
  let C := certificateRareConfig c
  have hn := c.protected_simple.1
  change ((c.tree + c.rare).map Prod.snd).Nodup at hn
  have hr : (c.rare.map Prod.snd).Nodup :=
    Multiset.nodup_of_le (Multiset.map_le_map
      (show c.rare ≤ c.tree + c.rare from by simp)) hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e
    let k : Fin (TGraph.switchThreshold L.Delta) :=
      ⟨(certificateRareColor c e).card, certificateRareColor_lt c e⟩
    have hk : k ∉ colorSlots (fun e i => (e,i) ∈ C.1) e := by
      intro hm
      have ha : (e,k) ∈ C.1 := by
        exact mem_colorSlots_local (fun e i => (e,i) ∈ C.1) e k hm
      have hh := (certificateRareConfig_slot c e k).mp ha
      exact (Nat.lt_irrefl _) hh
    have hs : colorSlots (fun e i => (e,i) ∈ C.1) e ⊂ Finset.univ := by
      apply Finset.ssubset_iff_subset_ne.mpr
      exact ⟨Finset.subset_univ _, fun he => hk (he.symm ▸ Finset.mem_univ k)⟩
    simpa using Finset.card_lt_card hs
  · intro e i hi he
    have ha := (certificateRareConfig_slot c e i).mp hi
    have ho := (certificateRareConfig_block_iff c (e,i,false) (e,i,true) hi hi).mp he
    have hp := certificateMarkOwner_pair c e i ha
    have hm := (certificateSlotEdge_mem c e i ha).1
    have hd := c.protected_simple.2 _ (Multiset.mem_add.mpr (Or.inr hm))
    rw [← hp, ho] at hd
    exact hd (by simp)
  · intro e i hi
    have ha := (certificateRareConfig_slot c e i).mp hi
    have hm := certificateSlotEdge_mem c e i ha
    have hl := c.protected_legal _ (Multiset.mem_add.mpr (Or.inr hm.1))
    change Sym2.map c.typing (certificateSlotEdge c e i ha).2 =
      L.ends (certificateSlotEdge c e i ha).1 at hl
    rw [← certificateMarkOwner_pair c e i ha, hm.2] at hl
    exact hl
  · intro e i f j he hf hp
    have ha := (certificateRareConfig_slot c e i).mp he
    have hb := (certificateRareConfig_slot c f j).mp hf
    have hpair : (certificateSlotEdge c e i ha).2 =
        (certificateSlotEdge c f j hb).2 := by
      rw [← certificateMarkOwner_pair c e i ha, ← certificateMarkOwner_pair c f j hb]
      unfold RareConfig.blockPair at hp
      rcases Sym2.eq_iff.mp hp with ⟨h0,h1⟩ | ⟨h0,h1⟩
      · exact Sym2.eq_iff.mpr (Or.inl
          ⟨(certificateRareConfig_block_iff c (e,i,false) (f,j,false) he hf).mp h0,
           (certificateRareConfig_block_iff c (e,i,true) (f,j,true) he hf).mp h1⟩)
      · exact Sym2.eq_iff.mpr (Or.inr
          ⟨(certificateRareConfig_block_iff c (e,i,false) (f,j,true) he hf).mp h0,
           (certificateRareConfig_block_iff c (e,i,true) (f,j,false) he hf).mp h1⟩)
    have hm := certificateSlotEdge_mem c e i ha
    have hj := certificateSlotEdge_mem c f j hb
    have hed := eq_of_mem_of_map_nodup Prod.snd c.rare hr _ hm.1 _ hj.1 hpair
    have hef : e = f := hm.2.symm.trans ((congrArg Prod.fst hed).trans hj.2)
    subst f
    exact ⟨rfl, certificateSlotEdge_injective c e i j ha hb hed⟩
  · intro m n hm hn he
    exact congrArg c.typing ((certificateRareConfig_block_iff c m n hm hn).mp he)

#print axioms certificateRareConfig_valid

/-- Root of the certificate tree. -/
def certificateRoot (c : Certificate L h) : Fin c.n := ⟨0, c.nonempty⟩

/-- Length of a shortest walk from the vertex to the root. -/
noncomputable def certificateDepth (c : Certificate L h) (v : Fin c.n) : ℕ := by
  classical
  exact Nat.find (show ∃ k : ℕ, ∃ p : (underlying c.typing c.tree).Walk v
      (certificateRoot c), p.length = k from by
    obtain ⟨p⟩ := c.tree_isTree.1 v (certificateRoot c)
    exact ⟨p.length, p, rfl⟩)

theorem certificateDepth_spec (c : Certificate L h) (v : Fin c.n) :
    ∃ p : (underlying c.typing c.tree).Walk v (certificateRoot c),
      p.length = certificateDepth c v := by
  classical
  unfold certificateDepth
  exact Nat.find_spec (p := fun k : ℕ =>
    ∃ p : (underlying c.typing c.tree).Walk v (certificateRoot c),
      p.length = k) _

theorem certificateDepth_le (c : Certificate L h) (v : Fin c.n)
    (p : (underlying c.typing c.tree).Walk v (certificateRoot c)) :
    certificateDepth c v ≤ p.length := by
  classical
  unfold certificateDepth
  apply Nat.find_min'
  exact ⟨p, rfl⟩

theorem certificateDepth_root (c : Certificate L h) :
    certificateDepth c (certificateRoot c) = 0 := by
  have hh := certificateDepth_le c (certificateRoot c) SimpleGraph.Walk.nil
  exact Nat.eq_zero_of_le_zero hh

/-- Every non-root vertex has a neighbor one level closer to the root. -/
theorem certificateParent_exists (c : Certificate L h) (v : Fin c.n)
    (hv : v ≠ certificateRoot c) :
    ∃ u : Fin c.n, (underlying c.typing c.tree).Adj v u ∧
      certificateDepth c u + 1 = certificateDepth c v := by
  obtain ⟨p, hp⟩ := certificateDepth_spec c v
  cases p with
  | nil => exact (hv rfl).elim
  | cons hadj q =>
    rename_i u
    refine ⟨u, hadj, ?_⟩
    have hq := certificateDepth_le c u q
    obtain ⟨r, hr⟩ := certificateDepth_spec c u
    have hs := certificateDepth_le c v (SimpleGraph.Walk.cons hadj r)
    simp only [SimpleGraph.Walk.length_cons] at hp hs
    omega

#print axioms certificateDepth_spec
#print axioms certificateDepth_le
#print axioms certificateDepth_root
#print axioms certificateParent_exists


/-- A chosen parent, with the root fixed. -/
noncomputable def certificateParent (c : Certificate L h) (v : Fin c.n) : Fin c.n := by
  classical
  exact if hv : v = certificateRoot c then v
    else Classical.choose (certificateParent_exists c v hv)

theorem certificateParent_spec (c : Certificate L h) (v : Fin c.n)
    (hv : v ≠ certificateRoot c) :
    (underlying c.typing c.tree).Adj v (certificateParent c v) ∧
      certificateDepth c (certificateParent c v) + 1 = certificateDepth c v := by
  classical
  unfold certificateParent
  rw [dif_neg hv]
  exact Classical.choose_spec (certificateParent_exists c v hv)

theorem certificateParent_root (c : Certificate L h) :
    certificateParent c (certificateRoot c) = certificateRoot c := by
  classical
  simp [certificateParent]

/-- If a pair is not used by any parental step, deletion preserves access to the root. -/
theorem certificateParent_avoids (c : Certificate L h) (a b : Fin c.n)
    (ha : ∀ v : Fin c.n, v ≠ certificateRoot c →
      s(v, certificateParent c v) ≠ s(a,b)) :
    ∀ v : Fin c.n,
      (underlying c.typing c.tree \ SimpleGraph.fromEdgeSet {s(a,b)}).Reachable
        v (certificateRoot c) := by
  classical
  have aux : ∀ k : ℕ, ∀ v : Fin c.n, certificateDepth c v = k →
      (underlying c.typing c.tree \ SimpleGraph.fromEdgeSet {s(a,b)}).Reachable
        v (certificateRoot c) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hk
      by_cases hv : v = certificateRoot c
      · subst v
        exact ⟨SimpleGraph.Walk.nil⟩
      · have hp := certificateParent_spec c v hv
        have hd : certificateDepth c (certificateParent c v) < k := by omega
        have he : (underlying c.typing c.tree \ SimpleGraph.fromEdgeSet {s(a,b)}).Adj
            v (certificateParent c v) := by
          change (underlying c.typing c.tree).Adj v (certificateParent c v) ∧
            ¬ (SimpleGraph.fromEdgeSet {s(a,b)}).Adj v (certificateParent c v)
          refine ⟨hp.1, ?_⟩
          intro hf
          apply ha v hv
          have hf' : (v = a ∧ certificateParent c v = b ∨
              v = b ∧ certificateParent c v = a) ∧ v ≠ certificateParent c v := by
            simpa [SimpleGraph.fromEdgeSet] using hf
          exact Sym2.eq_iff.mpr hf'.1
        have hr := ih _ hd (certificateParent c v) rfl
        obtain ⟨w⟩ := hr
        exact ⟨SimpleGraph.Walk.cons he w⟩
  intro v
  exact aux _ v rfl

/-- Every tree edge is a selected parental edge. -/
theorem certificateEdge_parent (c : Certificate L h) (a b : Fin c.n)
    (hab : (underlying c.typing c.tree).Adj a b) :
    (a ≠ certificateRoot c ∧ certificateParent c a = b) ∨
      (b ≠ certificateRoot c ∧ certificateParent c b = a) := by
  classical
  by_contra hn
  have ha : ∀ v : Fin c.n, v ≠ certificateRoot c →
      s(v, certificateParent c v) ≠ s(a,b) := by
    intro v hv he
    rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · subst v
      exact hn (Or.inl ⟨hv,h2⟩)
    · subst v
      exact hn (Or.inr ⟨hv,h2⟩)
  have hr := certificateParent_avoids c a b ha
  have hb := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp c.tree_isTree.2) hab
  exact (SimpleGraph.isBridge_iff.mp hb).2 ((hr a).trans (hr b).symm)

/-- The depths of adjacent vertices differ by exactly one. -/
theorem certificateEdge_depth (c : Certificate L h) (a b : Fin c.n)
    (hab : (underlying c.typing c.tree).Adj a b) :
    certificateDepth c a = certificateDepth c b + 1 ∨
      certificateDepth c b = certificateDepth c a + 1 := by
  rcases certificateEdge_parent c a b hab with ⟨ha,hp⟩ | ⟨hb,hp⟩
  · have hh := (certificateParent_spec c a ha).2
    rw [hp] at hh
    exact Or.inl hh.symm
  · have hh := (certificateParent_spec c b hb).2
    rw [hp] at hh
    exact Or.inr hh.symm

/-- A neighbor one level closer to the root is necessarily the chosen parent. -/
theorem certificateParent_unique (c : Certificate L h) (v u : Fin c.n)
    (hadj : (underlying c.typing c.tree).Adj v u)
    (hd : certificateDepth c u + 1 = certificateDepth c v) :
    certificateParent c v = u := by
  rcases certificateEdge_parent c v u hadj with ⟨_,hp⟩ | ⟨hu,hp⟩
  · exact hp
  · have hh := (certificateParent_spec c u hu).2
    rw [hp] at hh
    omega

/-- Distinct non-root vertices select distinct unordered parental edges. -/
theorem certificateParent_pair_injective (c : Certificate L h) (u v : Fin c.n)
    (hu : u ≠ certificateRoot c) (hv : v ≠ certificateRoot c)
    (he : s(u, certificateParent c u) = s(v, certificateParent c v)) : u = v := by
  rcases Sym2.eq_iff.mp he with ⟨h1,_⟩ | ⟨h1,h2⟩
  · exact h1
  · have hd1 := (certificateParent_spec c u hu).2
    have hd2 := (certificateParent_spec c v hv).2
    rw [← h1] at hd2
    rw [h2] at hd1
    omega

#print axioms certificateParent_spec
#print axioms certificateParent_root
#print axioms certificateParent_avoids
#print axioms certificateEdge_parent
#print axioms certificateEdge_depth
#print axioms certificateParent_unique
#print axioms certificateParent_pair_injective

/-- Each non-root vertex determines a unique typed parental edge. -/
theorem certificateParentColor_exists (c : Certificate L h) (v : Fin c.n)
    (hv : v ≠ certificateRoot c) :
    ∃ e : L.E, (e, s(v, certificateParent c v)) ∈ c.tree := by
  have ha := (certificateParent_spec c v hv).1
  have hh := (underlying_adj_iff (mk' c.typing c.tree) v
    (certificateParent c v)).mp ha
  obtain ⟨p, hp, he⟩ := hh.2
  refine ⟨p.1, ?_⟩
  have he' : (p.1, s(v, certificateParent c v)) = p := by
    apply Prod.ext
    · rfl
    · exact he.symm
  rw [he']
  exact hp

theorem certificateTree_pairs_nodup (c : Certificate L h) :
    (c.tree.map Prod.snd).Nodup := by
  exact Multiset.nodup_of_le (Multiset.map_le_map
    (show c.tree ≤ c.tree + c.rare from by simp)) c.protected_simple.1

theorem certificateParentColor_unique (c : Certificate L h) (v : Fin c.n)
    (e f : L.E) (he : (e, s(v, certificateParent c v)) ∈ c.tree)
    (hf : (f, s(v, certificateParent c v)) ∈ c.tree) : e = f := by
  exact congrArg Prod.fst (eq_of_mem_of_map_nodup Prod.snd c.tree
    (certificateTree_pairs_nodup c) _ he _ hf rfl)

noncomputable def certificateParentColor (c : Certificate L h)
    (v : Fin c.n) : Option L.E := by
  classical
  exact if hv : v ≠ certificateRoot c then
    some (Classical.choose (certificateParentColor_exists c v hv)) else none

theorem certificateParentColor_root (c : Certificate L h) :
    certificateParentColor c (certificateRoot c) = none := by
  classical
  simp [certificateParentColor]

theorem certificateParentColor_spec (c : Certificate L h) (v : Fin c.n)
    (hv : v ≠ certificateRoot c) :
    ∃ e : L.E, certificateParentColor c v = some e ∧
      (e, s(v, certificateParent c v)) ∈ c.tree := by
  classical
  refine ⟨Classical.choose (certificateParentColor_exists c v hv), ?_,
    Classical.choose_spec (certificateParentColor_exists c v hv)⟩
  simp [certificateParentColor, hv]

theorem certificateParentColor_legal (c : Certificate L h) (v : Fin c.n)
    (hv : v ≠ certificateRoot c) :
    ∃ e : L.E, certificateParentColor c v = some e ∧
      s(c.typing v, c.typing (certificateParent c v)) = L.ends e := by
  obtain ⟨e, he, hm⟩ := certificateParentColor_spec c v hv
  refine ⟨e, he, ?_⟩
  have hl := c.protected_legal _ (Multiset.mem_add.mpr (Or.inl hm))
  change Sym2.map c.typing (s(v, certificateParent c v)) = L.ends e at hl
  exact hl

/-- Children are enumerated by a finite set, excluding the fixed root. -/
noncomputable def certificateChildren (c : Certificate L h) (v : Fin c.n) :
    Finset (Fin c.n) := by
  classical
  exact Finset.univ.filter fun u => u ≠ certificateRoot c ∧ certificateParent c u = v

theorem certificateChildren_mem (c : Certificate L h) (v u : Fin c.n) :
    u ∈ certificateChildren c v ↔
      u ≠ certificateRoot c ∧ certificateParent c u = v := by
  classical
  unfold certificateChildren
  simp

theorem certificateChildren_depth (c : Certificate L h) (v u : Fin c.n)
    (hu : u ∈ certificateChildren c v) :
    certificateDepth c u = certificateDepth c v + 1 := by
  obtain ⟨hn, hp⟩ := (certificateChildren_mem c v u).mp hu
  have hd := (certificateParent_spec c u hn).2
  rw [hp] at hd
  exact hd.symm

/-- An upper bound for all depths, without needing a shortest-path length bound. -/
noncomputable def certificateMaxDepth (c : Certificate L h) : ℕ :=
  Finset.univ.sup (certificateDepth c)

theorem certificateDepth_le_max (c : Certificate L h) (v : Fin c.n) :
    certificateDepth c v ≤ certificateMaxDepth c := by
  unfold certificateMaxDepth
  exact Finset.le_sup (f := certificateDepth c) (Finset.mem_univ v)

noncomputable def certificateHeightBudget (c : Certificate L h) (v : Fin c.n) : ℕ :=
  certificateMaxDepth c - certificateDepth c v

theorem certificateHeightBudget_decreases (c : Certificate L h) (v u : Fin c.n)
    (hu : u ∈ certificateChildren c v) :
    certificateHeightBudget c u < certificateHeightBudget c v := by
  have hd := certificateChildren_depth c v u hu
  have hm := certificateDepth_le_max c u
  unfold certificateHeightBudget
  omega

#print axioms certificateParentColor_exists
#print axioms certificateTree_pairs_nodup
#print axioms certificateParentColor_unique
#print axioms certificateParentColor_spec
#print axioms certificateParentColor_legal
#print axioms certificateChildren_mem
#print axioms certificateChildren_depth
#print axioms certificateDepth_le_max
#print axioms certificateHeightBudget_decreases

/-- The typed edge selected by a non-root vertex. -/
noncomputable def certificateParentEdge (c : Certificate L h)
    (u : {v : Fin c.n // v ≠ certificateRoot c}) :
    {p : L.E × Sym2 (Fin c.n) // p ∈ c.tree} :=
  ⟨(Classical.choose (certificateParentColor_spec c u.val u.property),
    s(u.val, certificateParent c u.val)),
    (Classical.choose_spec (certificateParentColor_spec c u.val u.property)).2⟩

theorem certificateParentEdge_color (c : Certificate L h)
    (u : {v : Fin c.n // v ≠ certificateRoot c}) :
    certificateParentColor c u.val = some (certificateParentEdge c u).val.1 :=
  (Classical.choose_spec (certificateParentColor_spec c u.val u.property)).1

theorem certificateParentEdge_pair (c : Certificate L h)
    (u : {v : Fin c.n // v ≠ certificateRoot c}) :
    (certificateParentEdge c u).val.2 = s(u.val, certificateParent c u.val) := rfl

theorem certificateParentEdge_injective (c : Certificate L h) :
    Function.Injective (certificateParentEdge c) := by
  intro u v he
  apply Subtype.ext
  apply certificateParent_pair_injective c u.val v.val u.property v.property
  exact congrArg (fun p : {p : L.E × Sym2 (Fin c.n) // p ∈ c.tree} => p.val.2) he

theorem certificateParentEdge_surjective (c : Certificate L h) :
    Function.Surjective (certificateParentEdge c) := by
  classical
  intro p
  have hex : ∃ a b : Fin c.n, p.val.2 = s(a,b) := by
    refine Sym2.inductionOn p.val.2 ?_
    intro a b
    exact ⟨a,b,rfl⟩
  obtain ⟨a,b,hab⟩ := hex
  have hn : a ≠ b := by
    intro he
    have hd := c.protected_simple.2 p.val (Multiset.mem_add.mpr (Or.inl p.property))
    apply hd
    rw [hab, he]
    simp
  have ha : (underlying c.typing c.tree).Adj a b :=
    (underlying_adj_iff (mk' c.typing c.tree) a b).mpr ⟨hn,p.val,p.property,hab⟩
  rcases certificateEdge_parent c a b ha with ⟨hr,hp⟩ | ⟨hr,hp⟩
  · let u : {v : Fin c.n // v ≠ certificateRoot c} := ⟨a,hr⟩
    refine ⟨u, Subtype.ext ?_⟩
    apply eq_of_mem_of_map_nodup Prod.snd c.tree (certificateTree_pairs_nodup c)
      _ (certificateParentEdge c u).property _ p.property
    rw [certificateParentEdge_pair, hab]
    change s(a, certificateParent c a) = s(a,b)
    rw [hp]
  · let u : {v : Fin c.n // v ≠ certificateRoot c} := ⟨b,hr⟩
    refine ⟨u, Subtype.ext ?_⟩
    apply eq_of_mem_of_map_nodup Prod.snd c.tree (certificateTree_pairs_nodup c)
      _ (certificateParentEdge c u).property _ p.property
    rw [certificateParentEdge_pair, hab]
    change s(b, certificateParent c b) = s(a,b)
    rw [hp]
    exact Sym2.eq_swap

noncomputable def certificateTreeEdgeEquiv (c : Certificate L h) :
    {v : Fin c.n // v ≠ certificateRoot c} ≃
    {p : L.E × Sym2 (Fin c.n) // p ∈ c.tree} :=
  Equiv.ofBijective (certificateParentEdge c)
    ⟨certificateParentEdge_injective c, certificateParentEdge_surjective c⟩

theorem certificateParentEdge_smult (c : Certificate L h)
    (u : {v : Fin c.n // v ≠ certificateRoot c}) (v : Fin c.n) :
    smult v (certificateParentEdge c u).val.2 =
      (if u.val = v then 1 else 0) +
      (if certificateParent c u.val = v then 1 else 0) := by
  rw [certificateParentEdge_pair, smult_mk]

#print axioms certificateParentEdge_color
#print axioms certificateParentEdge_pair
#print axioms certificateParentEdge_injective
#print axioms certificateParentEdge_surjective
#print axioms certificateTreeEdgeEquiv
#print axioms certificateParentEdge_smult

/-- The tree is the multiset of typed parent edges, each occurring once. -/
theorem certificateTree_parent_multiset (c : Certificate L h) :
    c.tree = (Finset.univ : Finset {u : Fin c.n // u ≠ certificateRoot c}).val.map
      (fun u => (certificateParentEdge c u).val) := by
  classical
  have hn : c.tree.Nodup := by
    suffices aux : ∀ m : Multiset (L.E × Sym2 (Fin c.n)),
        (m.map Prod.snd).Nodup → m.Nodup from aux c.tree (certificateTree_pairs_nodup c)
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      intro hh
      rw [Multiset.map_cons, Multiset.nodup_cons] at hh
      rw [Multiset.nodup_cons]
      exact ⟨fun ha => hh.1 (Multiset.mem_map.mpr ⟨a,ha,rfl⟩), ih hh.2⟩
  have hn' : ((Finset.univ : Finset {u : Fin c.n // u ≠ certificateRoot c}).val.map
      (fun u => (certificateParentEdge c u).val)).Nodup := by
    apply nodup_map_on _ _ Finset.univ.nodup
    intro u hu v hv he
    exact certificateParentEdge_injective c (Subtype.ext he)
  apply (Multiset.Nodup.ext hn hn').mpr
  intro p
  constructor
  · intro hp
    obtain ⟨u,hu⟩ := certificateParentEdge_surjective c ⟨p,hp⟩
    exact Multiset.mem_map.mpr ⟨u, by simp, congrArg Subtype.val hu⟩
  · intro hp
    obtain ⟨u,hu,he⟩ := Multiset.mem_map.mp hp
    exact he ▸ (certificateParentEdge c u).property

noncomputable def certificateColoredChildren (c : Certificate L h)
    (v : Fin c.n) (e : L.E) : Finset (Fin c.n) := by
  classical
  exact (certificateChildren c v).filter fun u => certificateParentColor c u = some e

theorem certificateColoredChildren_mem (c : Certificate L h) (v u : Fin c.n)
    (e : L.E) : u ∈ certificateColoredChildren c v e ↔
    (u ≠ certificateRoot c ∧ certificateParent c u = v) ∧
      certificateParentColor c u = some e := by
  classical
  unfold certificateColoredChildren
  rw [Finset.mem_filter, certificateChildren_mem]

/-- Transport the incidence sum to the finite set of non-root vertices. -/
theorem certificateTree_inc_counts (c : Certificate L h) (v : Fin c.n) (e : L.E) :
    (mk' c.typing c.tree).inc e v =
      ((Finset.univ : Finset {u : Fin c.n // u ≠ certificateRoot c}).filter
        fun u => (certificateParentEdge c u).val.1 = e ∧ u.val.val = v.val).card +
      ((Finset.univ : Finset {u : Fin c.n // u ≠ certificateRoot c}).filter
        fun u => (certificateParentEdge c u).val.1 = e ∧
          (certificateParent c u.val).val = v.val).card := by
  classical
  unfold TGraph.inc
  change ((c.tree.filter fun p => p.1 = e).map fun p => smult v p.2).sum = _
  have hs := congrArg (fun m : Multiset (L.E × Sym2 (Fin c.n)) =>
    ((m.filter fun p => p.1 = e).map fun p => smult v p.2).sum)
    (certificateTree_parent_multiset c)
  refine hs.trans ?_
  dsimp only
  rw [filter_map_color _ _
    (fun u => (certificateParentEdge c u).val.1) Prod.fst (fun _ => rfl) e,
    Multiset.map_map]
  apply split_colored_sum
  intro u
  simp only [Function.comp_apply, certificateParentEdge_smult, Fin.val_inj]

/-- The first count is precisely the parent-color indicator. -/
theorem certificateTree_inc_exact (c : Certificate L h) (v : Fin c.n) (e : L.E) :
    (mk' c.typing c.tree).inc e v =
      (if certificateParentColor c v = some e then 1 else 0) +
        (certificateColoredChildren c v e).card := by
  classical
  rw [certificateTree_inc_counts]
  congr 1
  · let S := (Finset.univ : Finset {u : Fin c.n // u ≠ certificateRoot c}).filter
        fun u => (certificateParentEdge c u).val.1 = e ∧ u.val.val = v.val
    change S.card = _
    by_cases hc : certificateParentColor c v = some e
    · have hv : v ≠ certificateRoot c := by
        intro he
        subst v
        rw [certificateParentColor_root] at hc
        contradiction
      let u : {u : Fin c.n // u ≠ certificateRoot c} := ⟨v,hv⟩
      have he : (certificateParentEdge c u).val.1 = e := by
        have hh := certificateParentEdge_color c u
        change certificateParentColor c v = _ at hh
        exact Option.some.inj (hh.symm.trans hc)
      have hs : S = {u} := by
        ext w
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hw
          exact Subtype.ext (Fin.ext hw.2)
        · intro hw
          subst w
          exact ⟨he,rfl⟩
      simp [hs,hc]
    · have hs : S = ∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro u hu
        have hh := (Finset.mem_filter.mp hu).2
        have he : u.val = v := Fin.ext hh.2
        apply hc
        rw [← he, certificateParentEdge_color c u, hh.1]
      simp [hs,hc]
  · apply Finset.card_bij (fun u _ => u.val)
    · intro u hu
      have hh := (Finset.mem_filter.mp hu).2
      exact (certificateColoredChildren_mem c v u.val e).mpr
        ⟨⟨u.property, Fin.ext hh.2⟩, (certificateParentEdge_color c u).trans
          (congrArg some hh.1)⟩
    · intro a ha b hb he
      exact Subtype.ext he
    · intro u hu
      obtain ⟨⟨hn,hp⟩,hc⟩ := (certificateColoredChildren_mem c v u e).mp hu
      let w : {u : Fin c.n // u ≠ certificateRoot c} := ⟨u,hn⟩
      have he : (certificateParentEdge c w).val.1 = e :=
        Option.some.inj ((certificateParentEdge_color c w).symm.trans hc)
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, congrArg Fin.val hp⟩, rfl⟩

/-- The colored child sets partition the children. -/
theorem certificateChildren_card_sum (c : Certificate L h) (v : Fin c.n) :
    (∑ e : L.E, (certificateColoredChildren c v e).card) =
      (certificateChildren c v).card := by
  classical
  have he (e : L.E) : (certificateColoredChildren c v e).card =
      ∑ u ∈ certificateChildren c v,
        (if certificateParentColor c u = some e then 1 else 0 : ℕ) := by
    unfold certificateColoredChildren
    exact (sum_indicator_card _ _).symm
  simp only [he]
  rw [Finset.sum_comm]
  calc
    _ = ∑ u ∈ certificateChildren c v, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro u hu
      obtain ⟨e,he,_⟩ := certificateParentColor_spec c u
        ((certificateChildren_mem c v u).mp hu).1
      simp [he]
    _ = _ := by simp

theorem certificateChildren_card_le (c : Certificate L h) (v : Fin c.n) :
    (certificateChildren c v).card ≤ L.Delta := by
  classical
  rw [← certificateChildren_card_sum]
  apply le_trans _ (certificateTotal_sum_le c v)
  apply Finset.sum_le_sum
  intro e he
  have hi := certificateTree_inc_exact c v e
  unfold certificateTotal
  omega

/-- Any ordered enumeration of the children with the correct color counts
    satisfies the tree-incidence part of a transition. -/
theorem certificateTreeIncMatch (c : Certificate L h) (v : Fin c.n)
    (cs : List (TreeState L))
    (hc : ∀ e : L.E, (cs.filter fun q => q.1.val.parentColor = some e).length =
      (certificateColoredChildren c v e).card) :
    TreeIncMatch (certificateLabel c v (certificateParentColor c v)
      (certificateMarks c v)).val cs := by
  intro e
  rw [hc e]
  exact certificateTree_inc_exact c v e

#print axioms certificateTree_parent_multiset
#print axioms certificateTree_inc_counts
#print axioms certificateTree_inc_exact
#print axioms certificateChildren_card_sum
#print axioms certificateChildren_card_le
#print axioms certificateTreeIncMatch


/-- The canonical local label of a vertex in the reverse encoding. -/
def certificateVertexLabel (c : Certificate L h) (v : Fin c.n) :
    LocalLabel.Alphabet L :=
  certificateLabel c v (certificateParentColor c v) (certificateMarks c v)

theorem certificateVertexLabel_compatible (c : Certificate L h) (v : Fin c.n) :
    (certificateRareConfig c).LabelCompatible (certificateVertexLabel c v).val := by
  classical
  change (∀ m ∈ certificateMarks c v, (certificateRareConfig c).active m ∧
      (certificateRareConfig c).endpointType m = c.typing v) ∧
    (∀ m ∈ certificateMarks c v, ∀ n : Mark L,
      n ∈ certificateMarks c v ↔ (certificateRareConfig c).active n ∧
        (certificateRareConfig c).block n = (certificateRareConfig c).block m) ∧
    (∀ e i, (e,i) ∈ (certificateRareConfig c).1 → c.b v e = 0)
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨ha, ho⟩ := (certificateMarks_mem c v m).mp hm
    exact ⟨(certificateRareConfig_slot c _ _).mpr ha,
      (certificateRareConfig_type c m).trans (congrArg c.typing ho)⟩
  · intro m hm n
    obtain ⟨ha, ho⟩ := (certificateMarks_mem c v m).mp hm
    have ham : (certificateRareConfig c).active m :=
      (certificateRareConfig_slot c _ _).mpr ha
    constructor
    · intro hn
      obtain ⟨hb, hp⟩ := (certificateMarks_mem c v n).mp hn
      have han : (certificateRareConfig c).active n :=
        (certificateRareConfig_slot c _ _).mpr hb
      exact ⟨han, (certificateRareConfig_block_iff c n m han ham).mpr
        (hp.trans ho.symm)⟩
    · rintro ⟨han, hb⟩
      exact (certificateMarks_mem c v n).mpr
        ⟨(certificateRareConfig_slot c _ _).mp han,
          ((certificateRareConfig_block_iff c n m han ham).mp hb).trans ho⟩
  · intro e i hi
    have ha := (certificateRareConfig_slot c e i).mp hi
    have hp := certificateSlotEdge_mem c e i ha
    have hm : certificateSlotEdge c e i ha ∈ c.rare.filter (fun p => p.1 = e) :=
      Multiset.mem_filter.mpr hp
    have hn : (c.rare.filter (fun p => p.1 = e)).card ≠ 0 := by
      intro hz
      have he := Multiset.card_eq_zero.mp hz
      rw [he] at hm
      exact Multiset.not_mem_zero _ hm
    exact (c.rare_small e).2 hn v

theorem certificateVertexLabel_child (c : Certificate L h) (v u : Fin c.n)
    (hu : u ∈ certificateChildren c v) :
    ChildCompatible (certificateVertexLabel c v).val (certificateVertexLabel c u).val := by
  obtain ⟨hn, hp⟩ := (certificateChildren_mem c v u).mp hu
  obtain ⟨e, he, hl⟩ := certificateParentColor_legal c u hn
  refine ⟨e, he, ?_⟩
  change s(c.typing v, c.typing u) = L.ends e
  rw [hp] at hl
  exact (Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)).trans hl

#print axioms certificateVertexLabel_compatible
#print axioms certificateVertexLabel_child


/-- Descendants, including the vertex itself, following the oriented tree. -/
inductive CertificateDescendant (c : Certificate L h) : Fin c.n → Fin c.n → Prop
  | refl (v : Fin c.n) : CertificateDescendant c v v
  | step {v u w : Fin c.n} (hu : u ∈ certificateChildren c v)
      (hw : CertificateDescendant c u w) : CertificateDescendant c v w

theorem certificateDescendant_depth (c : Certificate L h) (v w : Fin c.n)
    (hd : CertificateDescendant c v w) :
    certificateDepth c v ≤ certificateDepth c w := by
  induction hd with
  | refl => exact le_rfl
  | step hu hw ih =>
    have he := certificateChildren_depth c _ _ hu
    omega

theorem certificateDescendant_cases (c : Certificate L h) (v w : Fin c.n) :
    CertificateDescendant c v w ↔
      v = w ∨ ∃ u ∈ certificateChildren c v, CertificateDescendant c u w := by
  constructor
  · intro hd
    cases hd with
    | refl => exact Or.inl rfl
    | step hu hw => exact Or.inr ⟨_, hu, hw⟩
  · rintro (rfl | ⟨u, hu, hw⟩)
    · exact CertificateDescendant.refl _
    · exact CertificateDescendant.step hu hw

/-- Remove the final edge of a nontrivial descendant chain. -/
theorem certificateDescendant_trim (c : Certificate L h) (a w : Fin c.n)
    (ha : CertificateDescendant c a w) :
    a = w ∨ (w ≠ certificateRoot c ∧
      CertificateDescendant c a (certificateParent c w)) := by
  induction ha with
  | refl => exact Or.inl rfl
  | @step a b z hb hz iz =>
    rcases iz with rfl | ⟨hn, hd⟩
    · obtain ⟨hn, hp⟩ := (certificateChildren_mem c a b).mp hb
      exact Or.inr ⟨hn, hp.symm ▸ CertificateDescendant.refl a⟩
    · exact Or.inr ⟨hn, CertificateDescendant.step hb hd⟩

/-- A vertex at the same depth on a fixed ancestral chain is unique. -/
theorem certificateDescendant_same_depth (c : Certificate L h)
    (w : Fin c.n) : ∀ v u : Fin c.n,
    CertificateDescendant c v w → CertificateDescendant c u w →
    certificateDepth c v = certificateDepth c u → v = u := by
  classical
  suffices H : ∀ k : ℕ, ∀ w : Fin c.n, certificateDepth c w = k →
      ∀ v u : Fin c.n, CertificateDescendant c v w →
        CertificateDescendant c u w → certificateDepth c v = certificateDepth c u → v = u by
    exact H _ w rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w hk v u hv hu he
    rcases certificateDescendant_trim c v w hv with hvw | ⟨hn, hv'⟩
    · rcases certificateDescendant_trim c u w hu with huw | ⟨hn, hu'⟩
      · exact hvw.trans huw.symm
      · have hh := certificateDescendant_depth c _ _ hu'
        have hp := (certificateParent_spec c w hn).2
        rw [hvw] at he
        omega
    · rcases certificateDescendant_trim c u w hu with huw | ⟨_, hu'⟩
      · have hh := certificateDescendant_depth c _ _ hv'
        have hp := (certificateParent_spec c w hn).2
        rw [huw] at he
        omega
      · have hp := (certificateParent_spec c w hn).2
        exact ih (certificateDepth c (certificateParent c w)) (by omega)
          _ rfl v u hv' hu' he

noncomputable def certificateSubtreeMarks (c : Certificate L h) (v : Fin c.n) :
    Finset (Mark L) := by
  classical
  exact Finset.univ.filter fun m => certificateSlotActive c m.1 m.2.1 ∧
    CertificateDescendant c v (certificateMarkOwner c m)

theorem certificateSubtreeMarks_mem (c : Certificate L h) (v : Fin c.n) (m : Mark L) :
    m ∈ certificateSubtreeMarks c v ↔ certificateSlotActive c m.1 m.2.1 ∧
      CertificateDescendant c v (certificateMarkOwner c m) := by
  classical
  simp [certificateSubtreeMarks]

theorem certificateSubtreeMarks_union (c : Certificate L h) (v : Fin c.n) (m : Mark L) :
    m ∈ certificateSubtreeMarks c v ↔ m ∈ certificateMarks c v ∨
      ∃ u ∈ certificateChildren c v, m ∈ certificateSubtreeMarks c u := by
  simp only [certificateSubtreeMarks_mem, certificateMarks_mem]
  constructor
  · rintro ⟨ha, hd⟩
    rcases (certificateDescendant_cases c _ _).mp hd with he | ⟨u, hu, hd⟩
    · exact Or.inl ⟨ha, he.symm⟩
    · exact Or.inr ⟨u, hu, ha, hd⟩
  · rintro (⟨ha, he⟩ | ⟨u, hu, ha, hd⟩)
    · exact ⟨ha, (certificateDescendant_cases c _ _).mpr (Or.inl he.symm)⟩
    · exact ⟨ha, CertificateDescendant.step hu hd⟩

theorem certificateSubtreeMarks_siblings (c : Certificate L h) (v u w : Fin c.n)
    (hu : u ∈ certificateChildren c v) (hw : w ∈ certificateChildren c v)
    (hne : u ≠ w) : Disjoint (certificateSubtreeMarks c u) (certificateSubtreeMarks c w) := by
  classical
  apply Finset.disjoint_left.mpr
  intro m hm hn
  have hd := (certificateSubtreeMarks_mem c u m).mp hm
  have he := (certificateSubtreeMarks_mem c w m).mp hn
  exact hne (certificateDescendant_same_depth c _ u w hd.2 he.2
    ((certificateChildren_depth c v u hu).trans (certificateChildren_depth c v w hw).symm))

theorem certificateSubtreeMarks_local_disjoint (c : Certificate L h) (v u : Fin c.n)
    (hu : u ∈ certificateChildren c v) :
    Disjoint (certificateMarks c v) (certificateSubtreeMarks c u) := by
  classical
  apply Finset.disjoint_left.mpr
  intro m hm hn
  have he := (certificateMarks_mem c v m).mp hm
  have hd := (certificateSubtreeMarks_mem c u m).mp hn
  have hh := certificateDescendant_depth c _ _ hd.2
  rw [he.2] at hh
  have hp := certificateChildren_depth c v u hu
  omega

#print axioms certificateDescendant_depth
#print axioms certificateDescendant_cases
#print axioms certificateDescendant_same_depth
#print axioms certificateSubtreeMarks_union
#print axioms certificateSubtreeMarks_siblings
#print axioms certificateSubtreeMarks_local_disjoint


/-- The state of a vertex is independent of the recursive derivation. -/
noncomputable def certificateVertexState (c : Certificate L h) (v : Fin c.n) :
    TreeState L := (certificateVertexLabel c v, certificateSubtreeMarks c v)

/-- No parent-child edge can coincide with a rare edge. -/
theorem certificateVertexLabel_edgeCompatible (c : Certificate L h)
    (v u : Fin c.n) (hu : u ∈ certificateChildren c v) :
    (certificateRareConfig c).EdgeCompatible
      (certificateVertexLabel c v).val (certificateVertexLabel c u).val := by
  classical
  intro m hm n hn e i hi he
  change m ∈ certificateMarks c v at hm
  change n ∈ certificateMarks c u at hn
  obtain ⟨ham, hom⟩ := (certificateMarks_mem c v m).mp hm
  obtain ⟨han, hon⟩ := (certificateMarks_mem c u n).mp hn
  have am : (certificateRareConfig c).active m :=
    (certificateRareConfig_slot c _ _).mpr ham
  have an : (certificateRareConfig c).active n :=
    (certificateRareConfig_slot c _ _).mpr han
  have ha := (certificateRareConfig_slot c e i).mp hi
  have hpair : s(v,u) = (certificateSlotEdge c e i ha).2 := by
    rw [← certificateMarkOwner_pair c e i ha, ← hom, ← hon]
    unfold RareConfig.blockPair at he
    rcases Sym2.eq_iff.mp he with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · exact Sym2.eq_iff.mpr (Or.inl
        ⟨(certificateRareConfig_block_iff c m (e,i,false) am hi).mp h0,
         (certificateRareConfig_block_iff c n (e,i,true) an hi).mp h1⟩)
    · exact Sym2.eq_iff.mpr (Or.inr
        ⟨(certificateRareConfig_block_iff c m (e,i,true) am hi).mp h0,
         (certificateRareConfig_block_iff c n (e,i,false) an hi).mp h1⟩)
  obtain ⟨hur, hup⟩ := (certificateChildren_mem c v u).mp hu
  obtain ⟨f, hf, ht⟩ := certificateParentColor_spec c u hur
  have hr := (certificateSlotEdge_mem c e i ha).1
  have ht' : s(v,u) ∈ c.tree.map Prod.snd := by
    refine Multiset.mem_map.mpr ⟨(f,s(u,certificateParent c u)), ht, ?_⟩
    rw [hup]
    exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)
  have hr' : s(v,u) ∈ c.rare.map Prod.snd :=
    Multiset.mem_map.mpr ⟨_, hr, hpair.symm⟩
  have hd := c.protected_simple.1
  change ((c.tree + c.rare).map Prod.snd).Nodup at hd
  rw [Multiset.map_add, Multiset.nodup_add] at hd
  exact (Multiset.disjoint_left.mp hd.2.2) ht' hr'

/-- Pairwise disjointness of the mark sets of any duplicate-free child list. -/
theorem certificateChildMarks_pairwise (c : Certificate L h) (v : Fin c.n)
    (xs : List (Fin c.n)) (hn : xs.Nodup)
    (hm : ∀ u ∈ xs, u ∈ certificateChildren c v) :
    (xs.map (certificateSubtreeMarks c)).Pairwise Disjoint := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.pairwise_cons]
    constructor
    · intro M hM
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hM
      exact certificateSubtreeMarks_siblings c v u w
        (hm u (by simp)) (hm w (by simp [hw]))
        (fun he => hn.1 (he.symm ▸ hw))
    · exact ih hn.2 (fun w hw => hm w (by simp [hw]))

/-- Mark conditions for any complete, duplicate-free child enumeration. -/
theorem certificateVertexState_marks (c : Certificate L h) (v : Fin c.n)
    (xs : List (Fin c.n)) (hn : xs.Nodup)
    (hm : ∀ u, u ∈ xs ↔ u ∈ certificateChildren c v) :
    MarksDisjoint (certificateVertexState c v).1.val
      (xs.map (certificateVertexState c)) ∧
    MarksUnion (certificateVertexState c v) (xs.map (certificateVertexState c)) := by
  constructor
  · constructor
    · intro q hq
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
      exact certificateSubtreeMarks_local_disjoint c v u ((hm u).mp hu)
    · rw [List.map_map]
      exact certificateChildMarks_pairwise c v xs hn (fun u hu => (hm u).mp hu)
  · intro m
    change m ∈ certificateSubtreeMarks c v ↔ m ∈ certificateMarks c v ∨
      ∃ q ∈ xs.map (certificateVertexState c), m ∈ q.2
    rw [certificateSubtreeMarks_union]
    constructor
    · rintro (hl | ⟨u, hu, hs⟩)
      · exact Or.inl hl
      · exact Or.inr ⟨_, List.mem_map.mpr ⟨u, (hm u).mpr hu, rfl⟩, hs⟩
    · rintro (hl | ⟨q, hq, hs⟩)
      · exact Or.inl hl
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
        exact Or.inr ⟨u, (hm u).mp hu, hs⟩

/-- Integrate all local conditions, with the remaining rare incidence
    identity and enumeration counts supplied explicitly. -/
theorem certificateVertexState_compatible (c : Certificate L h) (v : Fin c.n)
    (xs : List (Fin c.n)) (hn : xs.Nodup)
    (hm : ∀ u, u ∈ xs ↔ u ∈ certificateChildren c v)
    (hlen : xs.length ≤ L.Delta)
    (hr : (certificateVertexLabel c v).val.MarksMatch)
    (hc : ∀ e : L.E,
      ((xs.map (certificateVertexState c)).filter
        fun q => q.1.val.parentColor = some e).length =
        (certificateColoredChildren c v e).card) :
    (certificateRareConfig c).Compatible (certificateVertexState c v)
      (xs.map (certificateVertexState c)) := by
  obtain ⟨hd, hu⟩ := certificateVertexState_marks c v xs hn hm
  refine ⟨⟨by simpa using hlen, hr, ?_, certificateTreeIncMatch c v _ hc, hd, hu⟩,
    certificateVertexLabel_compatible c v, ?_⟩
  · intro q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    exact certificateVertexLabel_child c v u ((hm u).mp hu)
  · intro q hq
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
    exact certificateVertexLabel_edgeCompatible c v u ((hm u).mp hu)

#print axioms certificateVertexLabel_edgeCompatible
#print axioms certificateChildMarks_pairwise
#print axioms certificateVertexState_marks
#print axioms certificateVertexState_compatible


/-- The selected slots reconstruct the original rare multiset exactly. -/
theorem certificateRare_reconstruct (c : Certificate L h) :
    rareEdges (certificateSlotActive c) (certificateMarkOwner c) = c.rare := by
  classical
  have he (e : L.E) (i : Fin (TGraph.switchThreshold L.Delta))
      (hi : certificateSlotActive c e i) :
      (e, rarePair (certificateMarkOwner c) e i) = certificateSlotEdge c e i hi :=
    Prod.ext (certificateSlotEdge_mem c e i hi).2.symm (certificateMarkOwner_pair c e i hi)
  have hn : (rareEdges (certificateSlotActive c) (certificateMarkOwner c)).Nodup := by
    unfold rareEdges
    apply nodup_map_on _ _ (activeSlots (certificateSlotActive c)).nodup
    intro x hx y hy hh
    have hx' := (mem_activeSlots x).mp (show x ∈ activeSlots (certificateSlotActive c) from hx)
    have hy' := (mem_activeSlots y).mp (show y ∈ activeSlots (certificateSlotActive c) from hy)
    rcases x with ⟨e,i⟩
    rcases y with ⟨f,j⟩
    have hef : e = f := congrArg Prod.fst hh
    subst f
    exact Prod.ext rfl (certificateSlotEdge_injective c e i j hx' hy'
      ((he e i hx').symm.trans (hh.trans (he e j hy'))))
  apply (Multiset.Nodup.ext hn (certificateRare_nodup c)).mpr
  intro p
  constructor
  · intro hp
    obtain ⟨e,i,hi,rfl⟩ := mem_rareEdges.mp hp
    rw [he e i hi]
    exact (certificateSlotEdge_mem c e i hi).1
  · intro hp
    let e := p.1
    let q : {p // p ∈ certificateRareColor c e} :=
      ⟨p, (certificateRareColor_mem c e p).mpr ⟨hp,rfl⟩⟩
    let j := certificateRareEnum c e q
    let i : Fin (TGraph.switchThreshold L.Delta) :=
      ⟨j.val, lt_trans j.isLt (certificateRareColor_lt c e)⟩
    have hi : certificateSlotActive c e i := j.isLt
    apply mem_rareEdges.mpr
    refine ⟨e,i,hi,(he e i hi).trans ?_⟩
    change ((certificateRareEnum c e).symm j).val = p
    rw [Equiv.symm_apply_apply]

private theorem markedSlots_card_owners {labels : V → LocalLabel L} {active owner}
    (h : UniqueOwners labels active owner) (e : L.E) (v : V) (side : Bool) :
    (((activeSlots active).filter (fun k => k.1 = e)).filter
      (fun k => (k.1, k.2, side) ∈ (labels v).marks)).card =
    (((labels v).marks.filter (fun m => m.1 = e)).filter
      (fun m => m.2.2 = side)).card := by
  classical
  apply Finset.card_bij (fun k _ => (k.1, k.2, side))
  · intro k hk
    obtain ⟨hk, hm⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨hm, (Finset.mem_filter.mp hk).2⟩, rfl⟩
  · intro k hk j hj heq
    exact Prod.ext (congrArg (fun m : Mark L => m.1) heq)
      (congrArg (fun m : Mark L => m.2.1) heq)
  · intro m hm
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hm
    have heq : (m.1, m.2.1, side) = m := by
      rcases m with ⟨c, i, b⟩
      change b = side at hs
      subst b
      rfl
    refine ⟨(m.1, m.2.1), Finset.mem_filter.mpr ⟨?_, ?_⟩, heq⟩
    · exact Finset.mem_filter.mpr ⟨(mem_activeSlots _).mpr ((h v m).mp hm).1, he⟩
    · change (m.1, m.2.1, side) ∈ (labels v).marks
      rw [heq]
      exact hm


theorem certificateVertexLabel_marksMatch (c : Certificate L h) (v : Fin c.n) :
    (certificateVertexLabel c v).val.MarksMatch := by
  classical
  let labels := fun w => (certificateVertexLabel c w).val
  have ho : UniqueOwners labels (certificateSlotActive c) (certificateMarkOwner c) :=
    fun w m => certificateMarks_mem c w m
  intro e
  change (mk' c.typing c.rare).inc e v = ((labels v).marks.filter fun m => m.1 = e).card
  rw [← certificateRare_reconstruct c]
  change (mk' (fun w => (labels w).atomType) (rareEdges (certificateSlotActive c)
    (certificateMarkOwner c))).inc e v = _
  rw [rareEdges_inc_sum]
  calc
    _ = ∑ k ∈ (activeSlots (certificateSlotActive c)).filter (fun k => k.1 = e),
        ((if (k.1,k.2,false) ∈ (labels v).marks then 1 else 0) +
         (if (k.1,k.2,true) ∈ (labels v).marks then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have ha := (mem_activeSlots k).mp (Finset.mem_filter.mp hk).1
      rw [rarePair_smult]
      have hf := (ho v (k.1,k.2,false)).trans (and_iff_right ha)
      have ht := (ho v (k.1,k.2,true)).trans (and_iff_right ha)
      simp only [hf,ht]
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_indicator_card, sum_indicator_card,
        markedSlots_card_owners ho e v false, markedSlots_card_owners ho e v true,
        ← sum_indicator_card, ← sum_indicator_card, ← Finset.sum_add_distrib]
      calc
        _ = ∑ m ∈ (labels v).marks.filter (fun m => m.1 = e), (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro m hm
          cases hb : m.2.2 <;> simp [hb]
        _ = _ := by simp

noncomputable def certificateChildrenList (c : Certificate L h) (v : Fin c.n) :
    List (Fin c.n) := (certificateChildren c v).toList

theorem certificateChildrenList_nodup (c : Certificate L h) (v : Fin c.n) :
    (certificateChildrenList c v).Nodup := by
  classical
  exact (certificateChildren c v).nodup_toList

theorem certificateChildrenList_mem (c : Certificate L h) (v u : Fin c.n) :
    u ∈ certificateChildrenList c v ↔ u ∈ certificateChildren c v := by
  classical
  simp [certificateChildrenList]

theorem certificateChildrenList_length (c : Certificate L h) (v : Fin c.n) :
    (certificateChildrenList c v).length = (certificateChildren c v).card := by
  classical
  simp [certificateChildrenList]

theorem certificateChildrenList_color (c : Certificate L h) (v : Fin c.n) (e : L.E) :
    (((certificateChildrenList c v).map (certificateVertexState c)).filter
      fun q => q.1.val.parentColor = some e).length = (certificateColoredChildren c v e).card := by
  classical
  rw [filter_map_length_eq]
  change ((certificateChildrenList c v).filter
    fun u => certificateParentColor c u = some e).length = _
  let xs := (certificateChildrenList c v).filter fun u => certificateParentColor c u = some e
  have hn : xs.Nodup := (certificateChildrenList_nodup c v).filter _
  have he : xs.toFinset = certificateColoredChildren c v e := by
    ext u
    simp [xs, certificateChildrenList_mem, certificateColoredChildren]
  rw [← he]
  exact (List.toFinset_card_of_nodup hn).symm

theorem certificateVertexState_compatible_full (c : Certificate L h) (v : Fin c.n) :
    (certificateRareConfig c).Compatible (certificateVertexState c v)
      ((certificateChildrenList c v).map (certificateVertexState c)) := by
  apply certificateVertexState_compatible c v _ (certificateChildrenList_nodup c v)
    (certificateChildrenList_mem c v)
  · rw [certificateChildrenList_length]
    exact certificateChildren_card_le c v
  · exact certificateVertexLabel_marksMatch c v
  · exact certificateChildrenList_color c v

theorem certificateVertexProduction_exists (c : Certificate L h) (v : Fin c.n) :
    ∃ p : Production (certificateRareConfig c),
      (certificateGrammar (certificateRareConfig c)).lhs p = certificateVertexState c v ∧
      (certificateGrammar (certificateRareConfig c)).rhs p =
        (certificateChildrenList c v).map (certificateVertexState c) :=
  grammar_production_complete _ _ _ (certificateVertexState_compatible_full c v)

noncomputable def certificateVertexProduction (c : Certificate L h) (v : Fin c.n) :
    Production (certificateRareConfig c) :=
  Classical.choose (certificateVertexProduction_exists c v)

theorem certificateVertexProduction_spec (c : Certificate L h) (v : Fin c.n) :
    (certificateGrammar (certificateRareConfig c)).lhs (certificateVertexProduction c v) =
      certificateVertexState c v ∧
    (certificateGrammar (certificateRareConfig c)).rhs (certificateVertexProduction c v) =
      (certificateChildrenList c v).map (certificateVertexState c) :=
  Classical.choose_spec (certificateVertexProduction_exists c v)

#print axioms certificateRare_reconstruct
#print axioms certificateVertexLabel_marksMatch
#print axioms certificateChildrenList_color
#print axioms certificateVertexState_compatible_full
#print axioms certificateVertexProduction_spec

/-- Concatenate forests without changing their preorder labels. -/
def derivationAppendLocal {Q A P : Type*} (G : Trees.Grammar Q A P)
    {xs ys : List Q} (d : G.Derivation xs) (e : G.Derivation ys) :
    G.Derivation (xs ++ ys) :=
  match d with
  | .nil => e
  | .cons p children rest => .cons p children (derivationAppendLocal G rest e)

theorem derivationAppendLocal_labels {Q A P : Type*} (G : Trees.Grammar Q A P)
    {xs ys : List Q} (d : G.Derivation xs) (e : G.Derivation ys) :
    G.labels (derivationAppendLocal G d e) = G.labels d ++ G.labels e := by
  induction d with
  | nil => simp [derivationAppendLocal]
  | cons p children rest ihc ihr =>
    simp [derivationAppendLocal, ihr, List.append_assoc]

/-- A forest witness retains the original vertex enumeration for the histogram proof. -/
theorem certificateForestWitness (c : Certificate L h) (v : Fin c.n)
    (xs : List (Fin c.n)) (hn : xs.Nodup)
    (hc : ∀ u ∈ xs, u ∈ certificateChildren c v)
    (ht : ∀ u ∈ xs, ∃ d : (certificateGrammar (certificateRareConfig c)).Tree
      (certificateVertexState c u), ∃ vs : List (Fin c.n),
      vs.Nodup ∧ (∀ w, w ∈ vs ↔ CertificateDescendant c u w) ∧
      (certificateGrammar (certificateRareConfig c)).labels d = vs.map (certificateVertexLabel c)) :
    ∃ d : (certificateGrammar (certificateRareConfig c)).Derivation
      (xs.map (certificateVertexState c)), ∃ vs : List (Fin c.n),
      vs.Nodup ∧ (∀ w, w ∈ vs ↔ ∃ u ∈ xs, CertificateDescendant c u w) ∧
      (certificateGrammar (certificateRareConfig c)).labels d = vs.map (certificateVertexLabel c) := by
  induction xs with
  | nil => exact ⟨.nil, [], by simp, by simp, rfl⟩
  | cons u us ih =>
    have hnu := List.nodup_cons.mp hn
    obtain ⟨d, vs, hvn, hvm, hvl⟩ := ht u (by simp)
    obtain ⟨e, ws, hwn, hwm, hwl⟩ := ih hnu.2
      (fun z hz => hc z (by simp [hz])) (fun z hz => ht z (by simp [hz]))
    refine ⟨derivationAppendLocal _ d e, vs ++ ws, ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hvn, hwn, ?_⟩
      intro w hwv hww
      obtain ⟨z, hz, hd⟩ := (hwm w).mp hww
      have hu := hc u (by simp)
      have hz' := hc z (by simp [hz])
      have he := certificateDescendant_same_depth c w u z ((hvm w).mp hwv) hd
        ((certificateChildren_depth c v u hu).trans (certificateChildren_depth c v z hz').symm)
      exact hnu.1 (he.symm ▸ hz)
    · intro w
      simp only [List.mem_append, hvm, hwm, List.mem_cons]
      constructor
      · rintro (hd | ⟨z, hz, hd⟩)
        · exact ⟨u, Or.inl rfl, hd⟩
        · exact ⟨z, Or.inr hz, hd⟩
      · rintro ⟨z, hz, hd⟩
        rcases hz with rfl | hz
        · exact Or.inl hd
        · exact Or.inr ⟨z, hz, hd⟩
    · rw [derivationAppendLocal_labels, hvl, hwl, List.map_append]

/-- Construct a derivation together with a duplicate-free enumeration of its subtree. -/
theorem certificateTreeWitness (c : Certificate L h) (v : Fin c.n) :
    ∃ d : (certificateGrammar (certificateRareConfig c)).Tree (certificateVertexState c v),
      ∃ vs : List (Fin c.n), vs.Nodup ∧
      (∀ w, w ∈ vs ↔ CertificateDescendant c v w) ∧
      (certificateGrammar (certificateRareConfig c)).labels d = vs.map (certificateVertexLabel c) := by
  classical
  suffices H : ∀ k : ℕ, ∀ v : Fin c.n, certificateHeightBudget c v = k →
      ∃ d : (certificateGrammar (certificateRareConfig c)).Tree (certificateVertexState c v),
        ∃ vs : List (Fin c.n), vs.Nodup ∧
        (∀ w, w ∈ vs ↔ CertificateDescendant c v w) ∧
        (certificateGrammar (certificateRareConfig c)).labels d = vs.map (certificateVertexLabel c) by
    exact H _ v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hk
    obtain ⟨d, vs, hn, hm, hl⟩ := certificateForestWitness c v
      (certificateChildrenList c v) (certificateChildrenList_nodup c v)
      (fun u hu => (certificateChildrenList_mem c v u).mp hu)
      (fun u hu => ih _ (hk ▸ certificateHeightBudget_decreases c v u
        ((certificateChildrenList_mem c v u).mp hu)) u rfl)
    let G := certificateGrammar (certificateRareConfig c)
    let p := certificateVertexProduction c v
    have hp := certificateVertexProduction_spec c v
    have hr : G.rhs p = (certificateChildrenList c v).map (certificateVertexState c) := hp.2
    have hs : G.lhs p = certificateVertexState c v := hp.1
    have hcast : ∀ {as bs : List (TreeState L)} (he : as = bs) (f : G.Derivation as),
        G.labels (cast (congrArg G.Derivation he) f) = G.labels f := by
      intro as bs he f
      subst bs
      rfl
    let children : G.Derivation (G.rhs p) :=
      cast (congrArg G.Derivation hr.symm) d
    have ht : [G.lhs p] = [certificateVertexState c v] :=
      congrArg (fun q => [q]) hs
    let tree : G.Tree (certificateVertexState c v) :=
      cast (congrArg G.Derivation ht) (Trees.Grammar.Derivation.cons p children .nil)
    have htree : G.labels tree = certificateVertexLabel c v :: G.labels d := by
      have hlabel : G.label p = certificateVertexLabel c v := by
        change (certificateGrammar (certificateRareConfig c)).label p = _
        rw [grammar_label_eq, hp.1]
        rfl
      change G.labels (cast (congrArg G.Derivation ht)
        (Trees.Grammar.Derivation.cons p children .nil)) = _
      rw [hcast ht, G.labels_cons, G.labels_nil, List.append_nil, hlabel]
      exact congrArg (List.cons (certificateVertexLabel c v)) (hcast hr.symm d)
    refine ⟨tree, v :: vs, List.nodup_cons.mpr ⟨?_, hn⟩, ?_, ?_⟩
    · intro hv
      obtain ⟨u, hu, hd⟩ := (hm v).mp hv
      have h1 := certificateChildren_depth c v u ((certificateChildrenList_mem c v u).mp hu)
      have h2 := certificateDescendant_depth c u v hd
      omega
    · intro w
      rw [List.mem_cons, hm, certificateDescendant_cases]
      simp only [certificateChildrenList_mem, eq_comm]
    · rw [htree, hl]
      rfl

/-- Every vertex belongs to the subtree of the chosen root. -/
theorem certificateRoot_descendant (c : Certificate L h) (v : Fin c.n) :
    CertificateDescendant c (certificateRoot c) v := by
  suffices H : ∀ k : ℕ, ∀ v : Fin c.n, certificateDepth c v = k →
      CertificateDescendant c (certificateRoot c) v by exact H _ v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hk
    by_cases hv : v = certificateRoot c
    · rw [hv]
      exact .refl _
    · have hp := (certificateParent_spec c v hv).2
      have hd := ih _ (show certificateDepth c (certificateParent c v) < k by omega) _ rfl
      have hc := (certificateChildren_mem c (certificateParent c v) v).mpr ⟨hv, rfl⟩
      have extend : ∀ a b : Fin c.n, CertificateDescendant c a b →
          ∀ z : Fin c.n, z ∈ certificateChildren c b → CertificateDescendant c a z := by
        intro a b hab
        induction hab with
        | refl =>
          intro z hz
          exact .step hz (.refl _)
        | step hu hw ih' =>
          intro z hz
          exact .step hu (ih' z hz)
      exact extend _ _ hd v hc

theorem certificateRoot_accepts (c : Certificate L h) :
    (certificateRareConfig c).Accepts (certificateVertexState c (certificateRoot c)) := by
  refine ⟨certificateParentColor_root c, ?_⟩
  intro m
  change m ∈ certificateSubtreeMarks c (certificateRoot c) ↔ _
  rw [certificateSubtreeMarks_mem]
  exact (and_iff_left (certificateRoot_descendant c _)).trans
    (certificateRareConfig_slot c _ _).symm

/-- Accepted derivation with an enumeration retained for the next histogram step. -/
theorem certificateAcceptedWitness (c : Certificate L h) :
    ∃ d : AcceptedDerivation (certificateRareConfig c), ∃ vs : List (Fin c.n),
      vs.Nodup ∧ (∀ w, w ∈ vs) ∧
      (certificateGrammar (certificateRareConfig c)).labels d.tree = vs.map (certificateVertexLabel c) := by
  obtain ⟨d, vs, hn, hm, hl⟩ := certificateTreeWitness c (certificateRoot c)
  exact ⟨⟨certificateRareConfig_valid c, certificateVertexState c (certificateRoot c),
    certificateRoot_accepts c, d⟩, vs, hn, fun w => (hm w).mpr (certificateRoot_descendant c w), hl⟩

#print axioms derivationAppendLocal_labels
#print axioms certificateForestWitness
#print axioms certificateTreeWitness
#print axioms certificateRoot_descendant
#print axioms certificateRoot_accepts
#print axioms certificateAcceptedWitness


/-- A duplicate-free list enumerates its underlying finite set with unit multiplicity. -/
private theorem weightedListFinset {A : Type*} [DecidableEq A]
    (xs : List A) (hn : xs.Nodup) (w : A → ℕ) :
    (xs.map w).sum = ∑ a ∈ xs.toFinset, w a := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hh := List.nodup_cons.mp hn
    have ha : a ∉ xs.toFinset := by simpa using hh.1
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha, ih hh.2]

private theorem weightedListGet {A : Type*} (xs : List A) (w : A → ℕ) :
    (∑ i : Fin xs.length, w (xs.get i)) = (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    change (∑ i : Fin (xs.length + 1), w ((a :: xs).get i)) = _
    rw [Fin.sum_univ_succ]
    change w a + (∑ i : Fin xs.length, w (xs.get i)) = _
    rw [ih, List.map_cons, List.sum_cons]

/-- The witness enumeration preserves every natural-valued label weight. -/
theorem certificateWitness_weight (c : Certificate L h)
    (d : AcceptedDerivation (certificateRareConfig c)) (vs : List (Fin c.n))
    (hn : vs.Nodup) (hm : ∀ v, v ∈ vs)
    (hl : (certificateGrammar (certificateRareConfig c)).labels d.tree =
      vs.map (certificateVertexLabel c)) (w : LocalLabel.Alphabet L → ℕ) :
    (∑ a : LocalLabel.Alphabet L, d.histogram a * w a) =
      ∑ v : Fin c.n, w (certificateVertexLabel c v) := by
  classical
  change (∑ a : LocalLabel.Alphabet L,
    ((certificateGrammar (certificateRareConfig c)).labels d.tree).count a * w a) = _
  rw [← sum_get_eq_count_local, weightedListGet, hl, List.map_map]
  have hu : vs.toFinset = Finset.univ := by
    ext v
    simp [hm v]
  rw [weightedListFinset vs hn, hu]
  rfl

theorem certificateVertexProfile_predicate (c : Certificate L h)
    (v : Fin c.n) (p : L.Profile) :
    (c.typing v = p.1 ∧
      (fun e => (mk' c.typing (c.tree + c.rare)).inc e v + c.b v e) =
        (p.2 : L.E → ℕ)) ↔ LocalLabel.toProfile (certificateVertexLabel c v) = p := by
  have ht : (fun e => (mk' c.typing (c.tree + c.rare)).inc e v + c.b v e) =
      (certificateVertexLabel c v).val.total := (funext (certificateTotal_eq c v)).symm
  rw [ht]
  constructor
  · rintro ⟨ha, hb⟩
    cases p with
    | mk t q =>
      change (certificateVertexLabel c v).val.atomType = t at ha
      cases ha
      have hq : (⟨(certificateVertexLabel c v).val.total,
        (certificateVertexLabel c v).property⟩ :
        {q // q ∈ L.Q (certificateVertexLabel c v).val.atomType}) = q := Subtype.ext hb
      exact congrArg (fun q => (⟨(certificateVertexLabel c v).val.atomType, q⟩ : L.Profile)) hq
  · intro he
    exact ⟨congrArg (fun p : L.Profile => p.1) he,
      congrArg (fun p : L.Profile => (p.2 : L.E → ℕ)) he⟩

theorem accepted_of_certificate (c : Certificate L h) :
    ∃ (C : RareConfig L) (d : AcceptedDerivation C) (rab : L.E → ℕ),
      HistogramBalances d.histogram rab ∧ histogramProfile d.histogram = h := by
  classical
  obtain ⟨d, vs, hn, hm, hl⟩ := certificateAcceptedWitness c
  have hw := certificateWitness_weight c d vs hn hm hl
  have hr (e : L.E) (t : L.T) : histogramResidual d.histogram e t =
      ∑ v ∈ Finset.univ.filter (fun v : Fin c.n => c.typing v = t), c.b v e := by
    unfold histogramResidual
    rw [hw, Finset.sum_filter]
    rfl
  refine ⟨certificateRareConfig c, d, c.rab, ⟨c.abundant_big, ?_, ?_⟩, ?_⟩
  · intro e t₁ t₂ he ht
    rw [hr, hr]
    exact c.balance_het e t₁ t₂ he ht
  · intro e t he
    rw [hr]
    exact c.balance_hom e t he
  · funext p
    unfold histogramProfile
    rw [hw, ← c.hist_ok p]
    have hf : (Finset.univ.filter (fun v : Fin c.n =>
      LocalLabel.toProfile (certificateVertexLabel c v) = p)) =
      Finset.univ.filter (fun v : Fin c.n => c.typing v = p.1 ∧
        (fun e => (mk' c.typing (c.tree + c.rare)).inc e v + c.b v e) =
          (p.2 : L.E → ℕ)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (certificateVertexProfile_predicate c v p).symm
    rw [← hf, ← Finset.sum_filter]
    simp

/-- Exact reduction of connected realizability to finite grammar histograms. -/
theorem realizable_iff_accepted (h : Histogram L) :
    Realizable L h ↔ ∃ (C : RareConfig L) (d : AcceptedDerivation C) (rab : L.E → ℕ),
      HistogramBalances d.histogram rab ∧ histogramProfile d.histogram = h := by
  constructor
  · intro hr
    obtain ⟨c⟩ := certificate_of_realizable h hr
    exact accepted_of_certificate c
  · rintro ⟨C, d, rab, hb, he⟩
    rw [← he]
    exact realizable_of_accepted d rab hb

#print axioms certificateWitness_weight
#print axioms certificateVertexProfile_predicate
#print axioms accepted_of_certificate
#print axioms realizable_iff_accepted

end ReverseEncoding

end
end Encoding
end ConnectedSpectra
