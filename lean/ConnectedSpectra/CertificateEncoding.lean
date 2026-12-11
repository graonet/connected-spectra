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

end ForestEnumeration

end
end Encoding
end ConnectedSpectra
