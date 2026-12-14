import ConnectedSpectra.TreeAutomata
import ConnectedSpectra.Semilinear

namespace ConnectedSpectra
namespace Trees
namespace Grammar

variable {Q A P : Type*} (G : Grammar Q A P)

/-- The arithmetic balance of a production multiset, represented by a list. -/
def Balanced [DecidableEq Q] (s : Q) (ps : List P) : Prop :=
  ∀ q, G.parentCount ps q = ([s] : List Q).count q + G.childCount ps q

/-- Accessibility depends only on the support, not on multiplicities. -/
def Accessible (s : Q) (ps : List P) : Prop :=
  ∀ p ∈ ps, G.Reach ps s (G.lhs p)

theorem tree_balanced [DecidableEq Q] {s : Q} (d : G.Tree s) :
    G.Balanced s (G.productions d) := fun q => G.tree_balance d q

theorem tree_support_accessible {s : Q} (d : G.Tree s) :
    G.Accessible s (G.productions d) := fun p hp => G.tree_accessible d p hp

/-- Weighted sums over occurrences can be computed from their histogram. -/
theorem weighted_count [Fintype P] [DecidableEq P]
    (ps : List P) (w : P → ℕ) :
    (ps.map w).sum = ∑ p : P, ps.count p * w p := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have hc (p : P) : (a :: ps).count p = (if p = a then 1 else 0) + ps.count p := by
      by_cases h : p = a
      · subst p
        simp [List.count_cons, Nat.add_comm]
      · have ha : a ≠ p := Ne.symm h
        simp [List.count_cons, h, ha]
    simp only [hc, Nat.add_mul, Finset.sum_add_distrib]
    simp

/-- Number of parent nodes, expressed in production coordinates. -/
def parentWeight [DecidableEq Q] (q : Q) (p : P) : ℕ :=
  if G.lhs p = q then 1 else 0

theorem parentCount_weight [DecidableEq Q] (ps : List P) (q : Q) :
    G.parentCount ps q = (ps.map (G.parentWeight q)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change ((G.lhs p :: ps.map G.lhs).count q) =
      G.parentWeight q p + (ps.map (G.parentWeight q)).sum
    change (ps.map G.lhs).count q = (ps.map (G.parentWeight q)).sum at ih
    rw [List.count_cons, ← ih]
    unfold parentWeight
    by_cases hp : G.lhs p = q
    · have hb : (G.lhs p == q) = true := by rw [hp]; exact beq_self_eq_true q
      rw [if_pos hp, if_pos hb]
      omega
    · have hb : ¬ (G.lhs p == q) = true := fun he => hp (eq_of_beq he)
      rw [if_neg hp, if_neg hb]
      omega

/-- The balance equations in finite-dimensional natural coordinates. -/
def HistogramBalanced [Fintype P] [DecidableEq Q] (s : Q) (x : P → ℕ) : Prop :=
  ∀ q, (∑ p : P, x p * G.parentWeight q p) =
    ([s] : List Q).count q + ∑ p : P, x p * (G.rhs p).count q

theorem balanced_iff_histogram [Fintype P] [DecidableEq P] [DecidableEq Q]
    (s : Q) (ps : List P) :
    G.Balanced s ps ↔ G.HistogramBalanced s (fun p => ps.count p) := by
  unfold Balanced HistogramBalanced
  simp only [G.parentCount_weight, childCount, weighted_count]

noncomputable def activeProductions [Fintype P] (x : P → ℕ) : List P := by
  classical
  exact (Finset.univ.filter fun p => 0 < x p).toList

theorem mem_activeProductions [Fintype P] (x : P → ℕ) (p : P) :
    p ∈ activeProductions x ↔ 0 < x p := by
  classical
  simp [activeProductions]

def HistogramAccessible [Fintype P] (s : Q) (x : P → ℕ) : Prop :=
  G.Accessible s (activeProductions x)

theorem accessible_congr {ps ts : List P}
    (he : ∀ p, p ∈ ps ↔ p ∈ ts) (s : Q) :
    G.Accessible s ps ↔ G.Accessible s ts := by
  constructor
  · intro h p hp
    exact G.reach_mono (fun r hr => (he r).mp hr) (h p ((he p).mpr hp))
  · intro h p hp
    exact G.reach_mono (fun r hr => (he r).mpr hr) (h p ((he p).mp hp))

theorem accessible_iff_histogram [Fintype P] [DecidableEq P]
    (s : Q) (ps : List P) :
    G.Accessible s ps ↔ G.HistogramAccessible s (fun p => ps.count p) := by
  unfold HistogramAccessible
  apply G.accessible_congr
  intro p
  rw [mem_activeProductions]
  exact (List.count_pos_iff).symm

theorem productionHistogram_necessary [Fintype P] [DecidableEq P] [DecidableEq Q]
    {s : Q} (d : G.Tree s) :
    G.HistogramBalanced s (G.productionHistogram d) ∧
      G.HistogramAccessible s (G.productionHistogram d) :=
  ⟨(G.balanced_iff_histogram s _).mp (G.tree_balanced d),
    (G.accessible_iff_histogram s _).mp (G.tree_support_accessible d)⟩

/-- A single firing replaces one pending state by its ordered children.
    The prefix and suffix allow firing at any position in the frontier. -/
inductive Firing (p : P) : List Q → List Q → Prop where
  | atPosition (pre post : List Q) :
      Firing p (pre ++ G.lhs p :: post) (pre ++ G.rhs p ++ post)

/-- Execution with an explicit list of production occurrences. -/
inductive Execution : List Q → List P → List Q → Prop where
  | nil (m : List Q) : Execution m [] m
  | cons {m n k : List Q} {p : P} {ps : List P}
      (step : G.Firing p m n) (tail : Execution n ps k) :
      Execution m (p :: ps) k

theorem firing_balance [DecidableEq Q] {p : P} {m n : List Q}
    (h : G.Firing p m n) (q : Q) :
    m.count q + (G.rhs p).count q = n.count q + [G.lhs p].count q := by
  cases h with
  | atPosition pre post =>
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega

theorem execution_balance [DecidableEq Q] {m n : List Q} {ps : List P}
    (h : G.Execution m ps n) (q : Q) :
    m.count q + G.childCount ps q = n.count q + G.parentCount ps q := by
  induction h with
  | nil m => simp [childCount, parentCount]
  | cons step tail ih =>
    have hs := G.firing_balance step q
    simp only [childCount, parentCount, List.map_cons, List.sum_cons,
      List.count_cons, List.count_nil] at *
    omega

theorem execution_append {m n k : List Q} {ps ts : List P}
    (h : G.Execution m ps n) (ht : G.Execution n ts k) :
    G.Execution m (ps ++ ts) k := by
  induction h with
  | nil => exact ht
  | cons step tail ih => exact Execution.cons step (ih ht)

theorem execution_balanced [DecidableEq Q] {s : Q} {ps : List P}
    (h : G.Execution [s] ps []) : G.Balanced s ps := by
  intro q
  have hh := G.execution_balance h q
  rw [List.count_nil, zero_add] at hh
  exact hh.symm

/-- A firing remains valid in a larger frontier. -/
theorem firing_context {p : P} {m n : List Q}
    (h : G.Firing p m n) (l r : List Q) :
    G.Firing p (l ++ m ++ r) (l ++ n ++ r) := by
  cases h with
  | atPosition pre post =>
    simpa only [List.append_assoc, List.cons_append] using
      (Firing.atPosition (G := G) (p := p) (l ++ pre) (post ++ r))

/-- An entire execution can be performed inside a fixed context. -/
theorem execution_context {m n : List Q} {ps : List P}
    (h : G.Execution m ps n) (l r : List Q) :
    G.Execution (l ++ m ++ r) ps (l ++ n ++ r) := by
  induction h with
  | nil => exact Execution.nil _
  | cons step tail ih =>
    exact Execution.cons (G.firing_context step l r) ih

/-- A firing is executable whenever its left-hand state is present. -/
theorem firing_exists {p : P} {m : List Q}
    (h : G.lhs p ∈ m) : ∃ n, G.Firing p m n := by
  obtain ⟨l, r, hr⟩ := List.append_of_mem h
  subst m
  exact ⟨_, Firing.atPosition l r⟩

/-- A production can be fired from its singleton left-hand frontier. -/
theorem firing_singleton (p : P) : G.Firing p [G.lhs p] (G.rhs p) := by
  simpa only [List.nil_append, List.append_nil] using
    (Firing.atPosition (G := G) (p := p) [] [])

/-- A support path can be executed to expose its final state.
    This does not yet impose a budget on production multiplicities. -/
theorem reach_exposes {ps : List P} {a b : Q}
    (h : G.Reach ps a b) :
    ∃ (ts : List P) (m : List Q),
      G.Execution [a] ts m ∧ b ∈ m ∧ ∀ p ∈ ts, p ∈ ps := by
  induction h with
  | refl =>
    exact ⟨[], [a], Execution.nil _, List.mem_cons_self a [], by simp⟩
  | step p hp hb h ih =>
    obtain ⟨ts, m, he, hm, hs⟩ := ih
    obtain ⟨l, r, hr⟩ := List.append_of_mem hm
    subst m
    have hf := Firing.atPosition (G := G) (p := p) l r
    have hx := G.execution_append he (Execution.cons hf (Execution.nil _))
    refine ⟨ts ++ [p], l ++ G.rhs p ++ r, hx, ?_, ?_⟩
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hb)))
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact hs t ht
      · have ht' : t = p := List.mem_singleton.mp ht
        subst t
        exact hp

/-- After consuming a prefix of a balanced budget, the remaining
    budget has exactly the balance required by the current frontier. -/
theorem residual_balance [DecidableEq Q] {s : Q} {us vs : List P}
    {m : List Q} (hb : G.Balanced s (us ++ vs))
    (he : G.Execution [s] us m) (q : Q) :
    G.parentCount vs q = m.count q + G.childCount vs q := by
  have h := hb q
  have e := G.execution_balance he q
  simp only [parentCount, childCount, List.map_append, List.count_append,
    List.sum_append] at h e ⊢
  omega

/-- A residual budget whose balance covers a nonempty frontier always
    contains a production that can fire. -/
theorem residual_enabled [DecidableEq Q] {m : List Q} {vs : List P}
    (hb : ∀ q, G.parentCount vs q = m.count q + G.childCount vs q)
    (hm : m ≠ []) : ∃ p ∈ vs, G.lhs p ∈ m := by
  cases m with
  | nil => exact (hm rfl).elim
  | cons q qs =>
    have hq : q ∈ q :: qs := List.mem_cons_self q qs
    have hc : 0 < (q :: qs).count q := List.count_pos_iff.mpr hq
    have hp : 0 < G.parentCount vs q := by
      have hh := hb q
      omega
    change 0 < (vs.map G.lhs).count q at hp
    obtain ⟨p, hmem, heq⟩ := List.mem_map.mp (List.count_pos_iff.mp hp)
    refine ⟨p, hmem, ?_⟩
    rw [heq]
    exact hq

/-- Removing an enabled occurrence preserves the residual balance.
    The occurrence is singled out by a prefix and suffix of the budget. -/
theorem residual_fire [DecidableEq Q] {m n : List Q} {p : P}
    {l r : List P}
    (hb : ∀ q, G.parentCount (l ++ p :: r) q =
      m.count q + G.childCount (l ++ p :: r) q)
    (hf : G.Firing p m n) :
    ∀ q, G.parentCount (l ++ r) q = n.count q + G.childCount (l ++ r) q := by
  intro q
  have h := hb q
  have e := G.firing_balance hf q
  simp only [parentCount, childCount, List.map_append, List.map_cons,
    List.count_append, List.count_cons, List.count_nil, List.sum_append,
    List.sum_cons] at h e ⊢
  omega

/-- A balanced residual budget can be executed until the frontier is empty,
    without exceeding any production multiplicity. The unused budget is
    itself balanced at the empty frontier. -/
theorem residual_drain [DecidableEq Q] [DecidableEq P]
    (m : List Q) (vs : List P)
    (hb : ∀ q, G.parentCount vs q = m.count q + G.childCount vs q) :
    ∃ us ws : List P, G.Execution m us [] ∧
      (∀ p, vs.count p = us.count p + ws.count p) ∧
      (∀ q, G.parentCount ws q = G.childCount ws q) := by
  by_cases hm : m = []
  · subst m
    exact ⟨[], vs, Execution.nil _, by simp, by simpa using hb⟩
  · obtain ⟨p, hp, hpm⟩ := G.residual_enabled hb hm
    obtain ⟨l, r, hr⟩ := List.append_of_mem hp
    have hlen : (l ++ r).length < vs.length := by
      rw [hr]
      simp only [List.length_append, List.length_cons]
      omega
    subst vs
    obtain ⟨n, hf⟩ := G.firing_exists (p := p) hpm
    have hb' := G.residual_fire hb hf
    obtain ⟨us, ws, he, hc, hw⟩ := residual_drain n (l ++ r) hb'
    refine ⟨p :: us, ws, Execution.cons hf he, ?_, hw⟩
    intro t
    have ht := hc t
    simp only [List.count_append, List.count_cons] at ht ⊢
    omega
termination_by vs.length
decreasing_by
  all_goals
    simp_wf
    simp only [List.length_append, List.length_cons] at *
    omega

/-- Positive parent count is equivalent to the presence of a producer. -/
theorem parentCount_pos_iff [DecidableEq Q] (ps : List P) (q : Q) :
    0 < G.parentCount ps q ↔ ∃ p ∈ ps, G.lhs p = q := by
  change 0 < (ps.map G.lhs).count q ↔ _
  rw [List.count_pos_iff]
  exact List.mem_map

/-- Every child of an occurrence contributes to the child count. -/
theorem childCount_pos_of_mem [DecidableEq Q] {ps : List P} {p : P}
    {q : Q} (hp : p ∈ ps) (hq : q ∈ G.rhs p) :
    0 < G.childCount ps q := by
  obtain ⟨l, r, hr⟩ := List.append_of_mem hp
  subst ps
  have hc : 0 < (G.rhs p).count q := List.count_pos_iff.mpr hq
  simp only [childCount, List.map_append, List.map_cons,
    List.sum_append, List.sum_cons]
  omega

/-- A completed execution consumes a producer for each of its child states. -/
theorem balanced_child_parent [DecidableEq Q] {s : Q} {us : List P}
    (hb : G.Balanced s us) {p : P} (hp : p ∈ us)
    {q : Q} (hq : q ∈ G.rhs p) : ∃ t ∈ us, G.lhs t = q := by
  apply (G.parentCount_pos_iff us q).mp
  have hc := G.childCount_pos_of_mem hp hq
  have hh := hb q
  omega

/-- An accessible budget cannot split into a completed part and a nonempty
    residual part with disjoint sets of left-hand states. -/
theorem residual_shared_state [DecidableEq Q] [DecidableEq P]
    {s : Q} {ps us ws : List P}
    (ha : G.Accessible s ps) (hb : G.Balanced s us)
    (hc : ∀ p, ps.count p = us.count p + ws.count p)
    (hw : ws ≠ []) :
    ∃ p ∈ us, ∃ t ∈ ws, G.lhs p = G.lhs t := by
  classical
  by_contra hn
  have hroot : ∃ p ∈ us, G.lhs p = s := by
    apply (G.parentCount_pos_iff us s).mp
    have hh := hb s
    have hs : 0 < ([s] : List Q).count s :=
      List.count_pos_iff.mpr (List.mem_cons_self s [])
    omega
  have hsplit (p : P) (hp : p ∈ ps) : p ∈ us ∨ p ∈ ws := by
    have hpos := List.count_pos_iff.mpr hp
    have he := hc p
    by_cases hu : p ∈ us
    · exact Or.inl hu
    · right
      apply List.count_pos_iff.mp
      have hz : ¬ 0 < us.count p := fun h => hu (List.count_pos_iff.mp h)
      omega
  have hreach (q : Q) (hr : G.Reach ps s q) :
      ∃ p ∈ us, G.lhs p = q := by
    induction hr with
    | refl => exact hroot
    | step p hp hq hr ih =>
      obtain ⟨t, ht, he⟩ := ih
      rcases hsplit p hp with hu | hv
      · exact G.balanced_child_parent hb hu hq
      · exact (hn ⟨t, ht, p, hv, he⟩).elim
  cases ws with
  | nil => exact hw rfl
  | cons t ts =>
    have ht : t ∈ t :: ts := List.mem_cons_self t ts
    have hp : t ∈ ps := by
      apply List.count_pos_iff.mp
      have hh := hc t
      have hz := List.count_pos_iff.mpr ht
      omega
    obtain ⟨p, hu, he⟩ := hreach (G.lhs t) (ha t hp)
    exact hn ⟨p, hu, t, ht, he⟩

/-- A residual source state, obtained by minimizing its predecessor set. -/
theorem residual_source [Fintype Q] [DecidableEq Q]
    (ws : List P) (hw : ws ≠ []) :
    ∃ a : Q, (∃ p ∈ ws, G.lhs p = a) ∧
      ∀ b : Q, (∃ p ∈ ws, G.lhs p = b) →
        G.Reach ws b a → G.Reach ws a b := by
  classical
  let pred (a : Q) : Finset Q := Finset.univ.filter (fun b => G.Reach ws b a)
  have hex : ∃ n : ℕ, ∃ a : Q, (∃ p ∈ ws, G.lhs p = a) ∧
      (pred a).card = n := by
    cases ws with
    | nil => exact (hw rfl).elim
    | cons p ps => exact ⟨_, G.lhs p, ⟨p, by simp, rfl⟩, rfl⟩
  obtain ⟨a, ha, hcard⟩ := Nat.find_spec hex
  refine ⟨a, ha, ?_⟩
  intro b hb hba
  have hsub : pred b ⊆ pred a := by
    intro c hc
    have hcb : G.Reach ws c b := (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.reach_trans hcb hba⟩
  have hmin : Nat.find hex ≤ (pred b).card :=
    Nat.find_min' hex ⟨b, hb, rfl⟩
  have hle : (pred a).card ≤ (pred b).card := by omega
  have heq : pred b = pred a := Finset.eq_of_subset_of_card_le hsub hle
  have hm : a ∈ pred a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reach.refl _⟩
  rw [← heq] at hm
  exact (Finset.mem_filter.mp hm).2

/-- The selected source component intersects the consumed support. -/
theorem residual_source_shared [DecidableEq Q] [DecidableEq P]
    {s a : Q} {ps us ws : List P}
    (ha : G.Accessible s ps) (hb : G.Balanced s us)
    (hc : ∀ p, ps.count p = us.count p + ws.count p)
    (haw : ∃ p ∈ ws, G.lhs p = a)
    (hsource : ∀ b : Q, (∃ p ∈ ws, G.lhs p = b) →
      G.Reach ws b a → G.Reach ws a b) :
    ∃ b : Q, (∃ p ∈ us, G.lhs p = b) ∧
      G.Reach ws a b ∧ G.Reach ws b a := by
  classical
  have hsplit (p : P) (hp : p ∈ ps) : p ∈ us ∨ p ∈ ws := by
    have hpos := List.count_pos_iff.mpr hp
    have he := hc p
    by_cases hu : p ∈ us
    · exact Or.inl hu
    · right
      apply List.count_pos_iff.mp
      have hz : ¬ 0 < us.count p := fun h => hu (List.count_pos_iff.mp h)
      omega
  have hroot : ∃ p ∈ us, G.lhs p = s := by
    apply (G.parentCount_pos_iff us s).mp
    have hh := hb s
    have hs : 0 < ([s] : List Q).count s :=
      List.count_pos_iff.mpr (List.mem_cons_self s [])
    omega
  have hpath (q : Q) (hr : G.Reach ps s q) :
      G.Reach ws a q → G.Reach ws q a →
      ∃ b : Q, (∃ p ∈ us, G.lhs p = b) ∧
        G.Reach ws a b ∧ G.Reach ws b a := by
    induction hr with
    | refl => intro h1 h2; exact ⟨s, hroot, h1, h2⟩
    | step p hp hq hr ih =>
      intro h1 h2
      rcases hsplit p hp with hu | hv
      · exact ⟨_, G.balanced_child_parent hb hu hq, h1, h2⟩
      · have he : G.Reach ws (G.lhs p) _ := Reach.step p hv hq (Reach.refl _)
        have hback := G.reach_trans he h2
        exact ih (hsource _ ⟨p, hv, rfl⟩ hback) hback
  obtain ⟨p, hp, he⟩ := haw
  have hps : p ∈ ps := by
    apply List.count_pos_iff.mp
    have hh := hc p
    have hz := List.count_pos_iff.mpr hp
    omega
  have hr := ha p hps
  rw [he] at hr
  exact hpath a hr (Reach.refl _) (Reach.refl _)

/-- A path either is stationary or admits a first firing whose occurrence
    can be removed from the budget for the rest of the path. -/
theorem reach_first_remove [DecidableEq P] {ws : List P} {a b : Q}
    (h : G.Reach ws a b) :
    a = b ∨ ∃ (p : P) (l r : List P) (c : Q),
      ws = l ++ p :: r ∧ G.lhs p = a ∧ c ∈ G.rhs p ∧
      G.Reach (l ++ r) c b := by
  induction h with
  | refl => exact Or.inl rfl
  | step t ht hb hr ih =>
    right
    rcases ih with he | ⟨p, l, r, c, hw, hp, hc, htail⟩
    · obtain ⟨l, r, hl⟩ := List.append_of_mem ht
      exact ⟨t, l, r, _, hl, he.symm, hb, Reach.refl _⟩
    · by_cases htp : t = p
      · subst t
        exact ⟨p, l, r, _, hw, hp, hb, Reach.refl _⟩
      · have ht' : t ∈ l ++ r := by
          rw [hw] at ht
          rcases List.mem_append.mp ht with hl | hr'
          · exact List.mem_append.mpr (Or.inl hl)
          · rcases List.mem_cons.mp hr' with he | hh
            · exact (htp he).elim
            · exact List.mem_append.mpr (Or.inr hh)
        exact ⟨p, l, r, c, hw, hp, hc, Reach.step t ht' hb htail⟩

/-- A path ending at the left state of a removed occurrence can be
    truncated before its first use of that production. -/
theorem reach_to_removed_lhs [DecidableEq P] {p : P} {l r : List P}
    {a b : Q} (h : G.Reach (l ++ p :: r) a b) :
    G.Reach (l ++ r) a b ∨ G.Reach (l ++ r) a (G.lhs p) := by
  induction h with
  | refl => exact Or.inl (Reach.refl _)
  | step t ht hb hr ih =>
    rcases ih with hh | hh
    · by_cases he : t = p
      · subst t
        exact Or.inr hh
      · have ht' : t ∈ l ++ r := by
          rcases List.mem_append.mp ht with hl | hr'
          · exact List.mem_append.mpr (Or.inl hl)
          · rcases List.mem_cons.mp hr' with ht' | ht'
            · exact (he ht').elim
            · exact List.mem_append.mpr (Or.inr ht')
        exact Or.inl (Reach.step t ht' hb hh)
    · exact Or.inr hh

/-- Execute a support path without exceeding the available occurrences. -/
theorem reach_budget [DecidableEq P] (ws : List P) (a b : Q)
    (h : G.Reach ws a b) (m : List Q) (hm : a ∈ m) :
    ∃ ts rs : List P, ∃ n : List Q,
      G.Execution m ts n ∧ b ∈ n ∧
      (∀ p, ws.count p = ts.count p + rs.count p) := by
  rcases G.reach_first_remove h with he | ⟨p, l, r, c, hw, hp, hc, ht⟩
  · subst b
    exact ⟨[], ws, m, Execution.nil _, hm, by simp⟩
  · obtain ⟨u, v, huv⟩ := List.append_of_mem hm
    subst m
    have hlen : (l ++ r).length < ws.length := by
      rw [hw]
      simp only [List.length_append, List.length_cons]
      omega
    subst ws
    have hf : G.Firing p (u ++ a :: v) (u ++ G.rhs p ++ v) := by
      rw [← hp]
      exact Firing.atPosition u v
    have hmem : c ∈ u ++ G.rhs p ++ v :=
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hc)))
    obtain ⟨ts, rs, n, hex, hn, hcount⟩ :=
      reach_budget (l ++ r) c b ht _ hmem
    refine ⟨p :: ts, rs, n, Execution.cons hf hex, hn, ?_⟩
    intro t
    have hh := hcount t
    simp only [List.count_append, List.count_cons] at hh ⊢
    omega
termination_by ws.length
decreasing_by
  all_goals
    simp_wf
    simp only [List.length_append, List.length_cons] at *
    omega

/-- A nonempty return path can be executed within the residual budget. -/
theorem residual_return [DecidableEq P] {ws : List P} {a b : Q}
    {p : P} (hp : p ∈ ws) (ha : G.lhs p = a)
    (hb : b ∈ G.rhs p) (hr : G.Reach ws b a) :
    ∃ ts rs : List P, ∃ n : List Q,
      G.Execution [a] ts n ∧ a ∈ n ∧ ts ≠ [] ∧
      (∀ t, ws.count t = ts.count t + rs.count t) := by
  obtain ⟨l, r, hw⟩ := List.append_of_mem hp
  subst ws
  have ht : G.Reach (l ++ r) b a := by
    rcases G.reach_to_removed_lhs hr with h | h
    · exact h
    · simpa only [ha] using h
  obtain ⟨ts, rs, n, he, hn, hc⟩ :=
    G.reach_budget (l ++ r) b a ht (G.rhs p) hb
  have hf : G.Firing p [a] (G.rhs p) := by
    rw [← ha]
    exact G.firing_singleton p
  refine ⟨p :: ts, rs, n, Execution.cons hf he, hn, by simp, ?_⟩
  intro t
  have hh := hc t
  simp only [List.count_append, List.count_cons] at hh ⊢
  omega

/-- Executions depend on frontier multiplicities, not their order. -/
theorem execution_transport [DecidableEq Q] {m n : List Q} {ps : List P}
    (he : G.Execution m ps n) (m' : List Q)
    (hc : ∀ q, m'.count q = m.count q) :
    ∃ n', G.Execution m' ps n' ∧ ∀ q, n'.count q = n.count q := by
  induction he generalizing m' with
  | nil => exact ⟨m', Execution.nil _, hc⟩
  | @cons m n k p ps step tail ih =>
    have hm : G.lhs p ∈ m := by
      cases step with
      | atPosition pre post =>
        exact List.mem_append.mpr (Or.inr (List.mem_cons_self _ _))
    have hm' : G.lhs p ∈ m' := by
      apply List.count_pos_iff.mp
      rw [hc]
      exact List.count_pos_iff.mpr hm
    obtain ⟨n', hf⟩ := G.firing_exists (p := p) hm'
    have hn (q : Q) : n'.count q = n.count q := by
      have h1 := G.firing_balance step q
      have h2 := G.firing_balance hf q
      have h3 := hc q
      omega
    obtain ⟨k', hk, hcount⟩ := ih n' hn
    exact ⟨k', Execution.cons hf hk, hcount⟩

/-- A frontier with the multiplicities of a singleton is that singleton. -/
theorem singleton_of_counts [DecidableEq Q] {m : List Q} {a : Q}
    (h : ∀ q, m.count q = ([a] : List Q).count q) : m = [a] := by
  have ha : a ∈ m := by
    apply List.count_pos_iff.mp
    rw [h]
    simp
  obtain ⟨l, r, hr⟩ := List.append_of_mem ha
  have hz (q : Q) : l.count q + r.count q = 0 := by
    have hh := h q
    rw [hr] at hh
    simp only [List.count_append, List.count_cons, List.count_nil] at hh
    omega
  have hl : l = [] := by
    cases l with
    | nil => rfl
    | cons b bs =>
      have hp := List.count_pos_iff.mpr (List.mem_cons_self b bs)
      have hh := hz b
      omega
  have hrr : r = [] := by
    cases r with
    | nil => rfl
    | cons b bs =>
      have hp := List.count_pos_iff.mpr (List.mem_cons_self b bs)
      have hh := hz b
      omega
  simp [hr, hl, hrr]

/-- Close a nonempty return execution using only its unused budget. -/
theorem residual_close [Fintype P] [DecidableEq P] [DecidableEq Q]
    {ws : List P} {a : Q} {ts rs : List P} {m : List Q}
    (hb : ∀ q, G.parentCount ws q = G.childCount ws q)
    (he : G.Execution [a] ts m) (ha : a ∈ m) (ht : ts ≠ [])
    (hc : ∀ p, ws.count p = ts.count p + rs.count p) :
    ∃ cs zs : List P, G.Execution [a] cs [a] ∧ cs ≠ [] ∧
      (∀ p, ws.count p = cs.count p + zs.count p) := by
  obtain ⟨l, r, hr⟩ := List.append_of_mem ha
  have hbal (q : Q) : G.parentCount rs q =
      (l ++ r).count q + G.childCount rs q := by
    have h := hb q
    have e := G.execution_balance he q
    have hp : G.parentCount ws q = G.parentCount ts q + G.parentCount rs q := by
      simp only [G.parentCount_weight, weighted_count, hc, Nat.add_mul,
        Finset.sum_add_distrib]
    have hk : G.childCount ws q = G.childCount ts q + G.childCount rs q := by
      simp only [childCount, weighted_count, hc, Nat.add_mul, Finset.sum_add_distrib]
    rw [hr] at e
    simp only [List.count_append, List.count_cons, List.count_nil] at e ⊢
    omega
  obtain ⟨ds, zs, hd, hdc, _⟩ := G.residual_drain (l ++ r) rs hbal
  have hx := G.execution_context hd [a] []
  simp only [List.append_nil] at hx
  have hm (q : Q) : m.count q = ([a] ++ (l ++ r)).count q := by
    rw [hr]
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  obtain ⟨n, hn, hnc⟩ := G.execution_transport hx m hm
  have hn' : n = [a] := singleton_of_counts hnc
  subst n
  refine ⟨ts ++ ds, zs, G.execution_append he hn, ?_, ?_⟩
  · intro hz
    exact ht (List.append_eq_nil.mp hz).1
  · intro p
    have h1 := hc p
    have h2 := hdc p
    rw [List.count_append]
    omega

/-- Insert a closed execution before a firing with the indicated left state. -/
theorem execution_insert [DecidableEq P] {m n : List Q} {us cs : List P}
    {a : Q} (he : G.Execution m us n) (hc : G.Execution [a] cs [a])
    (ha : ∃ p ∈ us, G.lhs p = a) :
    ∃ vs, G.Execution m vs n ∧
      ∀ p, vs.count p = us.count p + cs.count p := by
  induction he with
  | nil => simp at ha
  | @cons m n k p ps step tail ih =>
    by_cases hp : G.lhs p = a
    · have hm : a ∈ m := by
        rw [← hp]
        cases step with
        | atPosition pre post =>
          exact List.mem_append.mpr (Or.inr (List.mem_cons_self _ _))
      obtain ⟨l, r, hr⟩ := List.append_of_mem hm
      have hx := G.execution_context hc l r
      have hloop : G.Execution m cs m := by
        rw [hr]
        simpa only [List.append_assoc, List.singleton_append] using hx
      refine ⟨cs ++ p :: ps, G.execution_append hloop (Execution.cons step tail), ?_⟩
      intro t
      rw [List.count_append]
      omega
    · obtain ⟨t, ht, hta⟩ := ha
      have ht' : t ∈ ps := by
        rcases List.mem_cons.mp ht with h | h
        · subst t
          exact (hp hta).elim
        · exact h
      obtain ⟨vs, hv, hcounts⟩ := ih ⟨t, ht', hta⟩
      refine ⟨p :: vs, Execution.cons step hv, ?_⟩
      intro t
      have hh := hcounts t
      simp only [List.count_cons]
      omega

/-- A homogeneous residual support contains the target of every path
    starting at one of its left states. -/
theorem residual_reach_lhs [DecidableEq Q] {ws : List P} {a b : Q}
    (hb : ∀ q, G.parentCount ws q = G.childCount ws q)
    (ha : ∃ p ∈ ws, G.lhs p = a) (hr : G.Reach ws a b) :
    ∃ p ∈ ws, G.lhs p = b := by
  induction hr with
  | refl => exact ha
  | step p hp hq hr ih =>
    apply (G.parentCount_pos_iff ws _).mp
    rw [hb]
    exact G.childCount_pos_of_mem hp hq

/-- Positive child count has a witnessing production. -/
theorem childCount_pos_exists [DecidableEq Q] (ws : List P) (q : Q)
    (h : 0 < G.childCount ws q) : ∃ p ∈ ws, q ∈ G.rhs p := by
  induction ws with
  | nil => simp [childCount] at h
  | cons p ps ih =>
    simp only [childCount, List.map_cons, List.sum_cons] at h
    by_cases hp : q ∈ G.rhs p
    · exact ⟨p, List.mem_cons_self _ _, hp⟩
    · have hz : ¬ 0 < (G.rhs p).count q := fun ht => hp (List.count_pos_iff.mp ht)
      have ht : 0 < G.childCount ps q := by
        unfold childCount
        omega
      obtain ⟨t, ht, hq⟩ := ih ht
      exact ⟨t, List.mem_cons_of_mem _ ht, hq⟩

/-- Augment a complete execution by a nonempty closed residual execution. -/
theorem residual_augment [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq P]
    {s : Q} {ps us ws : List P}
    (ha : G.Accessible s ps) (he : G.Execution [s] us [])
    (hc : ∀ p, ps.count p = us.count p + ws.count p)
    (hb : ∀ q, G.parentCount ws q = G.childCount ws q) (hw : ws ≠ []) :
    ∃ vs zs cs : List P, G.Execution [s] vs [] ∧ cs ≠ [] ∧
      (∀ p, vs.count p = us.count p + cs.count p) ∧
      (∀ p, ps.count p = vs.count p + zs.count p) := by
  obtain ⟨a, haw, hs⟩ := G.residual_source ws hw
  obtain ⟨b, hbu, hab, hba⟩ := G.residual_source_shared ha
    (G.execution_balanced he) hc haw hs
  have hbw := G.residual_reach_lhs hb haw hab
  have hpos := (G.parentCount_pos_iff ws b).mpr hbw
  rw [hb] at hpos
  obtain ⟨p, hp, hpb⟩ := G.childCount_pos_exists ws b hpos
  have hpa : G.Reach ws (G.lhs p) a :=
    G.reach_trans (Reach.step p hp hpb (Reach.refl _)) hba
  have hbp : G.Reach ws b (G.lhs p) :=
    G.reach_trans hba (hs _ ⟨p, hp, rfl⟩ hpa)
  -- Start the return at the shared state by following a path to the predecessor.
  -- If the predecessor is the shared state, its incoming edge is a loop.
  have hcycle : ∃ t ∈ ws, G.lhs t = b ∧
      ∃ c ∈ G.rhs t, G.Reach ws c b := by
    rcases G.reach_first_remove hbp with h | ⟨t, l, r, c, ht, hl, hchild, htail⟩
    · exact ⟨p, hp, h.symm, b, hpb, Reach.refl _⟩
    · have hsub : ∀ x ∈ l ++ r, x ∈ ws := by
        intro x hx
        rw [ht]
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append.mpr (Or.inl hx)
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hx))
      have ht' : t ∈ ws := by rw [ht]; exact List.mem_append.mpr (Or.inr (List.mem_cons_self _ _))
      exact ⟨t, ht', hl, c, hchild, G.reach_trans (G.reach_mono hsub htail)
        (Reach.step p hp hpb (Reach.refl _))⟩
  obtain ⟨t, ht, hl, c, hchild, hret⟩ := hcycle
  obtain ⟨ts, rs, m, hx, hm, hn, hcounts⟩ := G.residual_return ht hl hchild hret
  obtain ⟨cs, zs, hclosed, hne, hcz⟩ := G.residual_close hb hx hm hn hcounts
  obtain ⟨vs, hv, hvc⟩ := G.execution_insert he hclosed hbu
  refine ⟨vs, zs, cs, hv, hne, hvc, ?_⟩
  intro t
  have h1 := hc t
  have h2 := hcz t
  have h3 := hvc t
  omega

/-- The sum of occurrence counts is the length of the budget. -/
theorem budget_length [Fintype P] [DecidableEq P] (ps : List P) :
    ps.length = ∑ p : P, ps.count p := by
  have h : (ps.map (fun _ => (1 : ℕ))).sum = ps.length := by
    induction ps with
    | nil => rfl
    | cons p rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  simpa only [h, Nat.mul_one] using weighted_count ps (fun _ => (1 : ℕ))

/-- A decomposition of counts is also a decomposition of lengths. -/
theorem budget_length_add [Fintype P] [DecidableEq P]
    {ps us ws : List P} (hc : ∀ p, ps.count p = us.count p + ws.count p) :
    ps.length = us.length + ws.length := by
  rw [budget_length ps, budget_length us, budget_length ws]
  simp only [hc, Finset.sum_add_distrib]

/-- The unused part of a balanced budget after a complete execution
    has homogeneous balance. -/
theorem residual_homogeneous [Fintype P] [DecidableEq P] [DecidableEq Q]
    {s : Q} {ps us ws : List P} (hb : G.Balanced s ps)
    (he : G.Execution [s] us [])
    (hc : ∀ p, ps.count p = us.count p + ws.count p) :
    ∀ q, G.parentCount ws q = G.childCount ws q := by
  intro q
  have h1 := (G.balanced_iff_histogram s ps).mp hb q
  have h2 := (G.balanced_iff_histogram s us).mp (G.execution_balanced he) q
  change (∑ p : P, us.count p * G.parentWeight q p) =
    ([s] : List Q).count q + ∑ p : P, us.count p * (G.rhs p).count q at h2
  simp only [hc, Nat.add_mul, Finset.sum_add_distrib] at h1
  rw [G.parentCount_weight, weighted_count]
  unfold childCount
  rw [weighted_count]
  omega

/-- Repeated augmentation exhausts the budget. Strong induction on the
    unused length avoids a separate recursive termination obligation. -/
theorem execution_exhaust [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq P]
    {s : Q} {ps : List P} (hb : G.Balanced s ps) (ha : G.Accessible s ps)
    (n : ℕ) : ∀ (us ws : List P), ws.length = n →
      G.Execution [s] us [] →
      (∀ p, ps.count p = us.count p + ws.count p) →
      ∃ ts : List P, G.Execution [s] ts [] ∧ ∀ p, ts.count p = ps.count p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro us ws hn he hc
    by_cases hw : ws = []
    · subst ws
      exact ⟨us, he, fun p => by simpa using (hc p).symm⟩
    · obtain ⟨vs, zs, cs, hv, hne, hvc, hzc⟩ :=
        G.residual_augment ha he hc (G.residual_homogeneous hb he hc) hw
      have h1 := budget_length_add hc
      have h2 := budget_length_add hvc
      have h3 := budget_length_add hzc
      have h4 : 0 < cs.length := by
        cases cs with
        | nil => exact (hne rfl).elim
        | cons p rest => simp
      have hlt : zs.length < n := by omega
      exact ih zs.length hlt vs zs rfl hv hzc

/-- Operational sufficiency of balance and accessibility. -/
theorem execution_sufficient [Fintype Q] [Fintype P] [DecidableEq Q] [DecidableEq P]
    {s : Q} {ps : List P} (hb : G.Balanced s ps) (ha : G.Accessible s ps) :
    ∃ ts : List P, G.Execution [s] ts [] ∧ ∀ p, ts.count p = ps.count p := by
  obtain ⟨us, ws, he, hc, _⟩ := G.residual_drain [s] ps hb
  exact G.execution_exhaust hb ha ws.length us ws rfl he hc

/-- Concatenation of derivation forests, preserving production counts. -/
theorem forest_append_counts [DecidableEq P] {xs ys : List Q}
    (d : G.Derivation xs) (e : G.Derivation ys) :
    ∃ f : G.Derivation (xs ++ ys), ∀ p,
      (G.productions f).count p =
        (G.productions d).count p + (G.productions e).count p := by
  induction d with
  | nil => exact ⟨e, by intro p; simp⟩
  | cons a children rest ihc ihr =>
    obtain ⟨f, hf⟩ := ihr
    refine ⟨Derivation.cons a children f, ?_⟩
    intro p
    simp only [productions_cons, List.count_cons, List.count_append]
    rw [hf p]
    omega

/-- Split a forest at a specified boundary of its root list. -/
theorem forest_split_counts [DecidableEq P] (xs ys : List Q)
    (d : G.Derivation (xs ++ ys)) :
    ∃ f : G.Derivation xs, ∃ g : G.Derivation ys, ∀ p,
      (G.productions d).count p =
        (G.productions f).count p + (G.productions g).count p := by
  induction xs with
  | nil => exact ⟨Derivation.nil, d, by intro p; simp⟩
  | cons a xs ih =>
    change G.Derivation (a :: (xs ++ ys)) at d
    cases d with
    | cons b children rest =>
      obtain ⟨f, g, hf⟩ := ih rest
      refine ⟨Derivation.cons b children f, g, ?_⟩
      intro p
      simp only [productions_cons, List.count_cons, List.count_append]
      rw [hf p]
      omega

/-- Reverse a firing by grouping the corresponding child forest. -/
theorem firing_reconstruct [DecidableEq P] {p : P} {m n : List Q}
    (h : G.Firing p m n) (d : G.Derivation n) :
    ∃ f : G.Derivation m, ∀ q,
      (G.productions f).count q = (p :: G.productions d).count q := by
  cases h with
  | atPosition pre post =>
    have transport : ∀ {xs ys : List Q} (hxy : xs = ys)
        (t : G.Derivation xs),
        G.productions (hxy ▸ t : G.Derivation ys) = G.productions t := by
      intro xs ys hxy t
      cases hxy
      rfl
    let hxy := List.append_assoc pre (G.rhs p) post
    let d' : G.Derivation (pre ++ (G.rhs p ++ post)) := hxy ▸ d
    have hd : G.productions d' = G.productions d := transport hxy d
    obtain ⟨left, rest, hl⟩ := G.forest_split_counts pre (G.rhs p ++ post) d'
    obtain ⟨children, right, hr⟩ := G.forest_split_counts (G.rhs p) post rest
    obtain ⟨f, hf⟩ := G.forest_append_counts left (Derivation.cons p children right)
    refine ⟨f, ?_⟩
    intro q
    have h1 := hl q
    have h2 := hr q
    have h3 := hf q
    rw [hd] at h1
    simp only [productions_cons, List.count_cons, List.count_append] at h3 ⊢
    omega

/-- Reverse an execution, preserving all production multiplicities. -/
theorem execution_reconstruct [DecidableEq P] {m n : List Q} {ps : List P}
    (h : G.Execution m ps n) (d : G.Derivation n) :
    ∃ f : G.Derivation m, ∀ q,
      (G.productions f).count q = ps.count q + (G.productions d).count q := by
  induction h with
  | nil => exact ⟨d, by intro q; simp⟩
  | cons step tail ih =>
    obtain ⟨g, hg⟩ := ih d
    obtain ⟨f, hf⟩ := G.firing_reconstruct step g
    refine ⟨f, ?_⟩
    intro q
    rw [hf q]
    simp only [List.count_cons]
    rw [hg q]
    omega

/-- Complete executions yield trees with the same production histogram. -/
theorem tree_of_execution [DecidableEq P] {s : Q} {ps : List P}
    (h : G.Execution [s] ps []) :
    ∃ d : G.Tree s, ∀ p, G.productionHistogram d p = ps.count p := by
  obtain ⟨d, hd⟩ := G.execution_reconstruct h (Derivation.nil : G.Derivation [])
  refine ⟨d, ?_⟩
  intro p
  simpa [productionHistogram] using hd p

/-- Every natural histogram on a finite alphabet is represented by a list. -/
theorem exists_list_histogram [Fintype P] [DecidableEq P] (x : P → ℕ) :
    ∃ ps : List P, ∀ p, ps.count p = x p := by
  classical
  have aux (S : Finset P) : ∃ ps : List P, ∀ p,
      ps.count p = if p ∈ S then x p else 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | @insert a S ha ih =>
      obtain ⟨ps, hps⟩ := ih
      refine ⟨List.replicate (x a) a ++ ps, ?_⟩
      intro p
      rw [List.count_append, hps p]
      by_cases hp : p = a
      · subst p
        simp [ha]
      · have hap : a ≠ p := Ne.symm hp
        simp [List.count_replicate, hp, hap]
  obtain ⟨ps, hps⟩ := aux Finset.univ
  exact ⟨ps, fun p => by simpa using hps p⟩

/-- Arithmetic sufficiency for production histograms. -/
theorem productionHistogram_sufficient [Fintype Q] [Fintype P]
    [DecidableEq Q] [DecidableEq P] (s : Q) (x : P → ℕ)
    (hb : G.HistogramBalanced s x) (ha : G.HistogramAccessible s x) :
    ∃ d : G.Tree s, G.productionHistogram d = x := by
  obtain ⟨ps, hp⟩ := exists_list_histogram x
  have hx : (fun p => ps.count p) = x := funext hp
  have hbal : G.Balanced s ps := (G.balanced_iff_histogram s ps).mpr (by rw [hx]; exact hb)
  have hacc : G.Accessible s ps := (G.accessible_iff_histogram s ps).mpr (by rw [hx]; exact ha)
  obtain ⟨ts, he, ht⟩ := G.execution_sufficient hbal hacc
  obtain ⟨d, hd⟩ := G.tree_of_execution he
  exact ⟨d, funext fun p => (hd p).trans ((ht p).trans (hp p))⟩

/-- Exact arithmetic characterization of production histograms. -/
theorem productionHistogram_iff [Fintype Q] [Fintype P]
    [DecidableEq Q] [DecidableEq P] (s : Q) (x : P → ℕ) :
    (∃ d : G.Tree s, G.productionHistogram d = x) ↔
      G.HistogramBalanced s x ∧ G.HistogramAccessible s x := by
  constructor
  · rintro ⟨d, rfl⟩
    exact G.productionHistogram_necessary d
  · rintro ⟨hb, ha⟩
    exact G.productionHistogram_sufficient s x hb ha

#print axioms exists_list_histogram
#print axioms productionHistogram_sufficient
#print axioms productionHistogram_iff

#print axioms firing_reconstruct
#print axioms execution_reconstruct
#print axioms tree_of_execution

#print axioms forest_append_counts
#print axioms forest_split_counts

#print axioms budget_length
#print axioms budget_length_add
#print axioms residual_homogeneous
#print axioms execution_exhaust
#print axioms execution_sufficient

#print axioms execution_insert
#print axioms residual_reach_lhs
#print axioms childCount_pos_exists
#print axioms residual_augment

#print axioms execution_transport
#print axioms singleton_of_counts
#print axioms residual_close

#print axioms reach_budget
#print axioms residual_return

#print axioms reach_first_remove
#print axioms reach_to_removed_lhs

#print axioms residual_source
#print axioms residual_source_shared

#print axioms parentCount_pos_iff
#print axioms childCount_pos_of_mem
#print axioms balanced_child_parent
#print axioms residual_shared_state

#print axioms residual_drain

#print axioms residual_enabled
#print axioms residual_fire

#print axioms reach_exposes
#print axioms residual_balance

#print axioms firing_context
#print axioms execution_context
#print axioms firing_exists
#print axioms firing_singleton

#print axioms firing_balance
#print axioms execution_balance
#print axioms execution_append
#print axioms execution_balanced

#print axioms weighted_count
#print axioms balanced_iff_histogram
#print axioms accessible_iff_histogram
#print axioms productionHistogram_necessary

/-- Integer-valued linear balance operator. -/
noncomputable def balanceMap [Fintype P] [DecidableEq Q] :
    (P → ℕ) →+ (Q → ℤ) where
  toFun x q := ∑ p : P, (x p : ℤ) *
    ((G.parentWeight q p : ℤ) - ((G.rhs p).count q : ℤ))
  map_zero' := by
    funext q
    simp
  map_add' x y := by
    funext q
    change (∑ p : P, ((x p + y p : ℕ) : ℤ) *
      ((G.parentWeight q p : ℤ) - ((G.rhs p).count q : ℤ))) =
      (∑ p : P, (x p : ℤ) * ((G.parentWeight q p : ℤ) - ((G.rhs p).count q : ℤ))) +
      (∑ p : P, (y p : ℤ) * ((G.parentWeight q p : ℤ) - ((G.rhs p).count q : ℤ)))
    simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]

theorem balanceMap_apply [Fintype P] [DecidableEq Q] (x : P → ℕ) (q : Q) :
    G.balanceMap x q =
      ((∑ p : P, x p * G.parentWeight q p : ℕ) : ℤ) -
      ((∑ p : P, x p * (G.rhs p).count q : ℕ) : ℤ) := by
  change (∑ p : P, (x p : ℤ) *
    ((G.parentWeight q p : ℤ) - ((G.rhs p).count q : ℤ))) = _
  simp only [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_mul]

theorem histogramBalanced_iff_fibre [Fintype P] [DecidableEq Q]
    (s : Q) (x : P → ℕ) :
    G.HistogramBalanced s x ↔
      G.balanceMap x = (fun q => (([s] : List Q).count q : ℤ)) := by
  constructor
  · intro h
    funext q
    rw [G.balanceMap_apply]
    have hq := h q
    omega
  · intro h q
    have hq := congrFun h q
    rw [G.balanceMap_apply] at hq
    change (∑ p : P, x p * G.parentWeight q p) =
      ([s] : List Q).count q + ∑ p : P, x p * (G.rhs p).count q
    omega

theorem balanced_histograms_semilinear [Fintype P] [DecidableEq Q] (s : Q) :
    Arithmetic.IsSemilinear {x : P → ℕ | G.HistogramBalanced s x} := by
  have he : {x : P → ℕ | G.HistogramBalanced s x} =
      {x : P → ℕ | G.balanceMap x = (fun q => (([s] : List Q).count q : ℤ))} := by
    ext x
    exact G.histogramBalanced_iff_fibre s x
  rw [he]
  exact Arithmetic.diophantine_fibre_semilinear _ _

/-- Accessibility is constant on each fixed support. -/
theorem histogramAccessible_iff_support [Fintype P] [DecidableEq P]
    (s : Q) (x : P → ℕ) (S : Finset P)
    (hx : ∀ p, 0 < x p ↔ p ∈ S) :
    G.HistogramAccessible s x ↔ G.Accessible s S.toList := by
  unfold HistogramAccessible
  apply G.accessible_congr
  intro p
  rw [mem_activeProductions, Finset.mem_toList]
  exact hx p

#print axioms balanceMap_apply
#print axioms histogramBalanced_iff_fibre
#print axioms balanced_histograms_semilinear
#print axioms histogramAccessible_iff_support

/-- The indicator of a fixed support. -/
def supportBase [DecidableEq P] (S : Finset P) : P → ℕ :=
  fun p => if p ∈ S then 1 else 0

/-- The coordinates outside a support, viewed in the integers. -/
def outsideMap [DecidableEq P] (S : Finset P) : (P → ℕ) →+ (P → ℤ) where
  toFun x p := if p ∈ S then 0 else (x p : ℤ)
  map_zero' := by
    funext p
    by_cases hp : p ∈ S <;> simp [hp]
  map_add' x y := by
    funext p
    change (if p ∈ S then 0 else ((x p + y p : ℕ) : ℤ)) =
      (if p ∈ S then 0 else (x p : ℤ)) + (if p ∈ S then 0 else (y p : ℤ))
    by_cases hp : p ∈ S <;> simp [hp]

theorem fixed_support_semilinear [Fintype P] [DecidableEq P] (S : Finset P) :
    Arithmetic.IsSemilinear {x : P → ℕ | ∀ p, 0 < x p ↔ p ∈ S} := by
  have hs := Arithmetic.semilinear_translate (supportBase S)
    (Arithmetic.diophantine_fibre_semilinear (outsideMap S) 0)
  have he : (fun x => supportBase S + x) '' {x | outsideMap S x = 0} =
      {x : P → ℕ | ∀ p, 0 < x p ↔ p ∈ S} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change outsideMap S y = 0 at hy
      intro p
      have hp0 := congrFun hy p
      change (if p ∈ S then 0 else (y p : ℤ)) = 0 at hp0
      change 0 < supportBase S p + y p ↔ p ∈ S
      by_cases hp : p ∈ S
      · simp [supportBase, hp]
      · simp [hp] at hp0
        simp [supportBase, hp, hp0]
    · intro hx
      change ∀ p, 0 < x p ↔ p ∈ S at hx
      refine ⟨fun p => x p - supportBase S p, ?_, ?_⟩
      · change outsideMap S (fun p => x p - supportBase S p) = 0
        funext p
        change (if p ∈ S then 0 else ((x p - supportBase S p : ℕ) : ℤ)) = 0
        by_cases hp : p ∈ S
        · simp [hp]
        · have hz : x p = 0 := by
            have hn : ¬ 0 < x p := fun h => hp ((hx p).mp h)
            omega
          simp [hp, hz, supportBase]
      · funext p
        change supportBase S p + (x p - supportBase S p) = x p
        by_cases hp : p ∈ S
        · have hpos := (hx p).mpr hp
          simp only [supportBase, if_pos hp]
          omega
        · simp [supportBase, hp]
  rw [← he]
  exact hs

theorem balanced_fixed_support_semilinear [Fintype P] [DecidableEq P]
    [DecidableEq Q] (s : Q) (S : Finset P) :
    Arithmetic.IsSemilinear {x : P → ℕ | G.HistogramBalanced s x ∧
      ∀ p, 0 < x p ↔ p ∈ S} := by
  have hs := Arithmetic.semilinear_inter_fibre (fixed_support_semilinear S)
    G.balanceMap (fun q => (([s] : List Q).count q : ℤ))
  have he : {x : P → ℕ | G.HistogramBalanced s x ∧ ∀ p, 0 < x p ↔ p ∈ S} =
      {x : P → ℕ | ∀ p, 0 < x p ↔ p ∈ S} ∩
        {x | G.balanceMap x = (fun q => (([s] : List Q).count q : ℤ))} := by
    ext x
    change (G.HistogramBalanced s x ∧ ∀ p, 0 < x p ↔ p ∈ S) ↔
      ( (∀ p, 0 < x p ↔ p ∈ S) ∧
        G.balanceMap x = (fun q => (([s] : List Q).count q : ℤ)))
    rw [G.histogramBalanced_iff_fibre, and_comm]
  rw [he]
  exact hs

#print axioms fixed_support_semilinear
#print axioms balanced_fixed_support_semilinear

/-- Finite unions of semilinear sets, indexed by a list. -/
theorem semilinear_list_union {B I : Type*} (bs : List B)
    (F : B → Set (I → ℕ)) (h : ∀ b ∈ bs, Arithmetic.IsSemilinear (F b)) :
    Arithmetic.IsSemilinear {x | ∃ b ∈ bs, x ∈ F b} := by
  induction bs with
  | nil =>
    have he : {x | ∃ b ∈ ([] : List B), x ∈ F b} = ∅ := by
      ext x
      simp
    rw [he]
    exact Arithmetic.semilinear_empty
  | cons b bs ih =>
    have he : {x | ∃ c ∈ b :: bs, x ∈ F c} =
        F b ∪ {x | ∃ c ∈ bs, x ∈ F c} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_union, List.mem_cons]
      constructor
      · rintro ⟨c, hc | hc, hx⟩
        · subst c
          exact Or.inl hx
        · exact Or.inr ⟨c, hc, hx⟩
      · rintro (hx | ⟨c, hc, hx⟩)
        · exact ⟨b, Or.inl rfl, hx⟩
        · exact ⟨c, Or.inr hc, hx⟩
    rw [he]
    exact Arithmetic.semilinear_union (h b (List.mem_cons_self _ _))
      (ih (fun c hc => h c (List.mem_cons_of_mem _ hc)))

theorem production_histograms_semilinear [Fintype Q] [Fintype P]
    [DecidableEq Q] [DecidableEq P] (s : Q) :
    Arithmetic.IsSemilinear {x : P → ℕ | ∃ d : G.Tree s,
      G.productionHistogram d = x} := by
  classical
  let bs : List (Finset P) := (Finset.univ.filter
    (fun S : Finset P => G.Accessible s S.toList)).toList
  let F : Finset P → Set (P → ℕ) := fun S =>
    {x | G.HistogramBalanced s x ∧ ∀ p, 0 < x p ↔ p ∈ S}
  have hs := semilinear_list_union bs F
    (fun S _ => G.balanced_fixed_support_semilinear s S)
  have he : {x : P → ℕ | ∃ d : G.Tree s, G.productionHistogram d = x} =
      {x | ∃ S ∈ bs, x ∈ F S} := by
    ext x
    change (∃ d : G.Tree s, G.productionHistogram d = x) ↔ _
    rw [G.productionHistogram_iff]
    constructor
    · rintro ⟨hb, ha⟩
      let S : Finset P := Finset.univ.filter (fun p => 0 < x p)
      have hx : ∀ p, 0 < x p ↔ p ∈ S := by
        intro p
        simp [S]
      have hac := (G.histogramAccessible_iff_support s x S hx).mp ha
      exact ⟨S, by simp [bs, hac], hb, hx⟩
    · rintro ⟨S, hm, hb, hx⟩
      have hac : G.Accessible s S.toList := by
        simpa [bs] using hm
      exact ⟨hb, (G.histogramAccessible_iff_support s x S hx).mpr hac⟩
  rw [he]
  exact hs

/-- Additive projection from production counts to emitted label counts. -/
noncomputable def labelMap [Fintype P] [DecidableEq A] :
    (P → ℕ) →+ (A → ℕ) where
  toFun x a := ∑ p : P, x p * (if G.label p = a then 1 else 0)
  map_zero' := by
    funext a
    simp
  map_add' x y := by
    funext a
    change (∑ p : P, (x p + y p) * (if G.label p = a then 1 else 0)) = _
    change _ = (∑ p : P, x p * (if G.label p = a then 1 else 0)) +
      (∑ p : P, y p * (if G.label p = a then 1 else 0))
    simp only [Nat.add_mul, Finset.sum_add_distrib]

theorem labelCount_weight [DecidableEq A] (ps : List P) (a : A) :
    (ps.map G.label).count a =
      (ps.map (fun p => if G.label p = a then 1 else 0)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change ((G.label p :: ps.map G.label).count a) =
      (if G.label p = a then 1 else 0) +
        (ps.map (fun p => if G.label p = a then 1 else 0)).sum
    rw [List.count_cons, ← ih]
    by_cases hp : G.label p = a
    · have hb : (G.label p == a) = true := by rw [hp]; exact beq_self_eq_true a
      rw [if_pos hp, if_pos hb]
      omega
    · have hb : ¬ (G.label p == a) = true := fun he => hp (eq_of_beq he)
      rw [if_neg hp, if_neg hb]
      omega

theorem labelMap_histogram [Fintype P] [DecidableEq P] [DecidableEq A]
    {qs : List Q} (d : G.Derivation qs) :
    G.labelMap (G.productionHistogram d) = G.labelHistogram d := by
  funext a
  change (∑ p : P, (G.productions d).count p *
    (if G.label p = a then 1 else 0)) = ((G.productions d).map G.label).count a
  rw [G.labelCount_weight, weighted_count]

theorem label_histograms_semilinear [Fintype Q] [Fintype P]
    [DecidableEq Q] [DecidableEq P] [DecidableEq A] (s : Q) :
    Arithmetic.IsSemilinear {y : A → ℕ | ∃ d : G.Tree s,
      G.labelHistogram d = y} := by
  have hs := Arithmetic.semilinear_image G.labelMap (G.production_histograms_semilinear s)
  have he : G.labelMap '' {x : P → ℕ | ∃ d : G.Tree s, G.productionHistogram d = x} =
      {y : A → ℕ | ∃ d : G.Tree s, G.labelHistogram d = y} := by
    ext y
    constructor
    · rintro ⟨x, ⟨d, rfl⟩, rfl⟩
      exact ⟨d, (G.labelMap_histogram d).symm⟩
    · rintro ⟨d, rfl⟩
      exact ⟨G.productionHistogram d, ⟨d, rfl⟩, G.labelMap_histogram d⟩
  rw [← he]
  exact hs

#print axioms semilinear_list_union
#print axioms production_histograms_semilinear
#print axioms labelCount_weight
#print axioms labelMap_histogram
#print axioms label_histograms_semilinear

end Grammar
end Trees
end ConnectedSpectra
