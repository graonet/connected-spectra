
import ConnectedSpectra.Basic

namespace ConnectedSpectra

open scoped BigOperators

variable {L : LCS} {V : Type*}
  [DecidableEq V] [Fintype V]

namespace TGraph

/-! ### Unordered endpoint pairs -/

def pairs (G : TGraph L V) : Multiset (Sym2 V) :=
  G.edges.map Prod.snd

lemma mem_pairs_iff
    (G : TGraph L V) (s : Sym2 V) :
    s ∈ G.pairs ↔ ∃ p ∈ G.edges, p.2 = s := by
  unfold pairs
  exact Multiset.mem_map

lemma pair_mem_of_edge_mem
    (G : TGraph L V) (p : L.E × Sym2 V)
    (hp : p ∈ G.edges) :
    p.2 ∈ G.pairs :=
  (G.mem_pairs_iff p.2).2 ⟨p, hp, rfl⟩

/-! ### Defect potentials -/

/-- Original defect potential:
loops plus excess multiplicities of non-diagonal pairs. -/
noncomputable def Phi (G : TGraph L V) : ℕ :=
  (G.pairs.filter Sym2.IsDiag).card +
    ∑ s ∈
      (G.pairs.filter fun s => ¬ s.IsDiag).toFinset,
      (G.pairs.count s - 1)

/-- The set of distinct non-diagonal endpoint pairs. -/
noncomputable def pairSupport
    (G : TGraph L V) : Finset (Sym2 V) :=
  (G.pairs.filter fun s => ¬ s.IsDiag).toFinset

/-- Simplified defect potential.

Its equivalence with Phi will be established
before replacing the original potential. -/
noncomputable def defect (G : TGraph L V) : ℕ :=
  G.edges.card - G.pairSupport.card

lemma mem_pairSupport_iff
    (G : TGraph L V) (s : Sym2 V) :
    s ∈ G.pairSupport ↔
      s ∈ G.pairs ∧ ¬ s.IsDiag := by
  classical
  simp [pairSupport]

lemma card_pairs (G : TGraph L V) :
    G.pairs.card = G.edges.card := by
  simp [pairs]

lemma no_diag_of_loop_count_zero
    (G : TGraph L V)
    (h : (G.pairs.filter Sym2.IsDiag).card = 0)
    (s : Sym2 V)
    (hs : s ∈ G.pairs) :
    ¬ s.IsDiag := by
  intro hd
  have hm : s ∈ G.pairs.filter Sym2.IsDiag :=
    Multiset.mem_filter.mpr ⟨hs, hd⟩
  have hz : G.pairs.filter Sym2.IsDiag = 0 :=
    Multiset.card_eq_zero.mp h
  rw [hz] at hm
  simpa using hm

lemma phi_eq_zero_iff
    (G : TGraph L V) :
    G.Phi = 0 ↔ G.IsSimple := by
  classical
  constructor
  · intro h
    unfold Phi at h
    have hloop :
        (G.pairs.filter Sym2.IsDiag).card = 0 := by
      omega
    have hmult :
        (∑ s ∈
          (G.pairs.filter fun s => ¬ s.IsDiag).toFinset,
          (G.pairs.count s - 1)) = 0 := by
      omega
    unfold IsSimple
    constructor
    · change G.pairs.Nodup
      rw [Multiset.nodup_iff_count_le_one]
      intro s
      by_cases hs : s ∈ G.pairs
      · have hd : ¬ s.IsDiag :=
          G.no_diag_of_loop_count_zero hloop s hs
        have hmem :
            s ∈
              (G.pairs.filter fun s =>
                ¬ s.IsDiag).toFinset := by
          simp [hs, hd]
        have hz : G.pairs.count s - 1 = 0 := by
          rw [Finset.sum_eq_zero_iff] at hmult
          exact hmult s hmem
        omega
      · rw [Multiset.count_eq_zero_of_not_mem hs]
        omega
    · intro p hp
      exact G.no_diag_of_loop_count_zero
        hloop p.2 (G.pair_mem_of_edge_mem p hp)
  · intro hsimple
    unfold IsSimple at hsimple
    obtain ⟨hnodup, hnoloop⟩ := hsimple
    have hnodupPairs : G.pairs.Nodup := hnodup
    have h1 :
        (G.pairs.filter Sym2.IsDiag).card = 0 := by
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro s hs
      obtain ⟨p, hp, hps⟩ :=
        (G.mem_pairs_iff s).mp hs
      rw [← hps]
      exact hnoloop p hp
    have h2 :
        ∀ s ∈
          (G.pairs.filter fun s => ¬ s.IsDiag).toFinset,
          G.pairs.count s - 1 = 0 := by
      intro s _
      have hc : G.pairs.count s ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp
          hnodupPairs s
      omega
    unfold Phi
    rw [h1, Finset.sum_eq_zero h2]
    simp

/-! ### Protected edges and abundance -/

noncomputable def unprot
    (G H : TGraph L V) (e : L.E) :
    Multiset (L.E × Sym2 V) :=
  (G.edges - H.edges).filter fun p => p.1 = e

def switchThreshold (Δ : ℕ) : ℕ :=
  if Δ ≤ 1 then 1 else 2 * Δ * (Δ - 1) + 1

lemma switchThreshold_eq
    (Δ : ℕ) (h : 2 ≤ Δ) :
    switchThreshold Δ = 2 * Δ * (Δ - 1) + 1 := by
  unfold switchThreshold
  rw [if_neg (by omega)]

example : switchThreshold 0 = 1 := by decide
example : switchThreshold 1 = 1 := by decide
example : switchThreshold 2 = 5 := by decide
example : switchThreshold 3 = 13 := by decide
example : switchThreshold 4 = 25 := by decide

/-! ### Closed neighbourhoods -/

noncomputable def closedNbr
    (G : TGraph L V) (v : V) : Finset V :=
  insert v (Finset.univ.filter fun u => G.Adj v u)

lemma mem_closedNbr_self
    (G : TGraph L V) (v : V) :
    v ∈ G.closedNbr v := by
  simp [closedNbr]

lemma mem_closedNbr_of_adj
    (G : TGraph L V) (u v : V)
    (h : G.Adj u v) :
    v ∈ G.closedNbr u := by
  simp [closedNbr, h]

/-! ### Elementary switching operation -/

/-- Replace uv and xy, both of colour e,
with uy and xv. -/
noncomputable def switch
    (G : TGraph L V) (e : L.E)
    (u v x y : V) : TGraph L V :=
  { typing := G.typing
    edges :=
      (e, s(u, y)) ::ₘ
      (e, s(x, v)) ::ₘ
      ((G.edges.erase (e, s(u, v))).erase
        (e, s(x, y))) }

lemma switch_typing
    (G : TGraph L V) (e : L.E)
    (u v x y : V) :
    (G.switch e u v x y).typing = G.typing := rfl

/-- Endpoint multiplicities are conserved
by an elementary switch. -/
lemma smult_switch_identity
    (z u v x y : V) :
    smult z s(u, v) + smult z s(x, y) =
      smult z s(u, y) + smult z s(x, v) := by
  simp only [smult_mk]
  ac_rfl

/-! ### Multiset incidence identities -/

/-- The incidence contribution of one coloured edge. -/
def edgeContribution
    (w : L.E) (z : V)
    (p : L.E × Sym2 V) : ℕ :=
  if p.1 = w then smult z p.2 else 0

/-- Filtering by colour before summation is equivalent
to summing the individual coloured contributions. -/
lemma incidence_as_sum
    (M : Multiset (L.E × Sym2 V))
    (w : L.E) (z : V) :
    ((M.filter fun p => p.1 = w).map
      fun p => smult z p.2).sum =
        (M.map (edgeContribution w z)).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    simp
  | cons p M ih =>
    by_cases hp : p.1 = w
    · simp [Multiset.filter_cons,
        edgeContribution, hp, ih]
    · simp [Multiset.filter_cons,
        edgeContribution, hp, ih]

lemma inc_as_sum
    (G : TGraph L V)
    (w : L.E) (z : V) :
    G.inc w z =
      (G.edges.map (edgeContribution w z)).sum := by
  unfold inc
  exact incidence_as_sum G.edges w z

/-! ### Incidence counting bounds -/

lemma sum_color_contributions
    (M : Multiset (L.E × Sym2 V)) (z : V) :
    (∑ e : L.E, (M.map (edgeContribution e z)).sum) =
      (M.map fun p => smult z p.2).sum := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons,
      Finset.sum_add_distrib]
    rw [ih]
    have hp : (∑ e : L.E, edgeContribution e z p) =
        smult z p.2 := by
      simp [edgeContribution, eq_comm]
    rw [hp]

lemma deg_as_endpoint_sum (G : TGraph L V) (z : V) :
    G.deg z = (G.edges.map fun p => smult z p.2).sum := by
  unfold deg
  simp only [inc_as_sum]
  exact sum_color_contributions G.edges z

lemma card_meeting_le_incidence_sum
    (M : Multiset (L.E × Sym2 V)) (W : Finset V) :
    (M.filter fun p => ∃ w ∈ W, w ∈ p.2).card ≤
      ∑ w ∈ W, (M.map fun p => smult w p.2).sum := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons,
      Finset.sum_add_distrib]
    by_cases hp : ∃ w ∈ W, w ∈ p.2
    · obtain ⟨w, hw, hmem⟩ := hp
      have hp' : ∃ z ∈ W, z ∈ p.2 := ⟨w, hw, hmem⟩
      have hn : smult w p.2 ≠ 0 := by
        intro hz
        exact (smult_eq_zero_iff w p.2).mp hz hmem
      have hb : smult w p.2 ≤ ∑ z ∈ W, smult z p.2 := by
        exact Finset.single_le_sum
          (f := fun z : V => smult z p.2)
          (fun z _ => Nat.zero_le (smult z p.2)) hw
      simp [Multiset.filter_cons, hp']
      omega
    · simp [Multiset.filter_cons, hp]
      omega

lemma card_edges_meeting_le
    (G : TGraph L V) (Δ : ℕ)
    (hdeg : ∀ w, G.deg w ≤ Δ)
    (W : Finset V) :
    (G.edges.filter fun p => ∃ w ∈ W, w ∈ p.2).card ≤
      Δ * W.card := by
  calc
    _ ≤ ∑ w ∈ W, (G.edges.map fun p => smult w p.2).sum :=
      card_meeting_le_incidence_sum G.edges W
    _ = ∑ w ∈ W, G.deg w := by
      apply Finset.sum_congr rfl
      intro w _
      exact (G.deg_as_endpoint_sum w).symm
    _ ≤ ∑ _w ∈ W, Δ := by
      exact Finset.sum_le_sum (fun w _ => hdeg w)
    _ = Δ * W.card := by
      simp [Nat.mul_comm]

/-! ### Closed neighbourhood counting -/

lemma weighted_count_sum {A : Type*} [DecidableEq A] [Fintype A]
    (M : Multiset A) (f : A → ℕ) :
    (∑ a : A, M.count a * f a) = (M.map f).sum := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have hc (b : A) : (a ::ₘ M).count b =
        M.count b + (if b = a then 1 else 0) := by
      by_cases h : b = a
      · subst b
        simp [Multiset.count_cons, Nat.add_comm]
      · simp [Multiset.count_cons, h, Ne.symm h]
    simp only [hc, Nat.add_mul, Finset.sum_add_distrib,
      Multiset.map_cons, Multiset.sum_cons, ih]
    simp [ite_mul, Nat.add_comm]

lemma deg_as_pair_counts (G : TGraph L V) (u : V) :
    G.deg u = ∑ s : Sym2 V, G.pairs.count s * smult u s := by
  rw [weighted_count_sum, G.deg_as_endpoint_sum]
  simp [pairs, Multiset.map_map, Function.comp_def]

lemma closedNbr_count_bound (G : TGraph L V) (u : V)
    (t : Sym2 V) (k : ℕ)
    (ht : (if t ∈ G.pairs ∧ u ∈ t ∧ ¬ t.IsDiag then 1 else 0) + k
      ≤ G.pairs.count t * smult u t) :
    (G.closedNbr u).card + k ≤ G.deg u + 1 := by
  classical
  let N := Finset.univ.filter fun v => G.Adj u v
  let P := Finset.univ.filter fun s : Sym2 V =>
    s ∈ G.pairs ∧ u ∈ s ∧ ¬ s.IsDiag
  have hP : N.image (fun v => s(u, v)) = P := by
    ext q
    simp only [N, P, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(G.mem_pairs_iff _).2 hv.2, by simp [Sym2.mem_iff],
        by simpa using hv.1⟩
    · rintro ⟨hq, hu, hd⟩
      revert hq hu hd
      refine Sym2.inductionOn q ?_
      intro a b hq hu hd
      rw [Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact ⟨b, ⟨by simpa using hd, (G.mem_pairs_iff _).1 hq⟩, rfl⟩
      · refine ⟨a, ⟨?_, ?_⟩, Sym2.eq_swap⟩
        · simpa [eq_comm] using hd
        · apply (G.mem_pairs_iff _).1
          rwa [Sym2.eq_swap]
  have hinj : Set.InjOn (fun v : V => s(u, v)) ↑N := by
    intro a ha b hb hab
    have hna : G.Adj u a := (Finset.mem_filter.mp ha).2
    change s(u, a) = s(u, b) at hab
    have hm : a ∈ s(u, b) := by
      rw [← hab]
      simp [Sym2.mem_iff]
    exact (Sym2.mem_iff.mp hm).resolve_left hna.1.symm
  have hcard : P.card = N.card := by
    rw [← hP, Finset.card_image_of_injOn hinj]
  have hnot : u ∉ N := by
    simp [N, Adj]
  have hclosed : (G.closedNbr u).card = N.card + 1 := by
    exact Finset.card_insert_of_not_mem hnot
  have hsum : (∑ s : Sym2 V, ((if s ∈ P then 1 else 0) +
      (if s = t then k else 0))) ≤
      ∑ s : Sym2 V, G.pairs.count s * smult u s := by
    apply Finset.sum_le_sum
    intro s _
    by_cases hs : s = t
    · subst s
      simpa [P] using ht
    · simp only [hs, if_false, Nat.add_zero]
      by_cases hp : s ∈ P
      · rw [if_pos hp]
        have hm := (Finset.mem_filter.mp hp).2
        have hc := Multiset.count_pos.mpr hm.1
        have hn : smult u s ≠ 0 := fun hz =>
          (smult_eq_zero_iff u s).mp hz hm.2.1
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hn)
      · simp [hp]
  have hsum' : P.card + k ≤ G.deg u := by
    rw [← G.deg_as_pair_counts] at hsum
    simpa [Finset.sum_add_distrib] using hsum
  omega

lemma card_closedNbr_le_of_double
    (G : TGraph L V) (Δ : ℕ)
    (hdeg : ∀ w, G.deg w ≤ Δ)
    (u v : V) (huv : u ≠ v)
    (hmult : 2 ≤ G.pairs.count s(u, v)) :
    (G.closedNbr u).card ≤ Δ := by
  have ht : (if s(u, v) ∈ G.pairs ∧ u ∈ s(u, v) ∧
      ¬ s(u, v).IsDiag then 1 else 0) + 1 ≤
      G.pairs.count s(u, v) * smult u s(u, v) := by
    have hm := Multiset.count_pos.mp (show 0 < G.pairs.count s(u, v) by omega)
    simp [hm, Sym2.mem_iff, huv, smult_mk, Ne.symm huv] <;> omega
  have h := G.closedNbr_count_bound u s(u, v) 1 ht
  have hd := hdeg u
  omega

lemma card_closedNbr_le_of_loop
    (G : TGraph L V) (Δ : ℕ)
    (hdeg : ∀ w, G.deg w ≤ Δ)
    (u : V)
    (hloop : s(u, u) ∈ G.pairs) :
    (G.closedNbr u).card ≤ Δ - 1 := by
  have ht : (if s(u, u) ∈ G.pairs ∧ u ∈ s(u, u) ∧
      ¬ s(u, u).IsDiag then 1 else 0) + 2 ≤
      G.pairs.count s(u, u) * smult u s(u, u) := by
    have hc := Multiset.count_pos.mpr hloop
    simp [smult_mk] <;> omega
  have h := G.closedNbr_count_bound u s(u, u) 2 ht
  have hd := hdeg u
  omega

/-- Removing one occurrence from a multiset
subtracts exactly its contribution.

The additive formulation avoids truncated
subtraction in the natural numbers. -/
lemma sum_map_erase_add
    {A : Type*} [DecidableEq A]
    (M : Multiset A)
    (f : A → ℕ)
    (a : A)
    (ha : a ∈ M) :
    f a + ((M.erase a).map f).sum =
      (M.map f).sum := by
  have h := congrArg
    (fun N : Multiset A => (N.map f).sum)
    (Multiset.cons_erase ha)
  simpa only [Multiset.map_cons,
    Multiset.sum_cons] using h

/-- A valid switch preserves every incidence count,
including incidences at loops and parallel edges. -/
lemma inc_switch
    (G : TGraph L V) (e : L.E)
    (u v x y : V)
    (h1 : (e, s(u, v)) ∈ G.edges)
    (h2 : (e, s(x, y)) ∈
      G.edges.erase (e, s(u, v)))
    (w : L.E) (z : V) :
    (G.switch e u v x y).inc w z =
      G.inc w z := by
  classical

  let f : L.E × Sym2 V → ℕ :=
    edgeContribution w z

  have ha := sum_map_erase_add
    G.edges f (e, s(u, v)) h1

  have hb := sum_map_erase_add
    (G.edges.erase (e, s(u, v)))
    f (e, s(x, y)) h2

  have hc :
      f (e, s(u, v)) + f (e, s(x, y)) =
        f (e, s(u, y)) + f (e, s(x, v)) := by
    by_cases he : e = w
    · simpa [f, edgeContribution, he] using
        (smult_switch_identity z u v x y)
    · simp [f, edgeContribution, he]

  rw [inc_as_sum, inc_as_sum]

  change
    (((e, s(u, y)) ::ₘ
      (e, s(x, v)) ::ₘ
      ((G.edges.erase (e, s(u, v))).erase
        (e, s(x, y)))).map f).sum =
      (G.edges.map f).sum

  simp only [Multiset.map_cons, Multiset.sum_cons]

  omega

/-- Consequently, switching preserves local profiles. -/
lemma profile_switch
    (G : TGraph L V) (e : L.E)
    (u v x y : V)
    (h1 : (e, s(u, v)) ∈ G.edges)
    (h2 : (e, s(x, y)) ∈
      G.edges.erase (e, s(u, v)))
    (z : V) :
    (G.switch e u v x y).profile z =
      G.profile z := by
  funext w
  exact G.inc_switch e u v x y h1 h2 w z

/-- Consequently, switching preserves total degrees. -/
lemma deg_switch
    (G : TGraph L V) (e : L.E)
    (u v x y : V)
    (h1 : (e, s(u, v)) ∈ G.edges)
    (h2 : (e, s(x, y)) ∈
      G.edges.erase (e, s(u, v)))
    (z : V) :
    (G.switch e u v x y).deg z =
      G.deg z := by
  unfold deg
  apply Finset.sum_congr rfl
  intro w _
  exact G.inc_switch e u v x y h1 h2 w z

/-! ### Geometry of the new endpoint pairs -/

/-- Disjoint endpoint sets imply that their
cross-pairs coincide only in the two-loop case. -/
lemma switch_pairs_distinct
    (u v x y : V)
    (hdisj :
      ({u, v} : Finset V) ∩ {x, y} = ∅) :
    s(u, y) = s(x, v) →
      u = v ∧ x = y := by
  intro h

  have hux : u ≠ x := by
    intro he
    have hm :
        u ∈ ({u, v} : Finset V) ∩ {x, y} := by
      simp [he]
    rw [hdisj] at hm
    simpa using hm

  have hu : u ∈ s(x, v) := by
    rw [← h]
    simp [Sym2.mem_iff]

  have huv : u = v := by
    rw [Sym2.mem_iff] at hu
    exact hu.resolve_left hux

  have hx : x ∈ s(u, y) := by
    rw [h]
    simp [Sym2.mem_iff]

  have hxy : x = y := by
    rw [Sym2.mem_iff] at hx
    exact hx.resolve_left (Ne.symm hux)

  exact ⟨huv, hxy⟩

/-! ### Switching invariants -/

/-- With compatible orientations, the two new edges are legal. -/
lemma legal_switch
    (G : TGraph L V) (e : L.E) (u v x y : V)
    (hlegal : ∀ p ∈ G.edges, G.LegalEdge p)
    (h1 : (e, s(u, v)) ∈ G.edges)
    (hu : G.typing u = G.typing x)
    (hv : G.typing v = G.typing y) :
    ∀ p ∈ (G.switch e u v x y).edges,
      (G.switch e u v x y).LegalEdge p := by
  classical
  intro p hp
  change p ∈ (e, s(u, y)) ::ₘ (e, s(x, v)) ::ₘ
    ((G.edges.erase (e, s(u, v))).erase (e, s(x, y))) at hp
  simp only [Multiset.mem_cons] at hp
  have h := hlegal (e, s(u, v)) h1
  rcases hp with hp | hp | hp
  · subst p
    change Sym2.map G.typing s(u, y) = L.ends e
    change s(G.typing u, G.typing y) = L.ends e
    change s(G.typing u, G.typing v) = L.ends e at h
    rw [← hv]
    exact h
  · subst p
    change Sym2.map G.typing s(x, v) = L.ends e
    change s(G.typing u, G.typing v) = L.ends e at h
    change s(G.typing x, G.typing v) = L.ends e
    rw [← hu]
    exact h
  · change G.LegalEdge p
    exact hlegal p (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hp))

/-- A decomposition explicitly identifies two unprotected occurrences. -/
lemma switch_edges_of_decomposition
    (G H : TGraph L V) (e : L.E) (u v x y : V)
    (R : Multiset (L.E × Sym2 V))
    (h : G.edges = (e, s(u, v)) ::ₘ (e, s(x, y)) ::ₘ
      (H.edges + R)) :
    (G.switch e u v x y).edges =
      (e, s(u, y)) ::ₘ (e, s(x, v)) ::ₘ (H.edges + R) := by
  classical
  unfold switch
  simp [h]

lemma protected_switch_of_decomposition
    (G H : TGraph L V) (e : L.E) (u v x y : V)
    (R : Multiset (L.E × Sym2 V))
    (h : G.edges = (e, s(u, v)) ::ₘ (e, s(x, y)) ::ₘ
      (H.edges + R)) :
    H.edges ≤ (G.switch e u v x y).edges := by
  rw [G.switch_edges_of_decomposition H e u v x y R h]
  calc
    H.edges ≤ H.edges + R := by simp
    _ ≤ (e, s(u, y)) ::ₘ (e, s(x, v)) ::ₘ (H.edges + R) := by
      exact le_trans (Multiset.le_cons_self _ _) (Multiset.le_cons_self _ _)

lemma unprot_card_switch_of_decomposition
    (G H : TGraph L V) (e : L.E) (u v x y : V)
    (R : Multiset (L.E × Sym2 V))
    (h : G.edges = (e, s(u, v)) ::ₘ (e, s(x, y)) ::ₘ
      (H.edges + R)) (w : L.E) :
    ((G.switch e u v x y).unprot H w).card =
      (G.unprot H w).card := by
  classical
  unfold unprot
  rw [G.switch_edges_of_decomposition H e u v x y R h, h]
  have cancel (a b : L.E × Sym2 V) :
      (a ::ₘ b ::ₘ (H.edges + R)) - H.edges = a ::ₘ b ::ₘ R := by
    have he : a ::ₘ b ::ₘ (H.edges + R) =
        (a ::ₘ b ::ₘ R) + H.edges := by
      rw [add_comm H.edges R]
      simp only [Multiset.cons_add]
    calc
      _ = ((a ::ₘ b ::ₘ R) + H.edges) - H.edges :=
        congrArg (fun M => M - H.edges) he
      _ = a ::ₘ b ::ₘ R := add_tsub_cancel_right _ _
  rw [cancel, cancel]
  by_cases he : e = w <;> simp [Multiset.filter_cons, he]

/-! ### Strict decrease of the defect potential -/

/-! ### Equivalence of the defect potentials -/

/-- The cardinalities of complementary multiset
filters add up to the original cardinality. -/
lemma card_filter_partition
    {A : Type*}
    (M : Multiset A)
    (p : A → Prop)
    [DecidablePred p] :
    (M.filter p).card +
      (M.filter fun a => ¬ p a).card =
        M.card := by
  induction M using Multiset.induction_on with
  | empty =>
    simp
  | cons a M ih =>
    by_cases ha : p a
    · simp [Multiset.filter_cons, ha] at *
      omega
    · simp [Multiset.filter_cons, ha] at *
      omega

/-- Counting occurrences agrees with filtering by equality. -/
lemma count_eq_filter_card_local
    {A : Type*} [DecidableEq A]
    (M : Multiset A) (a : A) :
    M.count a = (M.filter fun x => x = a).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    by_cases hx : x = a
    · subst x
      simp [Multiset.count_cons, Multiset.filter_cons, ih]
    · simp [Multiset.count_cons, Multiset.filter_cons, hx,
        Ne.symm hx, ih]

/-- Summing multiplicities over the support
of a finite multiset recovers its cardinality. -/
lemma sum_count_support
    {A : Type*}
    [DecidableEq A]
    [Fintype A]
    (M : Multiset A) :
    (∑ a ∈ M.toFinset, M.count a) =
      M.card := by
  classical
  calc
    (∑ a ∈ M.toFinset, M.count a) =
        ∑ a : A, M.count a := by
      apply Finset.sum_subset
      · intro a _
        exact Finset.mem_univ a
      · intro a _ ha
        apply Multiset.count_eq_zero_of_not_mem
        simpa using ha
    _ = M.card := by
      have h := sum_color_card (fun a : A => a) M
      calc
        (∑ a : A, M.count a) =
            ∑ a : A, (M.filter fun x => x = a).card := by
          apply Finset.sum_congr rfl
          intro a _
          exact count_eq_filter_card_local M a
        _ = M.card := h

/-- Removing diagonal pairs does not change
the multiplicity of a non-diagonal pair. -/
lemma count_nondiag_filter
    (G : TGraph L V)
    (s : Sym2 V)
    (hs : ¬ s.IsDiag) :
    (G.pairs.filter fun t => ¬ t.IsDiag).count s =
      G.pairs.count s := by
  classical
  simp [Multiset.count_filter, hs]

/-- Every pair in the non-diagonal support
has positive multiplicity. -/
lemma count_pos_of_mem_pairSupport
    (G : TGraph L V)
    (s : Sym2 V)
    (hs : s ∈ G.pairSupport) :
    0 < G.pairs.count s := by
  exact Multiset.count_pos.mpr
    ((G.mem_pairSupport_iff s).mp hs).1

/-- The non-diagonal multiplicities sum to the
number of non-diagonal edges. -/
lemma sum_nondiag_count
    (G : TGraph L V) :
    (∑ s ∈ G.pairSupport, G.pairs.count s) =
      (G.pairs.filter fun s => ¬ s.IsDiag).card := by
  classical
  let M := G.pairs.filter fun s => ¬ s.IsDiag
  calc
    (∑ s ∈ G.pairSupport, G.pairs.count s) =
        ∑ s ∈ G.pairSupport, M.count s := by
      apply Finset.sum_congr rfl
      intro s hs
      have hd :=
        ((G.mem_pairSupport_iff s).mp hs).2
      exact (G.count_nondiag_filter s hd).symm
    _ = M.card := by
      change (∑ s ∈ M.toFinset, M.count s) =
        M.card
      exact sum_count_support M

/-- The additive form of the defect identity.

This formulation avoids truncated subtraction. -/
lemma phi_add_support_card
    (G : TGraph L V) :
    G.Phi + G.pairSupport.card =
      G.edges.card := by
  classical

  have hsum :
      (∑ s ∈ G.pairSupport,
        (G.pairs.count s - 1)) +
          G.pairSupport.card =
        ∑ s ∈ G.pairSupport,
          G.pairs.count s := by
    calc
      (∑ s ∈ G.pairSupport,
        (G.pairs.count s - 1)) +
          G.pairSupport.card =
        (∑ s ∈ G.pairSupport,
          (G.pairs.count s - 1)) +
            ∑ _s ∈ G.pairSupport, (1 : ℕ) := by
        simp
      _ = ∑ s ∈ G.pairSupport,
          (G.pairs.count s - 1 + 1) := by
        rw [Finset.sum_add_distrib]
      _ = ∑ s ∈ G.pairSupport,
          G.pairs.count s := by
        apply Finset.sum_congr rfl
        intro s hs
        have hp :=
          G.count_pos_of_mem_pairSupport s hs
        omega

  have hpartition :=
    card_filter_partition G.pairs Sym2.IsDiag

  have hnondiag := G.sum_nondiag_count
  have hcard := G.card_pairs

  change
    (G.pairs.filter Sym2.IsDiag).card +
      (∑ s ∈ G.pairSupport,
        (G.pairs.count s - 1)) +
          G.pairSupport.card =
            G.edges.card

  omega

/-- The original and simplified defect potentials
are exactly equal. -/
lemma phi_eq_defect
    (G : TGraph L V) :
    G.Phi = G.defect := by
  have h := G.phi_add_support_card
  unfold defect
  omega

/-- The simplified defect vanishes precisely
for simple graphs. -/
lemma defect_eq_zero_iff
    (G : TGraph L V) :
    G.defect = 0 ↔ G.IsSimple := by
  rw [← G.phi_eq_defect]
  exact G.phi_eq_zero_iff

/-! ### Strict decrease via the non-diagonal support -/

noncomputable def ndSupport (M : Multiset (Sym2 V)) : Finset (Sym2 V) :=
  (M.filter fun t => ¬ t.IsDiag).toFinset

lemma ndSupport_cons (a : Sym2 V) (M : Multiset (Sym2 V)) :
    ndSupport (a ::ₘ M) =
      if a.IsDiag then ndSupport M else insert a (ndSupport M) := by
  classical
  by_cases ha : a.IsDiag <;> simp [ndSupport, Multiset.filter_cons, ha]

lemma pair_absent_of_outside (G : TGraph L V) (a b : V)
    (hb : b ∉ G.closedNbr a) : s(a, b) ∉ G.pairs := by
  intro hm
  have hne : a ≠ b := by
    intro h
    subst b
    exact hb (G.mem_closedNbr_self a)
  obtain ⟨p, hp, he⟩ := (G.mem_pairs_iff _).mp hm
  exact hb (G.mem_closedNbr_of_adj a b ⟨hne, p, hp, he⟩)

lemma phi_switch_lt
    (G : TGraph L V) (e : L.E)
    (u v x y : V)
    (hdef :
      s(u, v).IsDiag ∨
        2 ≤ G.pairs.count s(u, v))
    (h1 : (e, s(u, v)) ∈ G.edges)
    (h2 : (e, s(x, y)) ∈
      G.edges.erase (e, s(u, v)))
    (hout :
      x ∉ G.closedNbr u ∪ G.closedNbr v ∧
      y ∉ G.closedNbr u ∪ G.closedNbr v) :
    (G.switch e u v x y).Phi < G.Phi := by
  classical
  let a := (e, s(u, v))
  let b := (e, s(x, y))
  let R := (G.edges.erase a).erase b
  have hE : G.edges = a ::ₘ b ::ₘ R := by
    have ha := Multiset.cons_erase h1
    have hb := Multiset.cons_erase h2
    change a ::ₘ G.edges.erase a = G.edges at ha
    change b ::ₘ R = G.edges.erase a at hb
    rw [← ha, ← hb]
  let M := R.map Prod.snd
  have hOld : G.pairs = s(u, v) ::ₘ s(x, y) ::ₘ M := by
    unfold pairs
    rw [hE]
    simp only [Multiset.map_cons, a, b, M]
  have hNew : (G.switch e u v x y).pairs = s(u, y) ::ₘ s(x, v) ::ₘ M := by
    change Multiset.map Prod.snd ((e, s(u, y)) ::ₘ (e, s(x, v)) ::ₘ R) = _
    simp only [Multiset.map_cons, M]
  have hyu : y ∉ G.closedNbr u := fun h => hout.2 (Finset.mem_union.mpr (Or.inl h))
  have hxv : x ∉ G.closedNbr v := fun h => hout.1 (Finset.mem_union.mpr (Or.inr h))
  have hxu : x ∉ G.closedNbr u := fun h => hout.1 (Finset.mem_union.mpr (Or.inl h))
  have hyv : y ∉ G.closedNbr v := fun h => hout.2 (Finset.mem_union.mpr (Or.inr h))
  have hA := G.pair_absent_of_outside u y hyu
  have hB : s(x, v) ∉ G.pairs := by
    intro h
    apply G.pair_absent_of_outside v x hxv
    rwa [Sym2.eq_swap]
  have hne (a b : V) (h : b ∉ G.closedNbr a) : a ≠ b := by
    intro he
    subst b
    exact h (G.mem_closedNbr_self a)
  have hdA : ¬ s(u, y).IsDiag := by simpa using hne u y hyu
  have hdB : ¬ s(x, v).IsDiag := by simpa using (hne v x hxv).symm
  have hAM : s(u, y) ∉ ndSupport M := by
    intro h
    apply hA
    rw [hOld]
    have hm : s(u, y) ∈ M := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp h)).1
    simp [hm]
  have hBM : s(x, v) ∉ ndSupport M := by
    intro h
    apply hB
    rw [hOld]
    have hm : s(x, v) ∈ M := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp h)).1
    simp [hm]
  have hdisj : ({u, v} : Finset V) ∩ {x, y} = ∅ := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.not_mem_empty, iff_false]
    rintro ⟨hz | hz, hw | hw⟩ <;> subst z <;>
      first | exact hne u x hxu hw | exact hne u y hyu hw | exact hne v x hxv hw | exact hne v y hyv hw
  have hOldS : G.pairSupport = ndSupport (s(u, v) ::ₘ s(x, y) ::ₘ M) := by
    change ndSupport G.pairs = _
    rw [hOld]
  have hNewS : (G.switch e u v x y).pairSupport = insert s(u, y) (insert s(x, v) (ndSupport M)) := by
    change ndSupport (G.switch e u v x y).pairs = _
    rw [hNew, ndSupport_cons, ndSupport_cons, if_neg hdA, if_neg hdB]
  have hcard : (G.switch e u v x y).edges.card = G.edges.card := by
    rw [hE]
    change ((e, s(u, y)) ::ₘ (e, s(x, v)) ::ₘ R).card = _
    simp
  have hlt : G.pairSupport.card < (G.switch e u v x y).pairSupport.card := by
    rw [hOldS, hNewS]
    by_cases he : s(u, y) = s(x, v)
    · obtain ⟨huv, hxy⟩ := switch_pairs_distinct u v x y hdisj he
      subst v
      subst y
      simp [ndSupport_cons, he, Finset.card_insert_of_not_mem, hBM]
    · have hnot : s(u, y) ∉ insert s(x, v) (ndSupport M) := by simp [he, hAM]
      rw [Finset.card_insert_of_not_mem hnot, Finset.card_insert_of_not_mem hBM]
      have hbound : (ndSupport (s(u, v) ::ₘ s(x, y) ::ₘ M)).card ≤ (ndSupport M).card + 1 := by
        by_cases hd : s(u, v).IsDiag
        · rw [ndSupport_cons, if_pos hd, ndSupport_cons]
          split <;> first | omega | exact Finset.card_insert_le _ _
        · have hm : 2 ≤ G.pairs.count s(u, v) := hdef.resolve_left hd
          have hneq : s(u, v) ≠ s(x, y) := by
            intro h
            have hu : u ∈ s(x, y) := by rw [← h]; simp [Sym2.mem_iff]
            rw [Sym2.mem_iff] at hu
            exact hu.elim (hne u x hxu) (hne u y hyu)
          rw [hOld] at hm
          have hc : 0 < M.count s(u, v) := by
            simp [Multiset.count_cons, hneq, Ne.symm hneq] at hm
            omega
          have hmem : s(u, v) ∈ ndSupport M := by
            simp [ndSupport, hd, Multiset.count_pos.mp hc]
          rw [ndSupport_cons, if_neg hd, ndSupport_cons]
          split
          · rw [Finset.insert_eq_of_mem hmem]
            omega
          · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hmem)]
            exact Finset.card_insert_le _ _
      omega
  have hP := G.phi_add_support_card
  have hQ := (G.switch e u v x y).phi_add_support_card
  omega

/-! ### Finding a second unprotected edge outside a forbidden set -/

lemma exists_unprot_outside (G H : TGraph L V) (e : L.E)
    (Δ : ℕ) (hdeg : ∀ v, G.deg v ≤ Δ) (W : Finset V)
    (hlarge : Δ * W.card < (G.unprot H e).card) :
    ∃ p ∈ G.unprot H e, ∀ w ∈ W, w ∉ p.2 := by
  classical
  by_contra hn
  push_neg at hn
  have hle : G.unprot H e ≤ G.edges := by
    unfold unprot
    exact le_trans (Multiset.filter_le _ _) (tsub_le_self)
  have hf : (G.unprot H e).filter (fun p => ∃ w ∈ W, w ∈ p.2) =
      G.unprot H e := by
    apply Multiset.filter_eq_self.mpr
    intro p hp
    exact hn p hp
  have hm : (G.unprot H e).filter (fun p => ∃ w ∈ W, w ∈ p.2) ≤
      G.edges.filter (fun p => ∃ w ∈ W, w ∈ p.2) :=
    Multiset.filter_le_filter _ hle
  rw [hf] at hm
  have hc := Multiset.card_le_card hm
  have hb := G.card_edges_meeting_le Δ hdeg W
  omega

lemma exists_unprot_outside_threshold (G H : TGraph L V) (e : L.E)
    (Δ : ℕ) (hdeg : ∀ v, G.deg v ≤ Δ) (W : Finset V)
    (hΔ : 2 ≤ Δ) (hW : W.card ≤ 2 * (Δ - 1))
    (hab : switchThreshold Δ ≤ (G.unprot H e).card) :
    ∃ p ∈ G.unprot H e, ∀ w ∈ W, w ∉ p.2 := by
  apply G.exists_unprot_outside H e Δ hdeg W
  rw [switchThreshold_eq Δ hΔ] at hab
  have hm := Nat.mul_le_mul_left Δ hW
  have he : Δ * (2 * (Δ - 1)) = 2 * Δ * (Δ - 1) := by ring
  rw [he] at hm
  omega

/-! ### Size of the forbidden neighbourhood -/

lemma defect_forbidden_bound (G : TGraph L V) (Δ : ℕ)
    (hdeg : ∀ w, G.deg w ≤ Δ) (u v : V)
    (hdef : s(u, v).IsDiag ∨ 2 ≤ G.pairs.count s(u, v))
    (hm : s(u, v) ∈ G.pairs) :
    (G.closedNbr u ∪ G.closedNbr v).card ≤ 2 * (Δ - 1) := by
  classical
  by_cases huv : u = v
  · subst v
    rw [Finset.union_self]
    have h := G.card_closedNbr_le_of_loop Δ hdeg u hm
    omega
  · have hd : ¬ s(u, v).IsDiag := by simpa using huv
    have hc := hdef.resolve_left hd
    have hu := G.card_closedNbr_le_of_double Δ hdeg u v huv hc
    have hc' : 2 ≤ G.pairs.count s(v, u) := by
      rwa [Sym2.eq_swap]
    have hv := G.card_closedNbr_le_of_double Δ hdeg v u (Ne.symm huv) hc'
    have hadj : G.Adj u v := ⟨huv, (G.mem_pairs_iff _).mp hm⟩
    have hadj' : G.Adj v u := by
      refine ⟨(Ne.symm huv), (G.mem_pairs_iff _).mp ?_⟩
      rwa [Sym2.eq_swap]
    have hi : ({u, v} : Finset V) ⊆ G.closedNbr u ∩ G.closedNbr v := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · subst z
        exact Finset.mem_inter.mpr ⟨G.mem_closedNbr_self u,
          G.mem_closedNbr_of_adj v u hadj'⟩
      · subst z
        exact Finset.mem_inter.mpr ⟨G.mem_closedNbr_of_adj u v hadj,
          G.mem_closedNbr_self v⟩
    have hi' := Finset.card_le_card hi
    have htwo : ({u, v} : Finset V).card = 2 := by simp [huv]
    rw [htwo] at hi'
    have hsum := Finset.card_union_add_card_inter (G.closedNbr u) (G.closedNbr v)
    omega

lemma exists_second_for_defect (G H : TGraph L V) (e : L.E)
    (Δ : ℕ) (hdeg : ∀ w, G.deg w ≤ Δ) (hΔ : 2 ≤ Δ)
    (u v : V) (hdef : s(u, v).IsDiag ∨ 2 ≤ G.pairs.count s(u, v))
    (hm : s(u, v) ∈ G.pairs)
    (hab : switchThreshold Δ ≤ (G.unprot H e).card) :
    ∃ p ∈ G.unprot H e, ∀ w ∈ G.closedNbr u ∪ G.closedNbr v, w ∉ p.2 := by
  exact G.exists_unprot_outside_threshold H e Δ hdeg _ hΔ
    (G.defect_forbidden_bound Δ hdeg u v hdef hm) hab

/-! ### Selecting a defective unprotected occurrence -/

lemma exists_defective_unprotected (G H : TGraph L V)
    (hsub : H.edges ≤ G.edges) (hH : H.IsSimple)
    (hG : ¬ G.IsSimple) :
    ∃ p ∈ G.edges - H.edges,
      p.2.IsDiag ∨ 2 ≤ G.pairs.count p.2 := by
  classical
  let R := G.edges - H.edges
  have hE : G.edges = H.edges + R := by
    change G.edges = H.edges + (G.edges - H.edges)
    rw [add_comm]
    exact (tsub_add_cancel_of_le hsub).symm
  have hP : G.pairs = H.pairs + R.map Prod.snd := by
    unfold pairs
    rw [hE, Multiset.map_add]
  have hHN : H.pairs.Nodup := hH.1
  by_contra hn
  push_neg at hn
  apply hG
  constructor
  · change G.pairs.Nodup
    rw [Multiset.nodup_iff_count_le_one]
    intro q
    by_cases hr : q ∈ R.map Prod.snd
    · obtain ⟨p, hp, he⟩ := Multiset.mem_map.mp hr
      have hh := (hn p hp).2
      rw [he] at hh
      omega
    · have hz := Multiset.count_eq_zero_of_not_mem hr
      have hh := Multiset.nodup_iff_count_le_one.mp hHN q
      rw [hP, Multiset.count_add, hz]
      omega
  · intro p hp
    rw [hE, Multiset.mem_add] at hp
    rcases hp with hp | hp
    · exact hH.2 p hp
    · exact (hn p hp).1

/-- Equal unordered type pairs admit compatible orientations. -/
lemma compatible_orientations (G : TGraph L V) (e : L.E)
    (u v x y : V)
    (h1 : G.LegalEdge (e, s(u, v)))
    (h2 : G.LegalEdge (e, s(x, y))) :
    (G.typing u = G.typing x ∧ G.typing v = G.typing y) ∨
    (G.typing u = G.typing y ∧ G.typing v = G.typing x) := by
  change s(G.typing u, G.typing v) = L.ends e at h1
  change s(G.typing x, G.typing y) = L.ends e at h2
  have he := h1.trans h2.symm
  exact Sym2.eq_iff.mp he

/-! ### Assembly of a safe switch -/

lemma defect_degree_ge_two (G : TGraph L V) (Δ : ℕ)
    (hdeg : ∀ w, G.deg w ≤ Δ) (u v : V)
    (hm : s(u,v) ∈ G.pairs)
    (hd : s(u,v).IsDiag ∨ 2 ≤ G.pairs.count s(u,v)) : 2 ≤ Δ := by
  classical
  have hb : G.pairs.count s(u,v) * smult u s(u,v) ≤ G.deg u := by
    rw [G.deg_as_pair_counts]
    exact Finset.single_le_sum (f := fun q : Sym2 V => G.pairs.count q * smult u q)
      (fun q _ => Nat.zero_le _) (Finset.mem_univ _)
  have hc := Multiset.count_pos.mpr hm
  have hD := hdeg u
  by_cases he : u = v
  · subst v
    simp [smult_mk] at hb
    omega
  · have hn : ¬ s(u,v).IsDiag := by simpa using he
    have ht := hd.resolve_left hn
    simp [smult_mk, he, Ne.symm he] at hb
    omega

lemma safe_switch_step (G H : TGraph L V) (Δ : ℕ)
    (hsub : H.edges ≤ G.edges) (hH : H.IsSimple)
    (hdeg : ∀ w, G.deg w ≤ Δ)
    (hlegal : ∀ p ∈ G.edges, G.LegalEdge p)
    (habund : ∀ e, (G.unprot H e).card = 0 ∨
      switchThreshold Δ ≤ (G.unprot H e).card)
    (hG : ¬ G.IsSimple) :
    ∃ G' : TGraph L V, G'.Phi < G.Phi ∧ G'.typing = G.typing ∧
      H.edges ≤ G'.edges ∧ (∀ e v, G'.inc e v = G.inc e v) ∧
      (∀ p ∈ G'.edges, G'.LegalEdge p) ∧
      (∀ e, (G'.unprot H e).card = (G.unprot H e).card) := by
  classical
  obtain ⟨⟨e,q⟩, ha, hd⟩ := G.exists_defective_unprotected H hsub hH hG
  revert ha hd
  refine Sym2.inductionOn q ?_
  intro u v ha hd
  let D := G.edges - H.edges
  have hE : G.edges = H.edges + D := by
    change G.edges = H.edges + (G.edges - H.edges)
    rw [add_comm]
    exact (tsub_add_cancel_of_le hsub).symm
  have h1 : (e,s(u,v)) ∈ G.edges := Multiset.mem_of_le tsub_le_self ha
  have hm := G.pair_mem_of_edge_mem _ h1
  have hΔ := G.defect_degree_ge_two Δ hdeg u v hm hd
  have hau : (e,s(u,v)) ∈ G.unprot H e := by
    exact Multiset.mem_filter.mpr ⟨ha,rfl⟩
  have hpos : 0 < (G.unprot H e).card := by
    apply Multiset.card_pos.mpr
    intro hz
    rw [hz] at hau
    simpa using hau
  have hab := (habund e).resolve_left (by omega)
  obtain ⟨⟨f,r⟩, hr, hout⟩ := G.exists_second_for_defect H e Δ hdeg hΔ u v hd hm hab
  have hr' := Multiset.mem_filter.mp hr
  obtain ⟨hb, hf⟩ := hr'
  change f = e at hf
  subst f
  revert hb hout
  refine Sym2.inductionOn r ?_
  intro x y hout hb
  have finish (x y : V) (hb : (e,s(x,y)) ∈ D)
      (hx : x ∉ G.closedNbr u ∪ G.closedNbr v)
      (hy : y ∉ G.closedNbr u ∪ G.closedNbr v)
      (hu : G.typing u = G.typing x) (hv : G.typing v = G.typing y) :
      ∃ G' : TGraph L V, G'.Phi < G.Phi ∧ G'.typing = G.typing ∧
        H.edges ≤ G'.edges ∧ (∀ e v, G'.inc e v = G.inc e v) ∧
        (∀ p ∈ G'.edges, G'.LegalEdge p) ∧
        (∀ e, (G'.unprot H e).card = (G.unprot H e).card) := by
    have hne : (e,s(x,y)) ≠ (e,s(u,v)) := by
      intro he
      have hp : s(x,y) = s(u,v) := congrArg Prod.snd he
      have hx' : x ∈ s(u,v) := by rw [← hp]; simp [Sym2.mem_iff]
      rcases Sym2.mem_iff.mp hx' with h | h
      · exact hx (Finset.mem_union.mpr (Or.inl (by simpa [h] using G.mem_closedNbr_self u)))
      · exact hx (Finset.mem_union.mpr (Or.inr (by simpa [h] using G.mem_closedNbr_self v)))
    have hb' : (e,s(x,y)) ∈ D.erase (e,s(u,v)) := by
      rwa [Multiset.mem_erase_of_ne hne]
    let R := (D.erase (e,s(u,v))).erase (e,s(x,y))
    have hD : D = (e,s(u,v)) ::ₘ (e,s(x,y)) ::ₘ R := by
      have haD : (e,s(u,v)) ∈ D := ha
      have hA := Multiset.cons_erase haD
      have hB := Multiset.cons_erase hb'
      calc
        D = (e,s(u,v)) ::ₘ D.erase (e,s(u,v)) := hA.symm
        _ = (e,s(u,v)) ::ₘ (e,s(x,y)) ::ₘ R := by
          rw [← hB]
    have hdec : G.edges = (e,s(u,v)) ::ₘ (e,s(x,y)) ::ₘ (H.edges + R) := by
      rw [hE,hD, add_comm H.edges]
      simp only [Multiset.cons_add, add_comm R H.edges]
    have h2 : (e,s(x,y)) ∈ G.edges.erase (e,s(u,v)) := by simp [hdec]
    exact ⟨G.switch e u v x y, G.phi_switch_lt e u v x y hd h1 h2 ⟨hx,hy⟩,
      rfl, G.protected_switch_of_decomposition H e u v x y R hdec,
      G.inc_switch e u v x y h1 h2, G.legal_switch e u v x y hlegal h1 hu hv,
      G.unprot_card_switch_of_decomposition H e u v x y R hdec⟩
  have hx : x ∉ G.closedNbr u ∪ G.closedNbr v := fun h => hout x h (by simp [Sym2.mem_iff])
  have hy : y ∉ G.closedNbr u ∪ G.closedNbr v := fun h => hout y h (by simp [Sym2.mem_iff])
  have h2 : (e,s(x,y)) ∈ G.edges := Multiset.mem_of_le tsub_le_self hb
  rcases G.compatible_orientations e u v x y (hlegal _ h1) (hlegal _ h2) with h | h
  · exact finish x y hb hx hy h.1 h.2
  · exact finish y x (by rwa [Sym2.eq_swap]) hy hx h.1 h.2

/-! ### Protected switching theorem -/

theorem protected_switching
    (G H : TGraph L V) (Δ : ℕ)
    (hsub : H.edges ≤ G.edges)
    (hHsimple : H.IsSimple)
    (hdeg : ∀ v, G.deg v ≤ Δ)
    (hlegal : ∀ p ∈ G.edges, G.LegalEdge p)
    (habund : ∀ e : L.E,
      (G.unprot H e).card = 0 ∨
        switchThreshold Δ ≤
          (G.unprot H e).card) :
    ∃ G' : TGraph L V,
      G'.typing = G.typing ∧
      G'.IsSimple ∧
      H.edges ≤ G'.edges ∧
      (∀ e v, G'.inc e v = G.inc e v) ∧
      (∀ p ∈ G'.edges, G'.LegalEdge p) := by
  classical
  have main (n : ℕ) : ∀ A : TGraph L V, A.Phi = n →
      H.edges ≤ A.edges → (∀ v, A.deg v ≤ Δ) →
      (∀ p ∈ A.edges, A.LegalEdge p) →
      (∀ e : L.E, (A.unprot H e).card = 0 ∨
        switchThreshold Δ ≤ (A.unprot H e).card) →
      ∃ B : TGraph L V, B.typing = A.typing ∧ B.IsSimple ∧
        H.edges ≤ B.edges ∧ (∀ e v, B.inc e v = A.inc e v) ∧
        (∀ p ∈ B.edges, B.LegalEdge p) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hn hAsub hAdeg hAlegal hAabund
      by_cases hs : A.IsSimple
      · exact ⟨A, rfl, hs, hAsub, fun _ _ => rfl, hAlegal⟩
      · obtain ⟨C, hlt, ht, hcsub, hinc, hclegal, hcard⟩ :=
          A.safe_switch_step H Δ hAsub hHsimple hAdeg hAlegal hAabund hs
        have hcdeg : ∀ v, C.deg v ≤ Δ := by
          intro v
          have he : C.deg v = A.deg v := by
            unfold deg
            exact Finset.sum_congr rfl (fun e _ => hinc e v)
          rw [he]
          exact hAdeg v
        have hcabund : ∀ e : L.E, (C.unprot H e).card = 0 ∨
            switchThreshold Δ ≤ (C.unprot H e).card := by
          intro e
          rw [hcard e]
          exact hAabund e
        have hlt' : C.Phi < n := hn ▸ hlt
        obtain ⟨B, hbt, hbs, hbsub, hbinc, hblegal⟩ :=
          ih C.Phi hlt' C rfl hcsub hcdeg hclegal hcabund
        exact ⟨B, hbt.trans ht, hbs, hbsub,
          fun e v => (hbinc e v).trans (hinc e v), hblegal⟩
  exact main G.Phi G rfl hsub hdeg hlegal habund

/-! ### Defect potential audit -/

#print axioms card_filter_partition
#print axioms count_eq_filter_card_local
#print axioms sum_count_support
#print axioms count_nondiag_filter
#print axioms count_pos_of_mem_pairSupport
#print axioms sum_nondiag_count
#print axioms phi_add_support_card
#print axioms phi_eq_defect
#print axioms defect_eq_zero_iff

/-! ### Axiom audit -/

#print axioms mem_pairs_iff
#print axioms pair_mem_of_edge_mem
#print axioms mem_pairSupport_iff
#print axioms card_pairs
#print axioms phi_eq_zero_iff
#print axioms switchThreshold_eq
#print axioms switch_typing
#print axioms smult_switch_identity
#print axioms incidence_as_sum
#print axioms inc_as_sum
#print axioms sum_color_contributions
#print axioms deg_as_endpoint_sum
#print axioms card_meeting_le_incidence_sum
#print axioms card_edges_meeting_le
#print axioms weighted_count_sum
#print axioms deg_as_pair_counts
#print axioms closedNbr_count_bound
#print axioms card_closedNbr_le_of_double
#print axioms card_closedNbr_le_of_loop
#print axioms sum_map_erase_add
#print axioms inc_switch
#print axioms profile_switch
#print axioms deg_switch
#print axioms switch_pairs_distinct
#print axioms legal_switch
#print axioms switch_edges_of_decomposition
#print axioms protected_switch_of_decomposition
#print axioms unprot_card_switch_of_decomposition
#print axioms ndSupport_cons
#print axioms pair_absent_of_outside
#print axioms phi_switch_lt
#print axioms exists_unprot_outside
#print axioms exists_unprot_outside_threshold
#print axioms defect_forbidden_bound
#print axioms exists_second_for_defect

#print axioms exists_defective_unprotected
#print axioms compatible_orientations

#print axioms defect_degree_ge_two
#print axioms safe_switch_step
#print axioms protected_switching

end TGraph

end ConnectedSpectra
