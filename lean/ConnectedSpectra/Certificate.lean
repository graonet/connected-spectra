import ConnectedSpectra.Switching

namespace ConnectedSpectra
open scoped BigOperators
variable {L : LCS}

def mk' {V : Type*} (typing : V → L.T) (edges : Multiset (L.E × Sym2 V)) :
    TGraph L V := ⟨typing, edges⟩

noncomputable def underlying {V : Type*} [DecidableEq V] [Fintype V]
    (typing : V → L.T) (edges : Multiset (L.E × Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ p ∈ edges, p.2 = s(u, v)

def IsRare (Δ : ℕ) (r : ℕ) : Prop := r < TGraph.switchThreshold Δ

structure Certificate (L : LCS) (h : Histogram L) where
  n : ℕ
  nonempty : 0 < n
  typing : Fin n → L.T
  tree : Multiset (L.E × Sym2 (Fin n))
  rare : Multiset (L.E × Sym2 (Fin n))
  b : Fin n → L.E → ℕ
  rab : L.E → ℕ
  tree_isTree : (underlying typing tree).IsTree
  protected_simple : (mk' typing (tree + rare)).IsSimple
  protected_legal : ∀ p ∈ tree + rare, (mk' typing (tree + rare)).LegalEdge p
  rare_small : ∀ e : L.E,
    IsRare L.Delta ((rare.filter fun p => p.1 = e).card) ∧
      ((rare.filter fun p => p.1 = e).card ≠ 0 → ∀ v, b v e = 0)
  abundant_big : ∀ e : L.E, rab e = 0 ∨ TGraph.switchThreshold L.Delta ≤ rab e
  rare_abundant_disjoint : ∀ e : L.E,
    (rare.filter fun p => p.1 = e).card ≠ 0 → rab e = 0
  stub_supported : ∀ (v : Fin n) (e : L.E), b v e ≠ 0 → typing v ∈ L.ends e
  balance_het : ∀ (e : L.E) (t₁ t₂ : L.T), L.ends e = s(t₁, t₂) → t₁ ≠ t₂ →
    (∑ v ∈ Finset.univ.filter (fun v => typing v = t₁), b v e) = rab e ∧
    (∑ v ∈ Finset.univ.filter (fun v => typing v = t₂), b v e) = rab e
  balance_hom : ∀ (e : L.E) (t : L.T), L.ends e = s(t, t) →
    (∑ v ∈ Finset.univ.filter (fun v => typing v = t), b v e) = 2 * rab e
  profile_ok : ∀ v : Fin n,
    (fun e => (mk' typing (tree + rare)).inc e v + b v e) ∈ L.Q (typing v)
  hist_ok : ∀ p : L.Profile,
    (Finset.univ.filter fun v : Fin n => typing v = p.1 ∧
      (fun e => (mk' typing (tree + rare)).inc e v + b v e) = (p.2 : L.E → ℕ)).card = h p

def HasCertificate (L : LCS) (h : Histogram L) : Prop := Nonempty (Certificate L h)

/-! ### Reduction of certificate sufficiency to a multigraph realization -/

theorem realize_from_multigraph (h : Histogram L) (c : Certificate L h)
    (G : TGraph L (Fin c.n))
    (ht : G.typing = c.typing)
    (hsub : c.tree + c.rare ≤ G.edges)
    (hinc : ∀ e v, G.inc e v =
      (mk' c.typing (c.tree + c.rare)).inc e v + c.b v e)
    (hlegal : ∀ p ∈ G.edges, G.LegalEdge p)
    (hcount : ∀ e, (G.unprot (mk' c.typing (c.tree + c.rare)) e).card = c.rab e)
    (hconn : ∀ J : TGraph L (Fin c.n), c.tree + c.rare ≤ J.edges → J.Connected) :
    Realizable L h := by
  classical
  have hp : ∀ v, G.profile v ∈ L.Q (G.typing v) := by
    intro v
    have he : G.profile v = fun e =>
        (mk' c.typing (c.tree + c.rare)).inc e v + c.b v e := by
      funext e
      exact hinc e v
    rw [he, ht]
    exact c.profile_ok v
  have hd : ∀ v, G.deg v ≤ L.Delta := G.deg_le_Delta hp
  have ha : ∀ e, (G.unprot (mk' c.typing (c.tree + c.rare)) e).card = 0 ∨
      TGraph.switchThreshold L.Delta ≤
        (G.unprot (mk' c.typing (c.tree + c.rare)) e).card := by
    intro e
    rw [hcount e]
    exact c.abundant_big e
  obtain ⟨J, hjt, hjs, hjsub, hji, hjlegal⟩ :=
    TGraph.protected_switching G (mk' c.typing (c.tree + c.rare))
      L.Delta hsub c.protected_simple hd hlegal ha
  have hjtype : J.typing = c.typing := hjt.trans ht
  have hjprofile : ∀ v, J.profile v = fun e =>
      (mk' c.typing (c.tree + c.rare)).inc e v + c.b v e := by
    intro v
    funext e
    exact (hji e v).trans (hinc e v)
  have hn : Nonempty (Fin c.n) := ⟨⟨0, c.nonempty⟩⟩
  refine ⟨c.n, J, ⟨hn, hjs, hjlegal, ?_⟩, hconn J hjsub, ?_⟩
  · intro v
    rw [hjprofile v, hjtype]
    exact c.profile_ok v
  · funext p
    unfold hist
    simp only [hjtype, hjprofile]
    exact c.hist_ok p

#print axioms realize_from_multigraph

/-! ### Connectivity and additive incidence -/

lemma underlying_adj_iff {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph L V) (u v : V) :
    (underlying G.typing G.edges).Adj u v ↔ G.Adj u v := by
  classical
  change (u ≠ v ∧ ((∃ p ∈ G.edges, p.2 = s(u, v)) ∨
    (∃ p ∈ G.edges, p.2 = s(v, u)))) ↔ G.Adj u v
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · obtain ⟨p, hp, he⟩ := h
      exact ⟨hne, p, hp, he.trans Sym2.eq_swap⟩
  · intro h
    exact ⟨h.1, Or.inl h.2⟩

lemma connected_of_tree_subset (h : Histogram L) (c : Certificate L h)
    (J : TGraph L (Fin c.n)) (hs : c.tree + c.rare ≤ J.edges) :
    J.Connected := by
  classical
  have ht : c.tree ≤ J.edges := le_trans (by
    exact le_add_right (le_refl c.tree)) hs
  have hle : underlying c.typing c.tree ≤ underlying J.typing J.edges := by
    intro u v huv
    have ha := (underlying_adj_iff (mk' c.typing c.tree) u v).mp huv
    obtain ⟨hne, p, hp, he⟩ := ha
    exact (underlying_adj_iff J u v).mpr
      ⟨hne, p, Multiset.mem_of_le ht hp, he⟩
  have hc := c.tree_isTree.1.mono hle
  unfold TGraph.Connected
  convert hc using 1
  ext u v
  exact (underlying_adj_iff J u v).symm

lemma inc_add_edges {V : Type*} [DecidableEq V] [Fintype V]
    (typing : V → L.T) (A B : Multiset (L.E × Sym2 V))
    (e : L.E) (v : V) :
    (mk' typing (A + B)).inc e v =
      (mk' typing A).inc e v + (mk' typing B).inc e v := by
  rw [TGraph.inc_as_sum, TGraph.inc_as_sum, TGraph.inc_as_sum]
  change ((A + B).map (TGraph.edgeContribution e v)).sum =
    (A.map (TGraph.edgeContribution e v)).sum +
      (B.map (TGraph.edgeContribution e v)).sum
  rw [Multiset.map_add, Multiset.sum_add]

#print axioms underlying_adj_iff
#print axioms connected_of_tree_subset
#print axioms inc_add_edges

/-! ### Pairing finite lists of stubs -/

/-- Pair two equally long lists, preserving endpoint multiplicities. -/
lemma pair_heterotypic {V : Type*} [DecidableEq V]
    (P Q : V → Prop) (n : ℕ) (xs ys : List V)
    (hx : xs.length = n) (hy : ys.length = n)
    (hP : ∀ x ∈ xs, P x) (hQ : ∀ y ∈ ys, Q y) :
    ∃ M : Multiset (Sym2 V), M.card = n ∧
      (∀ z, (M.map (smult z)).sum =
        (xs.map (fun x => if x = z then 1 else 0)).sum +
        (ys.map (fun y => if y = z then 1 else 0)).sum) ∧
      (∀ q ∈ M, ∃ x y, P x ∧ Q y ∧ q = s(x, y)) := by
  induction n generalizing xs ys with
  | zero =>
    have ex : xs = [] := by
      cases xs with
      | nil => rfl
      | cons x xs => simp at hx
    have ey : ys = [] := by
      cases ys with
      | nil => rfl
      | cons y ys => simp at hy
    subst xs
    subst ys
    exact ⟨0, by simp, by simp, by simp⟩
  | succ n ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        have hx' : xs.length = n := by simpa using hx
        have hy' : ys.length = n := by simpa using hy
        obtain ⟨M, hc, hi, hl⟩ := ih xs ys hx' hy'
          (fun a ha => hP a (by simp [ha]))
          (fun a ha => hQ a (by simp [ha]))
        refine ⟨s(x, y) ::ₘ M, ?_, ?_, ?_⟩
        · simp [hc]
        · intro z
          simp only [Multiset.map_cons, Multiset.sum_cons, smult_mk,
            List.map_cons, List.sum_cons, hi z]
          omega
        · intro q hq
          rcases Multiset.mem_cons.mp hq with he | hm
          · exact ⟨x, y, hP x (by simp), hQ y (by simp), he⟩
          · exact hl q hm

/-- Pair a list of even length, preserving endpoint multiplicities. -/
lemma pair_homotypic {V : Type*} [DecidableEq V]
    (P : V → Prop) (n : ℕ) (xs : List V)
    (hx : xs.length = 2 * n) (hP : ∀ x ∈ xs, P x) :
    ∃ M : Multiset (Sym2 V), M.card = n ∧
      (∀ z, (M.map (smult z)).sum =
        (xs.map (fun x => if x = z then 1 else 0)).sum) ∧
      (∀ q ∈ M, ∃ x y, P x ∧ P y ∧ q = s(x, y)) := by
  induction n generalizing xs with
  | zero =>
    have ex : xs = [] := by
      cases xs with
      | nil => rfl
      | cons x xs => simp at hx
    subst xs
    exact ⟨0, by simp, by simp, by simp⟩
  | succ n ih =>
    cases xs with
    | nil =>
      simp only [List.length_nil] at hx
      omega
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hx
        omega
      | cons y xs =>
        have hx' : xs.length = 2 * n := by
          simp only [List.length_cons] at hx
          omega
        obtain ⟨M, hc, hi, hl⟩ := ih xs hx'
          (fun a ha => hP a (by simp [ha]))
        refine ⟨s(x, y) ::ₘ M, ?_, ?_, ?_⟩
        · simp [hc]
        · intro z
          simp only [Multiset.map_cons, Multiset.sum_cons, smult_mk,
            List.map_cons, List.sum_cons, hi z]
          omega
        · intro q hq
          rcases Multiset.mem_cons.mp hq with he | hm
          · exact ⟨x, y, hP x (by simp), hP y (by simp), he⟩
          · exact hl q hm

#print axioms pair_heterotypic
#print axioms pair_homotypic

/-! ### Expanding prescribed stub multiplicities -/

/-- A finite set of vertices with prescribed multiplicities admits a list
    of stubs with exactly those multiplicities. -/
lemma exists_stub_list {V : Type*} [DecidableEq V]
    (S : Finset V) (b : V → ℕ) :
    ∃ xs : List V,
      xs.length = ∑ v ∈ S, b v ∧
      (∀ z, (xs.map (fun x => if x = z then 1 else 0)).sum =
        if z ∈ S then b z else 0) ∧
      (∀ x ∈ xs, x ∈ S) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨xs, hl, hc, hm⟩ := ih
    refine ⟨List.replicate (b a) a ++ xs, ?_, ?_, ?_⟩
    · simp [hl, Finset.sum_insert, ha]
    · intro z
      have hr : ∀ n : ℕ,
          ((List.replicate n a).map (fun x => if x = z then 1 else 0)).sum =
            if a = z then n else 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          by_cases h : a = z <;> simp [List.replicate_succ, ih, h, Nat.add_comm]
      rw [List.map_append, List.sum_append, hr, hc]
      by_cases hz : a = z
      · subst z
        simp [ha]
      · have hza : z ≠ a := Ne.symm hz
        simp [hz, hza]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · have he : x = a := by
          have aux : ∀ n : ℕ, x ∈ List.replicate n a → x = a := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              intro hn
              rw [List.replicate_succ, List.mem_cons] at hn
              exact hn.elim id ih
          exact aux (b a) hx
        subst x
        simp
      · exact Finset.mem_insert_of_mem (hm x hx)

/-- The stubs of a given type have the cardinality prescribed by the
    corresponding finite sum. -/
lemma exists_typed_stub_list {V : Type*} [DecidableEq V] [Fintype V]
    (typing : V → L.T) (b : V → ℕ) (t : L.T) :
    ∃ xs : List V,
      xs.length = ∑ v ∈ Finset.univ.filter (fun v => typing v = t), b v ∧
      (∀ z, (xs.map (fun x => if x = z then 1 else 0)).sum =
        if typing z = t then b z else 0) ∧
      (∀ x ∈ xs, typing x = t) := by
  obtain ⟨xs, hl, hc, hm⟩ := exists_stub_list
    (Finset.univ.filter (fun v => typing v = t)) b
  refine ⟨xs, hl, ?_, ?_⟩
  · intro z
    simpa using hc z
  · intro x hx
    exact (Finset.mem_filter.mp (hm x hx)).2

#print axioms exists_stub_list
#print axioms exists_typed_stub_list

/-! ### Realizing the residual stubs of a single color -/

lemma exists_color_residual (h : Histogram L) (c : Certificate L h)
    (e : L.E) :
    ∃ M : Multiset (Sym2 (Fin c.n)), M.card = c.rab e ∧
      (∀ v, (M.map (smult v)).sum = c.b v e) ∧
      (∀ q ∈ M, Sym2.map c.typing q = L.ends e) := by
  classical
  have aux : ∀ q : Sym2 L.T, L.ends e = q →
      ∃ M : Multiset (Sym2 (Fin c.n)), M.card = c.rab e ∧
        (∀ v, (M.map (smult v)).sum = c.b v e) ∧
        (∀ p ∈ M, Sym2.map c.typing p = L.ends e) := by
    intro q
    refine Sym2.inductionOn q ?_
    intro t u he
    by_cases htu : t = u
    · subst u
      obtain ⟨xs, hx, hi, ht⟩ := exists_typed_stub_list c.typing (fun v => c.b v e) t
      obtain ⟨M, hc, hm, hl⟩ := pair_homotypic
        (fun v => c.typing v = t) (c.rab e) xs
        (hx.trans (c.balance_hom e t he)) ht
      refine ⟨M, hc, ?_, ?_⟩
      · intro v
        rw [hm v, hi v]
        by_cases hv : c.typing v = t
        · simp [hv]
        · have hz : c.b v e = 0 := by
            by_contra hn
            have hs := c.stub_supported v e hn
            rw [he] at hs
            exact hv (by simpa [Sym2.mem_iff] using hs)
          simp [hv, hz]
      · intro p hp
        obtain ⟨x, y, hxt, hyt, rfl⟩ := hl p hp
        change s(c.typing x, c.typing y) = L.ends e
        rw [hxt, hyt, he]
    · obtain ⟨xs, hx, hi, ht⟩ := exists_typed_stub_list c.typing (fun v => c.b v e) t
      obtain ⟨ys, hy, hj, hu⟩ := exists_typed_stub_list c.typing (fun v => c.b v e) u
      have hb := c.balance_het e t u he htu
      obtain ⟨M, hc, hm, hl⟩ := pair_heterotypic
        (fun v => c.typing v = t) (fun v => c.typing v = u)
        (c.rab e) xs ys (hx.trans hb.1) (hy.trans hb.2) ht hu
      refine ⟨M, hc, ?_, ?_⟩
      · intro v
        rw [hm v, hi v, hj v]
        by_cases hv : c.typing v = t
        · have hvu : c.typing v ≠ u := fun h => htu (hv.symm.trans h)
          rw [if_pos hv, if_neg hvu, Nat.add_zero]
        · by_cases hvu : c.typing v = u
          · rw [if_neg hv, if_pos hvu, Nat.zero_add]
          · have hz : c.b v e = 0 := by
              by_contra hn
              have hs := c.stub_supported v e hn
              rw [he] at hs
              have hd : c.typing v = t ∨ c.typing v = u := by
                simpa [Sym2.mem_iff] using hs
              exact hd.elim hv hvu
            simp [hv, hvu, hz]
      · intro p hp
        obtain ⟨x, y, hxt, hyu, rfl⟩ := hl p hp
        change s(c.typing x, c.typing y) = L.ends e
        rw [hxt, hyu, he]
  exact aux (L.ends e) rfl

#print axioms exists_color_residual

/-! ### Combining the residual multigraphs -/

lemma combine_color_multisets {V : Type*} [DecidableEq V]
    (M : L.E → Multiset (Sym2 V)) (S : Finset L.E) :
    ∃ R : Multiset (L.E × Sym2 V),
      (∀ e, R.filter (fun p => p.1 = e) =
        if e ∈ S then (M e).map (fun q => (e, q)) else 0) ∧
      (∀ p ∈ R, p.1 ∈ S ∧ p.2 ∈ M p.1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨R, hf, hm⟩ := ih
    refine ⟨(M a).map (fun q => (a, q)) + R, ?_, ?_⟩
    · intro e
      rw [Multiset.filter_add, hf e]
      by_cases he : a = e
      · subst e
        simp [ha]
        induction M a using Multiset.induction_on with
        | empty => simp
        | cons q Q ihQ => simp [Multiset.map_cons, Multiset.filter_cons, ihQ]
      · have hea : e ≠ a := Ne.symm he
        simp [he, hea]
        induction M a using Multiset.induction_on with
        | empty => simp
        | cons q Q ihQ => simp [Multiset.map_cons, Multiset.filter_cons, he, ihQ]
    · intro p hp
      rw [Multiset.mem_add] at hp
      rcases hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
        exact ⟨Finset.mem_insert_self _ _, hq⟩
      · exact ⟨Finset.mem_insert_of_mem (hm p hp).1, (hm p hp).2⟩

lemma exists_residual_multigraph (h : Histogram L) (c : Certificate L h) :
    ∃ R : Multiset (L.E × Sym2 (Fin c.n)),
      (∀ e, (R.filter fun p => p.1 = e).card = c.rab e) ∧
      (∀ e v, (mk' c.typing R).inc e v = c.b v e) ∧
      (∀ p ∈ R, (mk' c.typing R).LegalEdge p) := by
  classical
  choose M hc hi hl using exists_color_residual h c
  obtain ⟨R, hf, hm⟩ := combine_color_multisets M Finset.univ
  have hf' : ∀ e, R.filter (fun p => p.1 = e) =
      (M e).map (fun q => (e, q)) := by
    intro e
    simpa using hf e
  refine ⟨R, ?_, ?_, ?_⟩
  · intro e
    rw [hf' e, Multiset.card_map, hc e]
  · intro e v
    change ((R.filter fun p => p.1 = e).map (fun p => smult v p.2)).sum = c.b v e
    rw [hf' e, Multiset.map_map]
    exact hi e v
  · intro p hp
    exact hl p.1 p.2 (hm p hp).2

#print axioms combine_color_multisets
#print axioms exists_residual_multigraph

/-! ### Extracting a typed spanning tree -/

/-- Removing an edge with an alternative route preserves connectivity. -/
lemma connected_sdiff_of_alternative {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (u v : V)
    (hr : (G \ SimpleGraph.fromEdgeSet {s(u, v)}).Reachable u v) :
    (G \ SimpleGraph.fromEdgeSet {s(u, v)}).Connected := by
  classical
  let H := G \ SimpleGraph.fromEdgeSet {s(u, v)}
  have hadj : ∀ a b, G.Adj a b → H.Reachable a b := by
    intro a b hab
    by_cases he : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp he with h | h
      · rcases h with ⟨rfl, rfl⟩
        exact hr
      · rcases h with ⟨rfl, rfl⟩
        exact hr.symm
    · have hh : H.Adj a b := by
        change G.Adj a b ∧ ¬ (SimpleGraph.fromEdgeSet {s(u, v)}).Adj a b
        refine ⟨hab, ?_⟩
        intro hf
        apply he
        have hf' : (a = u ∧ b = v ∨ a = v ∧ b = u) ∧ a ≠ b := by
          simpa [SimpleGraph.fromEdgeSet] using hf
        exact Sym2.eq_iff.mpr hf'.1
      exact ⟨SimpleGraph.Walk.cons hh SimpleGraph.Walk.nil⟩
  have hwalk : ∀ {a b : V}, G.Walk a b → H.Reachable a b := by
    intro a b p
    induction p with
    | nil => exact ⟨SimpleGraph.Walk.nil⟩
    | cons h p ih => exact (hadj _ _ h).trans ih
  letI : Nonempty V := hc.nonempty
  refine SimpleGraph.Connected.mk ?_
  intro a b
  obtain ⟨p⟩ := hc a b
  exact hwalk p

/-- A finite connected graph has a spanning tree, by edge minimality. -/
lemma exists_spanning_tree_finite {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsTree := by
  classical
  let P : ℕ → Prop := fun n => ∃ H : SimpleGraph V,
    H ≤ G ∧ H.Connected ∧ H.edgeFinset.card = n
  have hex : ∃ n, P n := ⟨G.edgeFinset.card, G, le_rfl, hc, rfl⟩
  obtain ⟨H, hHG, hconn, hcard⟩ := Nat.find_spec hex
  refine ⟨H, hHG, ⟨hconn, ?_⟩⟩
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v huv
  apply SimpleGraph.isBridge_iff.mpr
  refine ⟨huv, ?_⟩
  intro hr
  let J := H \ SimpleGraph.fromEdgeSet {s(u, v)}
  have hjconn : J.Connected := connected_sdiff_of_alternative H hconn u v hr
  have hjle : J ≤ H := by
    intro a b hab
    exact hab.1
  have hnot : ¬ J.Adj u v := by
    intro hj
    have hf : (SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v := by
      simp [SimpleGraph.fromEdgeSet, huv.ne]
    exact hj.2 hf
  have hjlt : J < H := lt_of_le_of_ne hjle (fun he => hnot (he.symm ▸ huv))
  have hsmall : J.edgeFinset.card < H.edgeFinset.card :=
    Finset.card_lt_card (SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr hjlt)
  have hmin := Nat.find_min' hex (show P J.edgeFinset.card from
    ⟨J, hjle.trans hHG, hjconn, by
      exact congrArg
        (fun i : Fintype J.edgeSet => (@SimpleGraph.edgeFinset V J i).card)
        (Subsingleton.elim _ _)⟩)
  omega

lemma exists_underlying_tree {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph L V) (hc : G.Connected) :
    ∃ S : SimpleGraph V, S ≤ underlying G.typing G.edges ∧ S.IsTree := by
  classical
  have hconn : (underlying G.typing G.edges).Connected := by
    unfold TGraph.Connected at hc
    convert hc using 1
    ext u v
    exact underlying_adj_iff G u v
  exact exists_spanning_tree_finite _ hconn

/-- Lift a spanning subgraph to the original colored edge multiset. -/
lemma lift_underlying_subgraph {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph L V) (S : SimpleGraph V)
    (hs : S ≤ underlying G.typing G.edges) :
    ∃ T : Multiset (L.E × Sym2 V), T ≤ G.edges ∧
      underlying G.typing T = S := by
  classical
  let P : L.E × Sym2 V → Prop := fun p =>
    ∃ x y : V, S.Adj x y ∧ p.2 = s(x, y)
  let T := G.edges.filter P
  refine ⟨T, Multiset.filter_le _ _, ?_⟩
  ext u v
  change (underlying (mk' G.typing T).typing (mk' G.typing T).edges).Adj u v ↔ S.Adj u v
  rw [underlying_adj_iff]
  constructor
  · rintro ⟨hne, p, hp, he⟩
    have hp' : p ∈ G.edges.filter P := hp
    obtain ⟨x, y, hxy, hpair⟩ := (Multiset.mem_filter.mp hp').2
    have hEq : s(x, y) = s(u, v) := hpair.symm.trans he
    rcases Sym2.eq_iff.mp hEq with h | h
    · rcases h with ⟨rfl, rfl⟩
      exact hxy
    · rcases h with ⟨rfl, rfl⟩
      exact hxy.symm
  · intro huv
    have ha := (underlying_adj_iff G u v).mp (hs huv)
    obtain ⟨hne, p, hp, he⟩ := ha
    refine ⟨hne, p, ?_, he⟩
    change p ∈ G.edges.filter P
    exact Multiset.mem_filter.mpr ⟨hp, u, v, huv, he⟩

lemma exists_typed_spanning_tree {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph L V) (hc : G.Connected) :
    ∃ T : Multiset (L.E × Sym2 V), T ≤ G.edges ∧
      (underlying G.typing T).IsTree := by
  obtain ⟨S, hs, ht⟩ := exists_underlying_tree G hc
  obtain ⟨T, hsub, he⟩ := lift_underlying_subgraph G S hs
  exact ⟨T, hsub, he.symm ▸ ht⟩

#print axioms connected_sdiff_of_alternative
#print axioms exists_spanning_tree_finite
#print axioms exists_underlying_tree
#print axioms lift_underlying_subgraph
#print axioms exists_typed_spanning_tree

/-! ### Residual partition by color multiplicity -/

theorem residual_partition {V : Type*} [DecidableEq V]
    (D : Multiset (L.E × Sym2 V)) (K : ℕ) :
    ∃ R A : Multiset (L.E × Sym2 V),
      R + A = D ∧
      ∀ e : L.E,
        R.filter (fun p => p.1 = e) =
          (if (D.filter (fun p => p.1 = e)).card < K then
            D.filter (fun p => p.1 = e) else 0) ∧
        A.filter (fun p => p.1 = e) =
          (if (D.filter (fun p => p.1 = e)).card < K then
            0 else D.filter (fun p => p.1 = e)) := by
  classical
  let P : L.E × Sym2 V → Prop := fun p =>
    (D.filter (fun q => q.1 = p.1)).card < K
  refine ⟨D.filter P, D.filter (fun p => ¬ P p), ?_, ?_⟩
  · exact Multiset.filter_add_not P D
  · intro e
    by_cases he : (D.filter (fun p => p.1 = e)).card < K
    · simp only [if_pos he]
      constructor <;> apply Multiset.ext.mpr <;> intro p <;>
        by_cases hp : p.1 = e <;> simp [Multiset.count_filter, P, hp, he]
    · simp only [if_neg he]
      constructor <;> apply Multiset.ext.mpr <;> intro p <;>
        by_cases hp : p.1 = e <;> simp [Multiset.count_filter, P, hp, he]

theorem residual_partition_counts {V : Type*} [DecidableEq V]
    (D : Multiset (L.E × Sym2 V)) (K : ℕ) (hK : 0 < K) :
    ∃ R A : Multiset (L.E × Sym2 V), R + A = D ∧
      ∀ e : L.E,
        (R.filter (fun p => p.1 = e)).card < K ∧
        ((A.filter (fun p => p.1 = e)).card = 0 ∨
          K ≤ (A.filter (fun p => p.1 = e)).card) ∧
        ((R.filter (fun p => p.1 = e)).card ≠ 0 →
          A.filter (fun p => p.1 = e) = 0) := by
  classical
  obtain ⟨R, A, hsum, hf⟩ := residual_partition D K
  refine ⟨R, A, hsum, ?_⟩
  intro e
  obtain ⟨hr, ha⟩ := hf e
  by_cases he : (D.filter (fun p => p.1 = e)).card < K
  · rw [if_pos he] at hr ha
    rw [hr, ha]
    simp [he]
  · rw [if_neg he] at hr ha
    rw [hr, ha]
    simp [hK, Nat.le_of_not_gt he]

#print axioms residual_partition
#print axioms residual_partition_counts

/-! ### Typed residual incidence balances -/

lemma sum_typed_smult {V : Type*} [DecidableEq V] [Fintype V]
    (typing : V → L.T) (t : L.T) (q : Sym2 V) :
    (∑ v ∈ Finset.univ.filter (fun v => typing v = t), smult v q) =
      smult t (Sym2.map typing q) := by
  classical
  induction q using Sym2.ind with
  | _ a b =>
    change (∑ v ∈ Finset.univ.filter (fun v => typing v = t),
      smult v s(a, b)) = smult t s(typing a, typing b)
    have endpoint (x : V) :
        (∑ v ∈ Finset.univ.filter (fun v => typing v = t),
          (if x = v then 1 else 0 : ℕ)) =
          (if typing x = t then 1 else 0) := by
      by_cases hx : typing x = t
      · rw [if_pos hx]
        rw [Finset.sum_eq_single x]
        · simp
        · intro y hy hyx
          simp [Ne.symm hyx]
        · intro hn
          exact (hn (by simp [hx])).elim
      · rw [if_neg hx]
        apply Finset.sum_eq_zero
        intro y hy
        have hyt := (Finset.mem_filter.mp hy).2
        have hxy : x ≠ y := by
          intro h
          exact hx (h ▸ hyt)
        simp [hxy]
    simp only [smult_mk, Finset.sum_add_distrib]
    rw [endpoint a, endpoint b]

lemma sum_typed_residual {V : Type*} [DecidableEq V] [Fintype V]
    (typing : V → L.T) (M : Multiset (Sym2 V)) (e : L.E) (t : L.T)
    (hl : ∀ q ∈ M, Sym2.map typing q = L.ends e) :
    (∑ v ∈ Finset.univ.filter (fun v => typing v = t),
      (M.map (smult v)).sum) = M.card * smult t (L.ends e) := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | cons q M ih =>
    have hq := hl q (by simp)
    have hm : ∀ r ∈ M, Sym2.map typing r = L.ends e := by
      intro r hr
      exact hl r (by simp [hr])
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      Finset.sum_add_distrib]
    rw [sum_typed_smult, hq, ih hm]
    ring

lemma typed_incidence_balance {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph L V) (hl : ∀ p ∈ G.edges, G.LegalEdge p)
    (e : L.E) (t : L.T) :
    (∑ v ∈ Finset.univ.filter (fun v => G.typing v = t), G.inc e v) =
      (G.edges.filter (fun p => p.1 = e)).card * smult t (L.ends e) := by
  classical
  let M := (G.edges.filter (fun p => p.1 = e)).map Prod.snd
  have hm : ∀ q ∈ M, Sym2.map G.typing q = L.ends e := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hq
    obtain ⟨hpG, hpe⟩ := Multiset.mem_filter.mp hp
    have hh := hl p hpG
    unfold TGraph.LegalEdge at hh
    rw [hpe] at hh
    exact hh
  have hh := sum_typed_residual G.typing M e t hm
  simpa [M, TGraph.inc, Multiset.map_map, Function.comp_def] using hh

lemma residual_balance_het {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph L V) (hl : ∀ p ∈ G.edges, G.LegalEdge p)
    (e : L.E) (s t : L.T) (he : L.ends e = s(s, t)) (hst : s ≠ t) :
    (∑ v ∈ Finset.univ.filter (fun v => G.typing v = s), G.inc e v) =
      (G.edges.filter (fun p => p.1 = e)).card ∧
    (∑ v ∈ Finset.univ.filter (fun v => G.typing v = t), G.inc e v) =
      (G.edges.filter (fun p => p.1 = e)).card := by
  constructor <;> rw [typed_incidence_balance G hl, he] <;>
    simp [smult_mk, hst, Ne.symm hst]

lemma residual_balance_hom {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph L V) (hl : ∀ p ∈ G.edges, G.LegalEdge p)
    (e : L.E) (t : L.T) (he : L.ends e = s(t, t)) :
    (∑ v ∈ Finset.univ.filter (fun v => G.typing v = t), G.inc e v) =
      2 * (G.edges.filter (fun p => p.1 = e)).card := by
  rw [typed_incidence_balance G hl, he]
  simp [smult_mk, Nat.mul_comm]

#print axioms sum_typed_smult
#print axioms sum_typed_residual
#print axioms typed_incidence_balance
#print axioms residual_balance_het
#print axioms residual_balance_hom

/-! ### Auxiliary properties for certificate necessity -/

lemma simple_of_edge_subset {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph L V) (M : Multiset (L.E × Sym2 V))
    (hs : G.IsSimple) (hm : M ≤ G.edges) :
    (mk' G.typing M).IsSimple := by
  classical
  constructor
  · change (M.map Prod.snd).Nodup
    exact Multiset.nodup_of_le (Multiset.map_le_map hm) hs.1
  · intro p hp
    exact hs.2 p (Multiset.mem_of_le hm hp)

lemma legal_of_edge_subset {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph L V) (M : Multiset (L.E × Sym2 V))
    (hl : ∀ p ∈ G.edges, G.LegalEdge p) (hm : M ≤ G.edges) :
    ∀ p ∈ M, (mk' G.typing M).LegalEdge p := by
  intro p hp
  exact hl p (Multiset.mem_of_le hm hp)

lemma inc_zero_of_empty_color {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph L V) (e : L.E)
    (he : G.edges.filter (fun p => p.1 = e) = 0) (v : V) :
    G.inc e v = 0 := by
  unfold TGraph.inc
  rw [he]
  simp

lemma legal_inc_supported {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph L V) (hl : ∀ p ∈ G.edges, G.LegalEdge p)
    (v : V) (e : L.E) (hi : G.inc e v ≠ 0) :
    G.typing v ∈ L.ends e := by
  classical
  by_contra hn
  have hz := typed_incidence_balance G hl e (G.typing v)
  rw [(smult_eq_zero_iff (G.typing v) (L.ends e)).mpr hn, mul_zero] at hz
  have hv : v ∈ Finset.univ.filter (fun w => G.typing w = G.typing v) := by simp
  have hb : G.inc e v ≤ ∑ w ∈ Finset.univ.filter
      (fun w => G.typing w = G.typing v), G.inc e w :=
    Finset.single_le_sum (fun w _ => Nat.zero_le (G.inc e w)) hv
  omega

lemma profile_of_edge_decomposition {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph L V) (P A : Multiset (L.E × Sym2 V))
    (he : P + A = G.edges) (v : V) :
    (fun e => (mk' G.typing P).inc e v + (mk' G.typing A).inc e v) =
      G.profile v := by
  funext e
  rw [← inc_add_edges, he]
  rfl

#print axioms simple_of_edge_subset
#print axioms legal_of_edge_subset
#print axioms inc_zero_of_empty_color
#print axioms legal_inc_supported
#print axioms profile_of_edge_decomposition

theorem certificate_of_realizable (h : Histogram L) (hreal : Realizable L h) :
    HasCertificate L h := by
  classical
  obtain ⟨n, G, hadm, hconn, hhist⟩ := hreal
  obtain ⟨hne, hs, hl, hprof⟩ := hadm
  obtain ⟨T, hT, htree⟩ := exists_typed_spanning_tree G hconn
  have hn : 0 < n := by
    obtain ⟨v⟩ := hne
    exact Nat.zero_lt_of_lt v.isLt
  have hK : 0 < TGraph.switchThreshold L.Delta := by
    unfold TGraph.switchThreshold
    split <;> omega
  obtain ⟨R, A, hRA, hcounts⟩ :=
    residual_partition_counts (G.edges - T) (TGraph.switchThreshold L.Delta) hK
  have hsum : (T + R) + A = G.edges := by
    rw [add_assoc, hRA, add_comm T]
    exact tsub_add_cancel_of_le hT
  have hP : T + R ≤ G.edges := by
    rw [← hsum]
    exact le_add_right (le_refl _)
  have hA : A ≤ G.edges := by
    rw [← hsum, add_comm (T + R) A]
    exact le_add_right (le_refl _)
  let B := mk' G.typing A
  have hBl : ∀ p ∈ B.edges, B.LegalEdge p :=
    legal_of_edge_subset G A hl hA
  have hp := profile_of_edge_decomposition G (T + R) A hsum
  refine ⟨{
    n := n
    nonempty := hn
    typing := G.typing
    tree := T
    rare := R
    b := fun v e => B.inc e v
    rab := fun e => (A.filter fun p => p.1 = e).card
    tree_isTree := htree
    protected_simple := simple_of_edge_subset G (T + R) hs hP
    protected_legal := legal_of_edge_subset G (T + R) hl hP
    rare_small := ?_
    abundant_big := ?_
    rare_abundant_disjoint := ?_
    stub_supported := ?_
    balance_het := ?_
    balance_hom := ?_
    profile_ok := ?_
    hist_ok := ?_ }⟩
  · intro e
    refine ⟨(hcounts e).1, ?_⟩
    intro hr v
    exact inc_zero_of_empty_color B e ((hcounts e).2.2 hr) v
  · intro e
    exact (hcounts e).2.1
  · intro e hr
    -- `rw` needs a syntactic match, and the goal's `Multiset.filter`
    -- carries a different `DecidablePred` instance from the one in
    -- `hcounts`. `exact` unifies up to defeq, as the bullet above does.
    exact Multiset.card_eq_zero.mpr ((hcounts e).2.2 hr)
  · intro v e hi
    exact legal_inc_supported B hBl v e hi
  · intro e t u he htu
    exact residual_balance_het B hBl e t u he htu
  · intro e t he
    exact residual_balance_hom B hBl e t he
  · intro v
    change (fun e => (mk' G.typing (T + R)).inc e v +
      (mk' G.typing A).inc e v) ∈ L.Q (G.typing v)
    rw [hp v]
    exact hprof v
  · intro p
    change (Finset.univ.filter fun v : Fin n => G.typing v = p.1 ∧
      (fun e => (mk' G.typing (T + R)).inc e v +
        (mk' G.typing A).inc e v) = (p.2 : L.E → ℕ)).card = h p
    simp only [hp]
    exact congrFun hhist p

#print axioms certificate_of_realizable

theorem realizable_of_certificate (h : Histogram L) (hcert : HasCertificate L h) :
    Realizable L h := by
  classical
  obtain ⟨c⟩ := hcert
  obtain ⟨R, hc, hi, hl⟩ := exists_residual_multigraph h c
  let P := c.tree + c.rare
  let G := mk' c.typing (P + R)
  apply realize_from_multigraph h c G
  · rfl
  · change P ≤ P + R
    exact le_add_right (le_refl P)
  · intro e v
    change (mk' c.typing (P + R)).inc e v =
      (mk' c.typing P).inc e v + c.b v e
    rw [inc_add_edges, hi e v]
  · intro p hp
    change p ∈ P + R at hp
    rw [Multiset.mem_add] at hp
    rcases hp with hp | hp
    · exact c.protected_legal p hp
    · exact hl p hp
  · intro e
    change (((P + R) - P).filter fun p => p.1 = e).card = c.rab e
    have he : P + R - P = R := by
      rw [add_comm P R]
      exact add_tsub_cancel_right R P
    rw [he]
    exact hc e
  · exact connected_of_tree_subset h c

#print axioms realizable_of_certificate

theorem realizable_iff_certificate (h : Histogram L) : Realizable L h ↔ HasCertificate L h :=
  ⟨certificate_of_realizable h, realizable_of_certificate h⟩

theorem spectrum_eq_certificates : spectrum L = {h | HasCertificate L h} := by
  ext h; exact realizable_iff_certificate h

#print axioms realizable_iff_certificate
#print axioms spectrum_eq_certificates
end ConnectedSpectra
