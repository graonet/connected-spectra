import ConnectedSpectra.Certificate
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.Asymptotics.Theta

namespace ConnectedSpectra
namespace Chem
open scoped BigOperators

inductive Atom | C | N | O | S | Cl
  deriving DecidableEq, Fintype, Repr

def valence : Atom → ℕ
  | .C => 4 | .N => 3 | .O => 2 | .S => 2 | .Cl => 1

inductive Bond
  | CC | CN | NN | CO | CS | NO | NS | OS | SS | CCl
  | CdC | CdN | NdN | CdO | CdS | NdO | OdS | SdS
  | CtC
  deriving DecidableEq, Fintype, Repr

def bondOrder : Bond → ℕ
  | .CC | .CN | .NN | .CO | .CS | .NO | .NS | .OS | .SS | .CCl => 1
  | .CdC | .CdN | .NdN | .CdO | .CdS | .NdO | .OdS | .SdS => 2
  | .CtC => 3

def bondEnds : Bond → Sym2 Atom
  | .CC => s(.C, .C) | .CN => s(.C, .N) | .NN => s(.N, .N)
  | .CO => s(.C, .O) | .CS => s(.C, .S) | .NO => s(.N, .O)
  | .NS => s(.N, .S) | .OS => s(.O, .S) | .SS => s(.S, .S)
  | .CCl => s(.C, .Cl)
  | .CdC => s(.C, .C) | .CdN => s(.C, .N) | .NdN => s(.N, .N)
  | .CdO => s(.C, .O) | .CdS => s(.C, .S) | .NdO => s(.N, .O)
  | .OdS => s(.O, .S) | .SdS => s(.S, .S)
  | .CtC => s(.C, .C)

example : Fintype.card Bond = 19 := by decide
example : (Finset.univ.filter fun b => bondOrder b = 1).card = 10 := by decide
example : (Finset.univ.filter fun b => bondOrder b = 2).card = 8 := by decide
example : (Finset.univ.filter fun b => bondOrder b = 3).card = 1 := by decide
theorem bondOrder_pos : ∀ b : Bond, 0 < bondOrder b := by decide

def SaturatesBoth (b : Bond) : Prop := ∀ a ∈ bondEnds b, valence a = bondOrder b
instance : DecidablePred SaturatesBoth := by
  intro b; unfold SaturatesBoth; infer_instance

theorem saturating_both : (Finset.univ.filter SaturatesBoth) = {Bond.OdS, Bond.SdS} := by decide

def allowed : Finset Bond := Finset.univ.filter fun b => ¬ SaturatesBoth b
theorem card_allowed : allowed.card = 17 := by decide

def connector : Atom → Bond
  | .C => .CC | .N => .CN | .O => .CO | .S => .CS | .Cl => .CC

def fragEndpoint : Bond → Atom
  | .CN | .CO | .CS | .CCl | .CdC | .CdN | .CdO | .CdS | .CtC => .C
  | .NN | .NO | .NS | .NdN | .NdO => .N
  | .OS => .O
  | .SS => .S
  | .CC | .OdS | .SdS => .C

def fragments : Finset Bond := allowed.erase Bond.CC
theorem card_fragments : fragments.card = 16 := by decide
theorem fragment_endpoint_ok : ∀ b ∈ fragments, fragEndpoint b ∈ bondEnds b := by decide
theorem connector_endpoints_ok : ∀ b ∈ fragments,
    bondEnds (connector (fragEndpoint b)) = s(Atom.C, fragEndpoint b) := by decide
theorem fragment_valences_ok : ∀ b ∈ fragments,
    bondOrder b + bondOrder (connector (fragEndpoint b)) ≤ valence (fragEndpoint b) ∧
    ∀ a ∈ bondEnds b, bondOrder b ≤ valence a := by decide
theorem chain_carbon_ok : ∀ b ∈ fragments,
    2 + bondOrder (connector (fragEndpoint b)) ≤ valence Atom.C := by decide
theorem connector_allowed : ∀ b ∈ fragments, connector (fragEndpoint b) ∈ allowed := by decide

def unitCC : Bond → ℤ := fun c => if c = Bond.CC then 1 else 0
def g (i : Bond) : Bond → ℤ :=
  fun c => (if c = i then 1 else 0) + (if c = connector (fragEndpoint i) then 1 else 0)

def bondRank : Bond → ℕ
  | .CC => 0 | .CN => 1 | .CO => 2 | .CS => 3 | _ => 4

theorem connector_rank_lt : ∀ i ∈ fragments,
    bondRank (connector (fragEndpoint i)) < bondRank i := by decide
theorem connector_ne_fragment : ∀ i ∈ fragments, connector (fragEndpoint i) ≠ i := by decide

def comp (S : ℕ) (k : Bond → ℕ) : Bond → ℤ :=
  fun c => (S : ℤ) * unitCC c +
    ∑ i ∈ fragments, (k i : ℤ) * (g i c - 2 * unitCC c)

set_option maxHeartbeats 4000000 in
theorem generators_independent : ∀ (a : ℤ) (c : Bond → ℤ),
    (∀ i ∉ fragments, c i = 0) →
    (∀ d : Bond, a * unitCC d + ∑ i ∈ fragments, c i * g i d = 0) →
    a = 0 ∧ ∀ i ∈ fragments, c i = 0 := by
  intro a c hs h
  have hCC := h Bond.CC
  have hCN := h Bond.CN
  have hCO := h Bond.CO
  have hCS := h Bond.CS
  have hNN := h Bond.NN
  have hNO := h Bond.NO
  have hNS := h Bond.NS
  have hOS := h Bond.OS
  have hSS := h Bond.SS
  have hCCl := h Bond.CCl
  have hCdC := h Bond.CdC
  have hCdN := h Bond.CdN
  have hNdN := h Bond.NdN
  have hCdO := h Bond.CdO
  have hCdS := h Bond.CdS
  have hNdO := h Bond.NdO
  have hCtC := h Bond.CtC
  have hf : fragments = {Bond.CN, Bond.NN, Bond.CO, Bond.CS,
      Bond.NO, Bond.NS, Bond.OS, Bond.SS, Bond.CCl, Bond.CdC,
      Bond.CdN, Bond.NdN, Bond.CdO, Bond.CdS, Bond.NdO, Bond.CtC} := by decide
  simp [hf, Finset.sum_insert, unitCC, g, connector, fragEndpoint] at hCC hCN hCO hCS hNN hNO hNS hOS hSS hCCl hCdC hCdN hNdN hCdO hCdS hNdO hCtC
  constructor
  · omega
  · intro i hi
    cases i <;> first | (exfalso; exact (by decide : _ ∉ fragments) hi) | omega


theorem comp_injective (S : ℕ) : Set.InjOn (comp S) {k | ∀ i ∉ fragments, k i = 0} := by
  intro k hk l hl he
  let c : Bond → ℤ := fun i => (k i : ℤ) - (l i : ℤ)
  have hc : ∀ i ∉ fragments, c i = 0 := by
    intro i hi
    change (k i : ℤ) - (l i : ℤ) = 0
    rw [hk i hi, hl i hi]
    simp
  have hz : ∀ d : Bond,
      (-2 * (∑ i ∈ fragments, c i)) * unitCC d +
        ∑ i ∈ fragments, c i * g i d = 0 := by
    intro d
    have hd := congrFun he d
    change (S : ℤ) * unitCC d +
      (∑ i ∈ fragments, (k i : ℤ) * (g i d - 2 * unitCC d)) =
      (S : ℤ) * unitCC d +
      (∑ i ∈ fragments, (l i : ℤ) * (g i d - 2 * unitCC d)) at hd
    have hd' : (∑ i ∈ fragments, c i * (g i d - 2 * unitCC d)) = 0 := by
      simp only [c, sub_mul, Finset.sum_sub_distrib]
      omega
    simp only [mul_sub, Finset.sum_sub_distrib] at hd'
    have hf : (∑ i ∈ fragments, c i * (2 * unitCC d)) =
        (∑ i ∈ fragments, c i) * (2 * unitCC d) := by
      rw [Finset.sum_mul]
    rw [hf] at hd'
    calc
      _ = (∑ i ∈ fragments, c i * g i d) -
          (∑ i ∈ fragments, c i) * (2 * unitCC d) := by ring
      _ = 0 := hd'
  have hind := generators_independent _ c hc hz
  funext i
  by_cases hi : i ∈ fragments
  · have hh := hind.2 i hi
    change (k i : ℤ) - (l i : ℤ) = 0 at hh
    omega
  · rw [hk i hi, hl i hi]


noncomputable def chemQ (t : Atom) : Finset (Bond → ℕ) :=
  (Fintype.piFinset fun _ : Bond => Finset.range 5).filter fun q =>
    (∑ b : Bond, bondOrder b * q b ≤ valence t) ∧ ∀ b : Bond, q b ≠ 0 → t ∈ bondEnds b

theorem chemQ_supported (t : Atom) (q : Bond → ℕ) (hq : q ∈ chemQ t) :
    ∀ b : Bond, q b ≠ 0 → t ∈ bondEnds b := by
  unfold chemQ at hq
  exact (Finset.mem_filter.mp hq).2.2

theorem chemQ_valence (t : Atom) (q : Bond → ℕ) (hq : q ∈ chemQ t) :
    ∑ b : Bond, bondOrder b * q b ≤ valence t := by
  unfold chemQ at hq
  exact (Finset.mem_filter.mp hq).2.1

noncomputable def chemLCS : LCS :=
  { T := Atom, E := Bond, ends := bondEnds, Q := chemQ, supported := chemQ_supported }

/-! ### Local saturation: an incident bond exhausts the valence budget. -/

lemma incident_bond_positive {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph chemLCS V) (b : Bond) (v : V) (p : chemLCS.E × Sym2 V)
    (hp : p ∈ G.edges) (hb : p.1 = b) (hv : v ∈ p.2) :
    0 < G.inc b v := by
  classical
  have hm : p ∈ G.edges.filter (fun q => q.1 = b) :=
    Multiset.mem_filter.mpr ⟨hp, hb⟩
  have hs : smult v p.2 ≠ 0 := fun h => (smult_eq_zero_iff v p.2).mp h hv
  have haux : ∀ (M : Multiset (chemLCS.E × Sym2 V)), p ∈ M →
      smult v p.2 ≤ (M.map fun q => smult v q.2).sum := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons q M ih =>
      intro h
      rw [Multiset.mem_cons] at h
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rcases h with h | h
      · subst q
        omega
      · have hh := ih h
        omega
  have hh := haux _ hm
  unfold TGraph.inc
  omega

lemma saturated_profile {t : Atom} {q : Bond → ℕ} (hq : q ∈ chemQ t)
    (b : Bond) (hb : bondOrder b = valence t) (hi : 0 < q b) :
    q b = 1 ∧ ∀ c : Bond, c ≠ b → q c = 0 := by
  classical
  have hbudget := chemQ_valence t q hq
  have hpos := bondOrder_pos b
  have hsingle : bondOrder b * q b ≤ ∑ c : Bond, bondOrder c * q c :=
    Finset.single_le_sum (fun c _ => Nat.zero_le (bondOrder c * q c)) (Finset.mem_univ b)
  have hone : q b = 1 := by
    by_contra hn
    have htwo : 2 ≤ q b := by omega
    have hh := Nat.mul_le_mul_left (bondOrder b) htwo
    omega
  refine ⟨hone, ?_⟩
  intro c hc
  have hsplit : (∑ d ∈ (Finset.univ : Finset Bond).erase b, bondOrder d * q d) +
      bondOrder b * q b = ∑ d : Bond, bondOrder d * q d :=
    Finset.sum_erase_add _ _ (Finset.mem_univ b)
  have hmem : c ∈ (Finset.univ : Finset Bond).erase b := by simp [hc]
  have hle : bondOrder c * q c ≤
      ∑ d ∈ (Finset.univ : Finset Bond).erase b, bondOrder d * q d :=
    Finset.single_le_sum (fun d _ => Nat.zero_le (bondOrder d * q d)) hmem
  have hz : bondOrder c * q c = 0 := by
    rw [hone, mul_one] at hsplit
    omega
  exact (mul_eq_zero.mp hz).resolve_left (Nat.ne_of_gt (bondOrder_pos c))

#print axioms incident_bond_positive
#print axioms saturated_profile

/-! ### A saturated endpoint has a unique incident edge. -/

lemma incident_unique_of_saturation {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph chemLCS V) (v : V) (p : chemLCS.E × Sym2 V)
    (hp : p ∈ G.edges) (hv : v ∈ p.2)
    (hq : G.profile v ∈ chemQ (G.typing v))
    (hs : bondOrder p.1 = valence (G.typing v)) :
    ∀ r ∈ G.edges, v ∈ r.2 → r = p := by
  classical
  have hsat := saturated_profile hq p.1 hs
    (incident_bond_positive G p.1 v p hp rfl hv)
  intro r hr hvr
  have hcolor : r.1 = p.1 := by
    by_contra hn
    have hpos := incident_bond_positive G r.1 v r hr rfl hvr
    have hz := hsat.2 r.1 hn
    change G.inc r.1 v = 0 at hz
    omega
  by_contra hne
  have htwo : ∀ M : Multiset (chemLCS.E × Sym2 V),
      p ∈ M → r ∈ M → 2 ≤ (M.map fun q => smult v q.2).sum := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih =>
      intro hpm hrm
      rw [Multiset.mem_cons] at hpm hrm
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have hp0 : 0 < smult v p.2 := Nat.pos_of_ne_zero
        (fun h => (smult_eq_zero_iff v p.2).mp h hv)
      have hr0 : 0 < smult v r.2 := Nat.pos_of_ne_zero
        (fun h => (smult_eq_zero_iff v r.2).mp h hvr)
      have hsingle : ∀ (z : chemLCS.E × Sym2 V) (N : Multiset (chemLCS.E × Sym2 V)),
          z ∈ N → smult v z.2 ≤ (N.map fun q => smult v q.2).sum := by
        intro z N
        induction N using Multiset.induction_on with
        | empty => simp
        | cons d N ihN =>
          intro hz
          rw [Multiset.mem_cons] at hz
          simp only [Multiset.map_cons, Multiset.sum_cons]
          rcases hz with hz | hz
          · subst d; omega
          · have hh := ihN hz; omega
      rcases hpm with hpa | hpm <;> rcases hrm with hra | hrm
      · exact False.elim (hne (hra.trans hpa.symm))
      · subst a
        have hh := hsingle r M hrm
        omega
      · subst a
        have hh := hsingle p M hpm
        omega
      · have hh := ih hpm hrm
        omega
  have hpF : p ∈ G.edges.filter (fun q => q.1 = p.1) :=
    Multiset.mem_filter.mpr ⟨hp, rfl⟩
  have hrF : r ∈ G.edges.filter (fun q => q.1 = p.1) :=
    Multiset.mem_filter.mpr ⟨hr, hcolor⟩
  have hh := htwo _ hpF hrF
  change 2 ≤ G.inc p.1 v at hh
  have hone := hsat.1
  change G.inc p.1 v = 1 at hone
  omega

#print axioms incident_unique_of_saturation

/-! ### Global exclusion of doubly saturated bonds. -/

lemma saturated_edge_unique {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph chemLCS V) (ha : G.Admissible) (hc : G.Connected)
    (p : chemLCS.E × Sym2 V) (hp : p ∈ G.edges)
    (hs : SaturatesBoth p.1) : G.edges.card = 1 := by
  classical
  obtain ⟨b, q⟩ := p
  induction q using Sym2.ind with
  | h u v =>
    have hl := ha.2.2.1 (b, s(u,v)) hp
    change Sym2.map G.typing s(u,v) = bondEnds b at hl
    have hu : G.typing u ∈ bondEnds b := by
      rw [← hl]
      simp [Sym2.mem_iff]
    have hv : G.typing v ∈ bondEnds b := by
      rw [← hl]
      simp [Sym2.mem_iff]
    have hU := incident_unique_of_saturation G u (b,s(u,v)) hp
      (by simp [Sym2.mem_iff]) (ha.2.2.2 u) (hs _ hu).symm
    have hV := incident_unique_of_saturation G v (b,s(u,v)) hp
      (by simp [Sym2.mem_iff]) (ha.2.2.2 v) (hs _ hv).symm
    let H := underlying G.typing G.edges
    have hconn : H.Connected := by
      unfold TGraph.Connected at hc
      convert hc using 1
      ext a c
      exact underlying_adj_iff G a c
    have hclosed : ∀ a c, H.Adj a c → (a = u ∨ a = v) → c = u ∨ c = v := by
      intro a c hac ha'
      have hh : G.Adj a c := (underlying_adj_iff G a c).mp hac
      obtain ⟨_, r, hr, he⟩ := hh
      have ham : a ∈ r.2 := by rw [he]; simp [Sym2.mem_iff]
      have hrp : r = (b,s(u,v)) := by
        rcases ha' with rfl | rfl
        · exact hU r hr ham
        · exact hV r hr ham
      have hcm : c ∈ r.2 := by rw [he]; simp [Sym2.mem_iff]
      rw [hrp] at hcm
      simpa [Sym2.mem_iff] using hcm
    have hw : ∀ {a c : V}, H.Walk a c → (a = u ∨ a = v) → c = u ∨ c = v := by
      intro a c w
      induction w with
      | nil => exact fun h => h
      | cons h w ih => exact fun ha' => ih (hclosed _ _ h ha')
    have hall : ∀ c : V, c = u ∨ c = v := by
      intro c
      obtain ⟨w⟩ := hconn u c
      exact hw w (Or.inl rfl)
    have heq : ∀ r ∈ G.edges, r = (b,s(u,v)) := by
      intro r hr
      obtain ⟨d, z⟩ := r
      induction z using Sym2.ind with
      | h a c =>
        rcases hall a with rfl | rfl
        · exact hU _ hr (by simp [Sym2.mem_iff])
        · exact hV _ hr (by simp [Sym2.mem_iff])
    have hnodup := ha.2.1.1
    have hcard : ∀ M : Multiset (chemLCS.E × Sym2 V),
        (M.map Prod.snd).Nodup → (∀ r ∈ M, r = (b,s(u,v))) → M.card ≤ 1 := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | cons r M ih =>
        intro hn hm
        have hr := hm r (by simp)
        subst r
        rw [Multiset.map_cons, Multiset.nodup_cons] at hn
        have hz : M = 0 := by
          by_contra hne
          obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
          have hre := hm r (by simp [hr])
          subst r
          exact hn.1 (Multiset.mem_map.mpr ⟨_, hr, rfl⟩)
        simp [hz]
    have hle := hcard G.edges hnodup heq
    have hpos : 0 < G.edges.card := by
      apply Multiset.card_pos.mpr
      intro hz
      simpa [hz] using hp
    omega

#print axioms saturated_edge_unique

noncomputable def composition {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph chemLCS V) : Bond → ℕ := fun b => (G.edges.filter fun p => p.1 = b).card

def realizableCompositions (S : ℕ) : Set (Bond → ℕ) :=
  {α | ∃ (n : ℕ) (G : TGraph chemLCS (Fin n)),
    G.Admissible ∧ G.Connected ∧ composition G = α ∧ (∑ b : Bond, α b) = S}

/-- The sum of the color counts is the number of edges. -/
lemma composition_sum {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph chemLCS V) : (∑ b : Bond, composition G b) = G.edges.card := by
  classical
  unfold composition
  let M := G.edges
  change (∑ b : Bond, (M.filter fun p => p.1 = b).card) = M.card
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    have he : ∀ b : Bond, ((p ::ₘ M).filter fun r => r.1 = b).card =
        (if p.1 = b then 1 else 0) + (M.filter fun r => r.1 = b).card := by
      intro b
      by_cases hb : p.1 = b <;> simp [hb, Nat.add_comm]
    simp only [he, Finset.sum_add_distrib, ih, Multiset.card_cons]
    simp [eq_comm, Nat.add_comm]
    symm
    apply Finset.card_eq_one.mpr
    refine ⟨p.1, ?_⟩
    ext x
    simp

/-- All realizable compositions of size at least two are supported on allowed bonds. -/
lemma realizable_supported (S : ℕ) (hS : 2 ≤ S) (α : Bond → ℕ)
    (hα : α ∈ realizableCompositions S) : ∀ b ∉ allowed, α b = 0 := by
  classical
  obtain ⟨n, G, ha, hc, hcomp, hsum⟩ := hα
  have hcard : G.edges.card = S := by
    rw [← composition_sum G, hcomp, hsum]
  intro b hb
  have hs : SaturatesBoth b := by
    by_contra hn
    exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  rw [← hcomp]
  unfold composition
  apply Multiset.card_eq_zero.mpr
  by_contra hne
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
  have hp' := Multiset.mem_filter.mp hp
  have hs' : SaturatesBoth p.1 := by rw [hp'.2]; exact hs
  have hone := saturated_edge_unique G ha hc p hp'.1 hs'
  omega

#print axioms composition_sum
#print axioms realizable_supported

noncomputable def R (S : ℕ) : ℕ := Set.ncard (realizableCompositions S)
def F (S : ℕ) : ℕ := Nat.choose (S + 18) 18

/-- Encode a supported composition as a multiset of allowed bonds. -/
noncomputable def allowedMultiset (α : Bond → ℕ) : Multiset {b // b ∈ allowed} :=
  ∑ b : {b // b ∈ allowed}, Multiset.replicate (α b.val) b

lemma allowedMultiset_card (α : Bond → ℕ) :
    (allowedMultiset α).card = ∑ b : {b // b ∈ allowed}, α b.val := by
  classical
  unfold allowedMultiset
  generalize (Finset.univ : Finset {b // b ∈ allowed}) = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.card_add, ih]
    simp

lemma allowedMultiset_count (α : Bond → ℕ) (b : {b // b ∈ allowed}) :
    (allowedMultiset α).count b = α b.val := by
  classical
  unfold allowedMultiset
  have hadd : ∀ t : Finset {b // b ∈ allowed},
      (∑ c ∈ t, Multiset.replicate (α c.val) c).count b =
        ∑ c ∈ t, (Multiset.replicate (α c.val) c).count b := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]
  rw [hadd]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    simp [Multiset.count_replicate, hc, Ne.symm hc]
  · simp

lemma allowed_sum (α : Bond → ℕ) (hα : ∀ b ∉ allowed, α b = 0) :
    (∑ b : {b // b ∈ allowed}, α b.val) = ∑ b : Bond, α b := by
  classical
  calc
    _ = ∑ b ∈ allowed, α b := by
      exact Finset.sum_attach allowed α
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ allowed)
      intro b _ hb
      exact hα b hb

/-- The multiset encoding is injective on realizable compositions. -/
noncomputable def compositionSym (S : ℕ) (hS : 2 ≤ S)
    (α : realizableCompositions S) : Sym {b // b ∈ allowed} S := by
  refine ⟨allowedMultiset α.val, ?_⟩
  rw [allowedMultiset_card, allowed_sum α.val (realizable_supported S hS α.val α.property)]
  obtain ⟨_, _, _, _, _, hs⟩ := α.property
  exact hs

lemma compositionSym_injective (S : ℕ) (hS : 2 ≤ S) :
    Function.Injective (compositionSym S hS) := by
  classical
  intro α β h
  apply Subtype.ext
  funext b
  by_cases hb : b ∈ allowed
  · have hm : allowedMultiset α.val = allowedMultiset β.val := congrArg Subtype.val h
    have hc := congrArg (fun m : Multiset {b // b ∈ allowed} => m.count ⟨b, hb⟩) hm
    simpa only [allowedMultiset_count] using hc
  · rw [realizable_supported S hS α.val α.property b hb,
        realizable_supported S hS β.val β.property b hb]

set_option maxHeartbeats 4000000 in
theorem R_upper (S : ℕ) (hS : 2 ≤ S) : R S ≤ Nat.choose (S + 16) 16 := by
  classical
  letI : Finite (realizableCompositions S) :=
    Finite.of_injective _ (compositionSym_injective S hS)
  letI := Fintype.ofFinite (realizableCompositions S)
  have hc := Fintype.card_le_of_injective _ (compositionSym_injective S hS)
  have ha : Fintype.card {b // b ∈ allowed} = 17 := by
    rw [Fintype.card_coe, card_allowed]
  have hs : Fintype.card (Sym {b // b ∈ allowed} S) = Nat.choose (S + 16) 16 := by
    rw [Sym.card_sym_eq_choose, ha]
    have hn : 17 + S - 1 = S + 16 := by omega
    rw [hn]
    exact Nat.choose_symm_of_eq_add (by rfl : S + 16 = S + 16)
  rw [hs] at hc
  unfold R
  rw [Set.ncard_eq_toFinset_card']
  simpa using hc

#print axioms R_upper

/-! ### Explicit chain-and-fragment construction. -/

def fragOther : Bond → Atom
  | .CC | .CdC | .CtC => .C
  | .CN | .CdN | .NN | .NdN => .N
  | .CO | .CdO | .NO | .NdO => .O
  | .CS | .CdS | .NS | .OS | .SS | .OdS | .SdS => .S
  | .CCl => .Cl

theorem fragment_ends : ∀ b ∈ fragments,
    bondEnds b = s(fragEndpoint b, fragOther b) := by decide

theorem fragment_other_valence : ∀ b ∈ fragments,
    bondOrder b ≤ valence (fragOther b) := by decide

theorem connector_order_one : ∀ b ∈ fragments,
    bondOrder (connector (fragEndpoint b)) = 1 := by decide

abbrev ChainVertex (L K : ℕ) := Fin L ⊕ (Fin K ⊕ Fin K)

def chainTyping {L K : ℕ} (f : Fin K → {b // b ∈ fragments}) :
    ChainVertex L K → Atom
  | .inl _ => .C
  | .inr (.inl j) => fragEndpoint (f j).val
  | .inr (.inr j) => fragOther (f j).val

def chainEdge {L K : ℕ} (j : Fin (L - 1)) : Bond × Sym2 (ChainVertex L K) :=
  (.CC, s(Sum.inl ⟨j.val, by omega⟩, Sum.inl ⟨j.val + 1, by omega⟩))

def fragmentEdge {L K : ℕ} (f : Fin K → {b // b ∈ fragments})
    (j : Fin K) : Bond × Sym2 (ChainVertex L K) :=
  ((f j).val, s(Sum.inr (Sum.inl j), Sum.inr (Sum.inr j)))

def attachmentEdge {L K : ℕ} (f : Fin K → {b // b ∈ fragments})
    (h : K ≤ L) (j : Fin K) : Bond × Sym2 (ChainVertex L K) :=
  (connector (fragEndpoint (f j).val),
    s(Sum.inl ⟨j.val, lt_of_lt_of_le j.isLt h⟩, Sum.inr (Sum.inl j)))

noncomputable def chainGraph {L K : ℕ} (f : Fin K → {b // b ∈ fragments})
    (h : K ≤ L) : TGraph chemLCS (ChainVertex L K) where
  typing := chainTyping f
  edges := (∑ j : Fin (L - 1), {chainEdge (K := K) j}) +
    (∑ j : Fin K, {fragmentEdge (L := L) f j}) +
    (∑ j : Fin K, {attachmentEdge f h j})

private lemma singleton_sum_card {I A : Type*} [Fintype I] (f : I → A) :
    (∑ i : I, ({f i} : Multiset A)).card = Fintype.card I := by
  classical
  have h : ∀ t : Finset I, (∑ i ∈ t, ({f i} : Multiset A)).card = t.card := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.card_insert_of_not_mem ha]
      simp [Nat.add_comm]
  simpa using h Finset.univ

lemma chainGraph_card {L K : ℕ} (f : Fin K → {b // b ∈ fragments})
    (h : K ≤ L) : (chainGraph f h).edges.card = L - 1 + K + K := by
  classical
  unfold chainGraph
  simp only [Multiset.card_add, singleton_sum_card, Fintype.card_fin]

lemma chain_budget (S K : ℕ) (hS : 2 ≤ S) (hK : K ≤ (S + 1) / 3) :
    0 < S + 1 - 2 * K ∧ K ≤ S + 1 - 2 * K ∧
      (S + 1 - 2 * K) - 1 + K + K = S := by omega

#print axioms fragment_ends
#print axioms fragment_other_valence
#print axioms chainGraph_card
#print axioms chain_budget

/-! ### Edge membership and legality of the explicit construction. -/

private lemma mem_singleton_sum {I A : Type*} [Fintype I] (f : I → A) (a : A) :
    a ∈ (∑ i : I, ({f i} : Multiset A)) ↔ ∃ i, f i = a := by
  classical
  have h : ∀ t : Finset I,
      a ∈ (∑ i ∈ t, ({f i} : Multiset A)) ↔ ∃ i ∈ t, f i = a := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Multiset.mem_add, ih]
      constructor
      · rintro (ha | ⟨j, hj, ha⟩)
        · exact ⟨i, Finset.mem_insert_self i t, (Multiset.mem_singleton.mp ha).symm⟩
        · exact ⟨j, Finset.mem_insert_of_mem hj, ha⟩
      · rintro ⟨j, hj, ha⟩
        rcases Finset.mem_insert.mp hj with hji | hjt
        · subst j
          exact Or.inl (Multiset.mem_singleton.mpr ha.symm)
        · exact Or.inr ⟨j, hjt, ha⟩
  simpa using h Finset.univ

lemma chainGraph_mem {L K : ℕ} (f : Fin K → {b // b ∈ fragments})
    (h : K ≤ L) (p : Bond × Sym2 (ChainVertex L K)) :
    p ∈ (chainGraph f h).edges ↔
      (∃ j : Fin (L - 1), chainEdge (K := K) j = p) ∨
      (∃ j : Fin K, fragmentEdge (L := L) f j = p) ∨
      (∃ j : Fin K, attachmentEdge f h j = p) := by
  classical
  unfold chainGraph
  simp only [Multiset.mem_add, mem_singleton_sum, or_assoc]

lemma chainGraph_legal {L K : ℕ} (f : Fin K → {b // b ∈ fragments})
    (h : K ≤ L) : ∀ p ∈ (chainGraph f h).edges, (chainGraph f h).LegalEdge p := by
  intro p hp
  rcases (chainGraph_mem f h p).mp hp with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · change Sym2.map (chainTyping f) (chainEdge (K := K) j).2 = bondEnds Bond.CC
    rfl
  · change s(fragEndpoint (f j).val, fragOther (f j).val) = bondEnds (f j).val
    exact (fragment_ends _ (f j).property).symm
  · change s(Atom.C, fragEndpoint (f j).val) = bondEnds (connector (fragEndpoint (f j).val))
    exact (connector_endpoints_ok _ (f j).property).symm

lemma chainGraph_no_loops {L K : ℕ} (f : Fin K → {b // b ∈ fragments})
    (h : K ≤ L) : ∀ p ∈ (chainGraph f h).edges, ¬ p.2.IsDiag := by
  intro p hp
  rcases (chainGraph_mem f h p).mp hp with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [chainEdge, Fin.ext_iff]
  · simp [fragmentEdge]
  · simp [attachmentEdge]

#print axioms chainGraph_mem
#print axioms chainGraph_legal
#print axioms chainGraph_no_loops

/-! ### Simplicity and connectivity of the explicit construction. -/

private lemma nodup_singleton_sum {I A : Type*} [Fintype I]
    (f : I → A) (hf : Function.Injective f) :
    (∑ i : I, ({f i} : Multiset A)).Nodup := by
  classical
  have aux : ∀ t : Finset I,
      (∑ i ∈ t, ({f i} : Multiset A)).Nodup := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Multiset.nodup_add]
      refine ⟨by simp, ih, ?_⟩
      rw [Multiset.disjoint_left]
      intro a ha hb
      have he : a = f i := Multiset.mem_singleton.mp ha
      subst a
      have hm : ∀ u : Finset I, f i ∈ (∑ j ∈ u, ({f j} : Multiset A)) → i ∈ u := by
        intro u
        induction u using Finset.induction_on with
        | empty => simp
        | @insert j u hj ih' =>
          rw [Finset.sum_insert hj, Multiset.mem_add]
          rintro (he | he)
          · exact Finset.mem_insert.mpr (Or.inl (hf (Multiset.mem_singleton.mp he)))
          · exact Finset.mem_insert_of_mem (ih' he)
      exact hi (hm t hb)
  exact aux Finset.univ

private lemma map_singleton_sum {I A B : Type*} [Fintype I]
    (f : I → A) (g : A → B) :
    (∑ i : I, ({f i} : Multiset A)).map g = ∑ i : I, ({g (f i)} : Multiset B) := by
  classical
  have aux : ∀ t : Finset I,
      (∑ i ∈ t, ({f i} : Multiset A)).map g = ∑ i ∈ t, ({g (f i)} : Multiset B) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => simp only [Finset.sum_insert hi, Multiset.map_add, ih, Multiset.map_singleton]
  exact aux Finset.univ

lemma chainGraph_simple {L K : ℕ} (f : Fin K → {b // b ∈ fragments})
    (h : K ≤ L) : (chainGraph f h).IsSimple := by
  classical
  refine ⟨?_, chainGraph_no_loops f h⟩
  let a := fun j : Fin (L - 1) => (chainEdge (K := K) j).2
  let b := fun j : Fin K => (fragmentEdge (L := L) f j).2
  let c := fun j : Fin K => (attachmentEdge f h j).2
  have ha : Function.Injective a := by
    intro i j he
    simp only [a, chainEdge, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff] at he
    apply Fin.ext
    omega
  have hb : Function.Injective b := by
    intro i j he
    simpa [b, fragmentEdge, Sym2.eq_iff] using he
  have hc : Function.Injective c := by
    intro i j he
    simp [c, attachmentEdge, Sym2.eq_iff] at he
    exact he.2
  have hab : ∀ i j, a i ≠ b j := by
    intro i j
    simp [a, b, chainEdge, fragmentEdge, Sym2.eq_iff]
  have hac : ∀ i j, a i ≠ c j := by
    intro i j
    simp [a, c, chainEdge, attachmentEdge, Sym2.eq_iff]
  have hbc : ∀ i j, b i ≠ c j := by
    intro i j
    simp [b, c, fragmentEdge, attachmentEdge, Sym2.eq_iff]
  change ((chainGraph f h).edges.map Prod.snd).Nodup
  unfold chainGraph
  simp only [Multiset.map_add, map_singleton_sum]
  change ((∑ i, ({a i} : Multiset _)) + (∑ i, ({b i} : Multiset _)) +
    (∑ i, ({c i} : Multiset _))).Nodup
  rw [Multiset.nodup_add, Multiset.nodup_add]
  refine ⟨⟨nodup_singleton_sum a ha, nodup_singleton_sum b hb, ?_⟩,
    nodup_singleton_sum c hc, ?_⟩
  · rw [Multiset.disjoint_left]
    intro x hx hy
    obtain ⟨i, hi⟩ := (mem_singleton_sum a x).mp hx
    obtain ⟨j, hj⟩ := (mem_singleton_sum b x).mp hy
    exact hab i j (hi.trans hj.symm)
  · rw [Multiset.disjoint_left]
    intro x hx hy
    obtain ⟨j, hj⟩ := (mem_singleton_sum c x).mp hy
    rcases Multiset.mem_add.mp hx with hx | hx
    · obtain ⟨i, hi⟩ := (mem_singleton_sum a x).mp hx
      exact hac i j (hi.trans hj.symm)
    · obtain ⟨i, hi⟩ := (mem_singleton_sum b x).mp hx
      exact hbc i j (hi.trans hj.symm)

lemma chainGraph_connected {L K : ℕ} (f : Fin K → {b // b ∈ fragments})
    (h : K ≤ L) (hL : 0 < L) : (chainGraph f h).Connected := by
  classical
  let G := chainGraph f h
  let H := underlying G.typing G.edges
  let root : ChainVertex L K := Sum.inl ⟨0, hL⟩
  letI : Nonempty (ChainVertex L K) := ⟨root⟩
  have step : ∀ u v : ChainVertex L K, u ≠ v →
      (∃ p ∈ G.edges, p.2 = s(u,v)) → H.Reachable u v := by
    intro u v huv hp
    have hadj : H.Adj u v := (underlying_adj_iff G u v).mpr ⟨huv, hp⟩
    exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
  have spine : ∀ n : ℕ, ∀ hn : n < L,
      H.Reachable root (Sum.inl ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => intro hn; exact ⟨SimpleGraph.Walk.nil⟩
    | succ n ih =>
      intro hn
      have hn' : n < L := by omega
      let j : Fin (L - 1) := ⟨n, by omega⟩
      apply (ih hn').trans
      apply step
      · simp [Fin.ext_iff]
      · refine ⟨chainEdge (K := K) j, ?_, rfl⟩
        exact (chainGraph_mem f h _).mpr (Or.inl ⟨j, rfl⟩)
  have anchor : ∀ j : Fin K, H.Reachable root (Sum.inr (Sum.inl j)) := by
    intro j
    apply (spine j.val (lt_of_lt_of_le j.isLt h)).trans
    apply step
    · simp
    · exact ⟨attachmentEdge f h j, (chainGraph_mem f h _).mpr (Or.inr (Or.inr ⟨j, rfl⟩)), rfl⟩
  have all : ∀ v : ChainVertex L K, H.Reachable root v := by
    intro v
    rcases v with i | (j | j)
    · exact spine i.val i.isLt
    · exact anchor j
    · apply (anchor j).trans
      apply step
      · simp
      · exact ⟨fragmentEdge (L := L) f j, (chainGraph_mem f h _).mpr (Or.inr (Or.inl ⟨j, rfl⟩)), rfl⟩
  have hconn : H.Connected := by
    refine SimpleGraph.Connected.mk ?_
    intro u v
    exact (all u).symm.trans (all v)
  change G.Connected
  unfold TGraph.Connected
  convert hconn using 1
  ext u v
  exact (underlying_adj_iff G u v).symm

#print axioms chainGraph_simple
#print axioms chainGraph_connected

/-! ### Incidence formulas for the explicit construction. -/

private lemma sum_map_singleton_sum {I A : Type*} [Fintype I]
    (f : I → A) (w : A → ℕ) :
    ((∑ i : I, ({f i} : Multiset A)).map w).sum = ∑ i : I, w (f i) := by
  classical
  have aux : ∀ t : Finset I,
      ((∑ i ∈ t, ({f i} : Multiset A)).map w).sum = ∑ i ∈ t, w (f i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.map_add,
        Multiset.sum_add, ih]
      simp
  exact aux Finset.univ

lemma chainGraph_inc {L K : ℕ} (f : Fin K → {b // b ∈ fragments})
    (h : K ≤ L) (e : Bond) (v : ChainVertex L K) :
    (chainGraph f h).inc e v =
      (∑ j : Fin (L - 1), TGraph.edgeContribution (L := chemLCS) e v (chainEdge (K := K) j)) +
      (∑ j : Fin K, TGraph.edgeContribution (L := chemLCS) e v (fragmentEdge (L := L) f j)) +
      (∑ j : Fin K, TGraph.edgeContribution (L := chemLCS) e v (attachmentEdge f h j)) := by
  classical
  rw [TGraph.inc_as_sum]
  unfold chainGraph
  simp only [Multiset.map_add, Multiset.sum_add, sum_map_singleton_sum]

private lemma weighted_contribution {V : Type*} [DecidableEq V] [Fintype V]
    (v : V) (p : Bond × Sym2 V) :
    (∑ e : Bond, bondOrder e * TGraph.edgeContribution (L := chemLCS) e v p) =
      bondOrder p.1 * smult v p.2 := by
  classical
  rw [Finset.sum_eq_single p.1]
  · simp [TGraph.edgeContribution]
  · intro e _ he
    simp [TGraph.edgeContribution, Ne.symm he]
  · simp

lemma chainGraph_weighted {L K : ℕ} (f : Fin K → {b // b ∈ fragments})
    (h : K ≤ L) (v : ChainVertex L K) :
    (∑ e : Bond, bondOrder e * (chainGraph f h).inc e v) =
      (∑ j : Fin (L - 1), bondOrder (chainEdge (K := K) j).1 * smult v (chainEdge (K := K) j).2) +
      (∑ j : Fin K, bondOrder (fragmentEdge (L := L) f j).1 * smult v (fragmentEdge (L := L) f j).2) +
      (∑ j : Fin K, bondOrder (attachmentEdge f h j).1 * smult v (attachmentEdge f h j).2) := by
  classical
  simp only [chainGraph_inc, Nat.mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset Bond)),
      Finset.sum_comm (s := (Finset.univ : Finset Bond)),
      Finset.sum_comm (s := (Finset.univ : Finset Bond))]
  simp only [weighted_contribution]

#print axioms chainGraph_inc
#print axioms chainGraph_weighted

/-! ### Valence bounds for the explicit construction. -/

private lemma sum_indicator_le_one {I : Type*} [Fintype I]
    (P : I → Prop) [DecidablePred P]
    (hu : ∀ i j, P i → P j → i = j) :
    (∑ i : I, if P i then (1 : ℕ) else 0) ≤ 1 := by
  classical
  by_cases hex : ∃ i, P i
  · obtain ⟨i, hi⟩ := hex
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      exact if_neg (fun hp => hj (hu j i hp hi))
    · simp
  · have hz : ∀ i, ¬ P i := fun i hi => hex ⟨i, hi⟩
    simp [hz]

lemma chainGraph_valence {L K : ℕ} (f : Fin K → {b // b ∈ fragments})
    (h : K ≤ L) (v : ChainVertex L K) :
    (∑ e : Bond, bondOrder e * (chainGraph f h).inc e v) ≤
      valence (chainTyping f v) := by
  classical
  rw [chainGraph_weighted]
  rcases v with i | (i | i)
  · have hleft := sum_indicator_le_one
      (fun j : Fin (L - 1) => j.val = i.val)
      (fun j k hj hk => Fin.ext (hj.trans hk.symm))
    have hright := sum_indicator_le_one
      (fun j : Fin (L - 1) => j.val + 1 = i.val)
      (fun j k hj hk => Fin.ext (by omega))
    have hatt := sum_indicator_le_one
      (fun j : Fin K => j.val = i.val)
      (fun j k hj hk => Fin.ext (hj.trans hk.symm))
    have ho : ∀ j : Fin K, bondOrder (connector (fragEndpoint (f j).val)) = 1 :=
      fun j => connector_order_one _ (f j).property
    simp only [chainEdge, fragmentEdge, attachmentEdge, smult_mk,
      Sum.inl.injEq, Sum.inr.injEq, Sum.inr_ne_inl, Sum.inl_ne_inr,
      Fin.ext_iff, if_false, add_zero, zero_add, mul_zero, ho,
      one_mul, Finset.sum_const_zero, Finset.sum_add_distrib, chainTyping]
    change _ ≤ 4
    change (∑ j : Fin (L - 1), if j.val = i.val then 1 else 0) ≤ 1 at hleft
    change (∑ j : Fin (L - 1), if j.val + 1 = i.val then 1 else 0) ≤ 1 at hright
    change (∑ j : Fin K, if j.val = i.val then 1 else 0) ≤ 1 at hatt
    simp only [bondOrder, one_mul, Finset.sum_add_distrib]
    omega
  · have hf : (∑ j : Fin K, bondOrder (f j).val * (if j = i then 1 else 0)) =
        bondOrder (f i).val := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    have ha : (∑ j : Fin K, bondOrder (connector (fragEndpoint (f j).val)) *
        (if j = i then 1 else 0)) = bondOrder (connector (fragEndpoint (f i).val)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    simp only [chainEdge, fragmentEdge, attachmentEdge, smult_mk,
      Sum.inl.injEq, Sum.inr.injEq, Sum.inr_ne_inl, Sum.inl_ne_inr,
      if_false, add_zero, zero_add, mul_zero, Finset.sum_const_zero, chainTyping]
    rw [hf, ha]
    exact (fragment_valences_ok _ (f i).property).1
  · have hf : (∑ j : Fin K, bondOrder (f j).val * (if j = i then 1 else 0)) =
        bondOrder (f i).val := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    simp only [chainEdge, fragmentEdge, attachmentEdge, smult_mk,
      Sum.inl.injEq, Sum.inr.injEq, Sum.inr_ne_inl, Sum.inl_ne_inr,
      if_false, add_zero, zero_add, mul_zero, Finset.sum_const_zero, chainTyping]
    rw [hf]
    exact fragment_other_valence _ (f i).property

#print axioms chainGraph_valence

/-! ### Admissibility and exact color counts. -/

private lemma mem_chemQ_of_bounds (t : Atom) (q : Bond → ℕ)
    (hv : ∑ b : Bond, bondOrder b * q b ≤ valence t)
    (hs : ∀ b : Bond, q b ≠ 0 → t ∈ bondEnds b) : q ∈ chemQ t := by
  classical
  unfold chemQ
  apply Finset.mem_filter.mpr
  refine ⟨?_, hv, hs⟩
  apply Fintype.mem_piFinset.mpr
  intro e
  apply Finset.mem_range.mpr
  have hb : bondOrder e * q e ≤ ∑ b : Bond, bondOrder b * q b :=
    Finset.single_le_sum (fun b _ => Nat.zero_le (bondOrder b * q b)) (Finset.mem_univ e)
  have hp := bondOrder_pos e
  have hm := Nat.mul_le_mul_right (q e) hp
  have ht : valence t ≤ 4 := by cases t <;> decide
  simp only [one_mul] at hm
  omega

set_option maxHeartbeats 4000000 in
lemma chainGraph_admissible {L K : ℕ} (f : Fin K → {b // b ∈ fragments})
    (h : K ≤ L) (hL : 0 < L) : (chainGraph f h).Admissible := by
  classical
  refine ⟨⟨Sum.inl ⟨0, hL⟩⟩, chainGraph_simple f h, chainGraph_legal f h, ?_⟩
  intro v
  change (fun e : Bond => (chainGraph f h).inc e v) ∈ chemQ (chainTyping f v)
  apply mem_chemQ_of_bounds
  · exact chainGraph_valence f h v
  · intro e he
    exact legal_inc_supported (chainGraph f h) (chainGraph_legal f h) v e he

private lemma filter_singleton_sum_card {I A : Type*} [Fintype I]
    (f : I → A) (P : A → Prop) [DecidablePred P] :
    ((∑ i : I, ({f i} : Multiset A)).filter P).card =
      ∑ i : I, if P (f i) then 1 else 0 := by
  classical
  have aux : ∀ t : Finset I,
      ((∑ i ∈ t, ({f i} : Multiset A)).filter P).card =
        ∑ i ∈ t, if P (f i) then 1 else 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.filter_add,
        Multiset.card_add, ih]
      change (Multiset.filter P (f i ::ₘ 0)).card +
          (∑ j ∈ t, if P (f j) then 1 else 0) =
        (if P (f i) then 1 else 0) + (∑ j ∈ t, if P (f j) then 1 else 0)
      have hf : (Multiset.filter P (f i ::ₘ 0)).card =
          (if P (f i) then 1 else 0) := by
        rw [Multiset.filter_cons]
        by_cases hp : P (f i) <;> simp only [hp, if_true, if_false,
          Multiset.filter_zero, Multiset.card_cons, Multiset.card_zero,
          Multiset.card_add, Multiset.card_singleton, Nat.add_zero]
      rw [hf]
  exact aux Finset.univ

lemma chainGraph_composition {L K : ℕ} (f : Fin K → {b // b ∈ fragments})
    (h : K ≤ L) (e : Bond) :
    composition (chainGraph f h) e =
      (if Bond.CC = e then L - 1 else 0) +
      (∑ j : Fin K, if (f j).val = e then 1 else 0) +
      (∑ j : Fin K, if connector (fragEndpoint (f j).val) = e then 1 else 0) := by
  classical
  unfold composition chainGraph
  simp only [Multiset.filter_add, Multiset.card_add, filter_singleton_sum_card,
    chainEdge, fragmentEdge, attachmentEdge]
  by_cases he : Bond.CC = e <;> simp [he]

#print axioms chainGraph_admissible
#print axioms chainGraph_composition

/-! ### Transport along a vertex equivalence. -/

private def relabelEdge {V W : Type*} (e : V ≃ W)
    (p : Bond × Sym2 V) : Bond × Sym2 W :=
  (p.1, Sym2.map e p.2)

private noncomputable def relabelGraph {V W : Type*} (e : V ≃ W)
    (G : TGraph chemLCS V) : TGraph chemLCS W where
  typing := fun w => G.typing (e.symm w)
  edges := G.edges.map (relabelEdge e)

private lemma relabel_pair_injective {V W : Type*} (e : V ≃ W) :
    Function.Injective (Sym2.map (e : V → W)) := by
  intro p q hp
  have hinv : ∀ r : Sym2 V, Sym2.map (e.symm : W → V) (Sym2.map (e : V → W) r) = r := by
    intro r
    induction r using Sym2.ind with
    | _ a b => change s(e.symm (e a), e.symm (e b)) = s(a,b); simp
  rw [← hinv p, ← hinv q, hp]

private lemma relabel_smult {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (v : V) (p : Sym2 V) :
    smult (e v) (Sym2.map (e : V → W) p) = smult v p := by
  induction p using Sym2.ind with
  | _ a b =>
    change smult (e v) s(e a,e b) = smult v s(a,b)
    simp only [smult_mk, e.injective.eq_iff]

private lemma relabel_inc {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] (e : V ≃ W) (G : TGraph chemLCS V)
    (b : Bond) (v : V) : (relabelGraph e G).inc b (e v) = G.inc b v := by
  classical
  rw [TGraph.inc_as_sum, TGraph.inc_as_sum]
  change ((G.edges.map (relabelEdge e)).map (TGraph.edgeContribution (L := chemLCS) b (e v))).sum =
    (G.edges.map (TGraph.edgeContribution (L := chemLCS) b v)).sum
  rw [Multiset.map_map]
  congr 1
  apply congrArg (fun f : Bond × Sym2 V → ℕ => G.edges.map f)
  funext p
  simp only [Function.comp_apply, TGraph.edgeContribution, relabelEdge, relabel_smult]
  by_cases hp : p.1 = b <;> simp only [hp, if_true, if_false]

private lemma relabel_composition {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] (e : V ≃ W) (G : TGraph chemLCS V) :
    composition (relabelGraph e G) = composition G := by
  classical
  funext b
  unfold composition relabelGraph
  change ((G.edges.map (relabelEdge e)).filter (fun p => p.1 = b)).card =
    (G.edges.filter (fun p => p.1 = b)).card
  induction G.edges using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    rw [Multiset.map_cons, Multiset.filter_cons, Multiset.filter_cons]
    have hcolor : (relabelEdge e p).1 = p.1 := rfl
    by_cases hp : p.1 = b <;>
      simp only [hcolor, hp, if_true, if_false, Multiset.card_add,
        Multiset.card_singleton, Multiset.card_zero, ih]

private lemma relabel_admissible {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] (e : V ≃ W) (G : TGraph chemLCS V)
    (ha : G.Admissible) : (relabelGraph e G).Admissible := by
  classical
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨v⟩ := ha.1
    exact ⟨e v⟩
  · change ((G.edges.map (relabelEdge e)).map Prod.snd).Nodup
    rw [Multiset.map_map]
    have he : Prod.snd ∘ relabelEdge e = (Sym2.map (e : V → W)) ∘ Prod.snd := rfl
    rw [he, ← Multiset.map_map]
    exact ha.2.1.1.map (relabel_pair_injective e)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
    exact fun hd => ha.2.1.2 q hq ((Sym2.isDiag_map e.injective).mp hd)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hp
    have hl := ha.2.2.1 q hq
    change Sym2.map (fun w => G.typing (e.symm w)) (Sym2.map (e : V → W) q.2) = bondEnds q.1
    have he : ∀ r : Sym2 V, Sym2.map (fun w => G.typing (e.symm w)) (Sym2.map (e : V → W) r) = Sym2.map G.typing r := by
      intro r
      induction r using Sym2.ind with
      | _ a b => change s(G.typing (e.symm (e a)), G.typing (e.symm (e b))) = s(G.typing a,G.typing b); simp
    rw [he]
    exact hl
  · intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    have hp : (relabelGraph e G).profile (e v) = G.profile v := by
      funext b
      exact relabel_inc e G b v
    rw [hp]
    change G.profile v ∈ chemQ (G.typing (e.symm (e v)))
    rw [e.symm_apply_apply]
    exact ha.2.2.2 v

#print axioms relabel_inc
#print axioms relabel_composition
#print axioms relabel_admissible

private lemma relabel_connected {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype V] [Fintype W] (e : V ≃ W) (G : TGraph chemLCS V)
    (hc : G.Connected) : (relabelGraph e G).Connected := by
  classical
  let H := underlying G.typing G.edges
  let J := relabelGraph e G
  let H' := underlying J.typing J.edges
  have hH : H.Connected := by
    unfold TGraph.Connected at hc
    convert hc using 1
    ext u v
    exact underlying_adj_iff G u v
  have hadj : ∀ u v : V, H.Adj u v → H'.Adj (e u) (e v) := by
    intro u v huv
    obtain ⟨hne, p, hp, he⟩ := (underlying_adj_iff G u v).mp huv
    apply (underlying_adj_iff J (e u) (e v)).mpr
    refine ⟨fun h => hne (e.injective h), relabelEdge e p, ?_, ?_⟩
    · change relabelEdge e p ∈ G.edges.map (relabelEdge e)
      exact Multiset.mem_map.mpr ⟨p, hp, rfl⟩
    · change Sym2.map (e : V → W) p.2 = s(e u,e v)
      rw [he]
      rfl
  have walkMap : ∀ {u v : V}, H.Walk u v → H'.Walk (e u) (e v) := by
    intro u v w
    induction w with
    | nil => exact SimpleGraph.Walk.nil
    | cons h w ih => exact SimpleGraph.Walk.cons (hadj _ _ h) ih
  have hJ : H'.Connected := by
    letI : Nonempty V := hH.nonempty
    letI : Nonempty W := ⟨e (Classical.choice (inferInstance : Nonempty V))⟩
    refine SimpleGraph.Connected.mk ?_
    intro u v
    obtain ⟨w⟩ := hH.preconnected (e.symm u) (e.symm v)
    have hw : H'.Reachable (e (e.symm u)) (e (e.symm v)) := ⟨walkMap w⟩
    simpa only [e.apply_symm_apply] using hw
  change J.Connected
  unfold TGraph.Connected
  convert hJ using 1
  ext u v
  exact (underlying_adj_iff J u v).symm

private lemma chainGraph_realizable {L K S : ℕ}
    (f : Fin K → {b // b ∈ fragments}) (h : K ≤ L) (hL : 0 < L)
    (hS : L - 1 + K + K = S) :
    composition (chainGraph f h) ∈ realizableCompositions S := by
  classical
  let G := chainGraph f h
  let e := Fintype.equivFin (ChainVertex L K)
  let J := relabelGraph e G
  refine ⟨Fintype.card (ChainVertex L K), J, ?_, ?_, ?_, ?_⟩
  · exact relabel_admissible e G (chainGraph_admissible f h hL)
  · exact relabel_connected e G (chainGraph_connected f h hL)
  · exact relabel_composition e G
  · rw [composition_sum, chainGraph_card]
    exact hS

#print axioms relabel_connected
#print axioms chainGraph_realizable

/-! ### Fragment histograms and the algebraic composition. -/

private noncomputable def fragmentHistogram {K : ℕ}
    (f : Fin K → {b // b ∈ fragments}) (b : Bond) : ℕ :=
  ∑ j : Fin K, if (f j).val = b then 1 else 0

private lemma fragmentHistogram_supported {K : ℕ}
    (f : Fin K → {b // b ∈ fragments}) :
    ∀ b ∉ fragments, fragmentHistogram f b = 0 := by
  classical
  intro b hb
  unfold fragmentHistogram
  apply Finset.sum_eq_zero
  intro j _
  have hn : (f j).val ≠ b := fun he => hb (he ▸ (f j).property)
  simp [hn]

private lemma fragmentHistogram_weighted {K : ℕ}
    (f : Fin K → {b // b ∈ fragments}) (w : Bond → ℤ) :
    (∑ b ∈ fragments, (fragmentHistogram f b : ℤ) * w b) =
      ∑ j : Fin K, w (f j).val := by
  classical
  unfold fragmentHistogram
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (f j).val]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · exact fun hn => (hn (f j).property).elim

private lemma fragmentHistogram_total {K : ℕ}
    (f : Fin K → {b // b ∈ fragments}) :
    ∑ b ∈ fragments, fragmentHistogram f b = K := by
  have hw := fragmentHistogram_weighted f (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hw
  exact_mod_cast hw

private lemma chainGraph_comp {L K S : ℕ}
    (f : Fin K → {b // b ∈ fragments}) (h : K ≤ L)
    (hs : L - 1 + K + K = S) :
    (fun b => (composition (chainGraph f h) b : ℤ)) =
      comp S (fragmentHistogram f) := by
  classical
  funext b
  rw [chainGraph_composition]
  unfold comp
  rw [fragmentHistogram_weighted]
  unfold g unitCC
  push_cast
  by_cases hb : b = Bond.CC
  · subst b
    simp only [if_true, mul_one]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hz : (L - 1 : ℕ) + K + K = S := hs
    have hz' : ((L - 1 : ℕ) : ℤ) + (K : ℤ) + (K : ℤ) = S := by exact_mod_cast hz
    simp only [eq_comm (a := Bond.CC)]
    omega
  · simp only [hb, Ne.symm hb, if_false, mul_zero, sub_zero, zero_add,
      Finset.sum_add_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;>
      split <;> simp_all [eq_comm]

#print axioms fragmentHistogram_weighted
#print axioms fragmentHistogram_total
#print axioms chainGraph_comp

/-! ### Extracting fragment multiplicities from a multiset budget. -/

private lemma list_fragment_budget (xs : List {b // b ∈ allowed}) :
    ∃ (K : ℕ) (f : Fin K → {b // b ∈ fragments}), K ≤ xs.length ∧
      ∀ b (hb : b ∈ fragments),
        fragmentHistogram f b = xs.count ⟨b, (Finset.mem_erase.mp hb).2⟩ := by
  classical
  induction xs with
  | nil =>
    refine ⟨0, Fin.elim0, by simp, ?_⟩
    intro b hb
    simp [fragmentHistogram]
  | cons a xs ih =>
    obtain ⟨K, f, hK, hf⟩ := ih
    by_cases ha : a.val ∈ fragments
    · let g : Fin (K + 1) → {b // b ∈ fragments} :=
        Fin.cases ⟨a.val, ha⟩ f
      refine ⟨K + 1, g, by simpa using Nat.succ_le_succ hK, ?_⟩
      intro b hb
      unfold fragmentHistogram
      rw [Fin.sum_univ_succ]
      change (if a.val = b then 1 else 0) + fragmentHistogram f b = _
      rw [hf b hb]
      by_cases he : a.val = b
      · have he' : a = (⟨b, (Finset.mem_erase.mp hb).2⟩ : {b // b ∈ allowed}) :=
          Subtype.ext he
        simp [List.count_cons, he, he', Nat.add_comm]
      · have he' : a ≠ (⟨b, (Finset.mem_erase.mp hb).2⟩ : {b // b ∈ allowed}) :=
          fun h => he (congrArg Subtype.val h)
        simp [List.count_cons, he, he', Ne.symm he']
    · refine ⟨K, f, by simpa using Nat.le_succ_of_le hK, ?_⟩
      intro b hb
      have he : a ≠ (⟨b, (Finset.mem_erase.mp hb).2⟩ : {b // b ∈ allowed}) := by
        intro h
        apply ha
        exact (congrArg Subtype.val h).symm ▸ hb
      rw [hf b hb]
      simp [List.count_cons, he, Ne.symm he]

private lemma multiset_fragment_budget (m : Multiset {b // b ∈ allowed}) :
    ∃ (K : ℕ) (f : Fin K → {b // b ∈ fragments}), K ≤ m.card ∧
      ∀ b (hb : b ∈ fragments),
        fragmentHistogram f b = m.count ⟨b, (Finset.mem_erase.mp hb).2⟩ := by
  classical
  refine Quotient.inductionOn m ?_
  intro xs
  obtain ⟨K, f, hK, hf⟩ := list_fragment_budget xs
  refine ⟨K, f, hK, ?_⟩
  intro b hb
  let a : {b // b ∈ allowed} := ⟨b, (Finset.mem_erase.mp hb).2⟩
  have hc : (Multiset.ofList xs).count a = xs.count a :=
    Multiset.coe_count a xs
  calc
    fragmentHistogram f b = xs.count a := by
      convert hf b hb using 1
    _ = (Multiset.ofList xs).count a := hc.symm
    _ = _ := by
      congr 1

#print axioms list_fragment_budget
#print axioms multiset_fragment_budget

private lemma sum_multiset_counts {A : Type*} [Fintype A] [DecidableEq A]
    (m : Multiset A) : (∑ a : A, m.count a) = m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib]
    first | rw [ih] <;> simp [eq_comm] | simp [Finset.sum_add_distrib, ih, eq_comm]

set_option maxHeartbeats 4000000 in
theorem R_lower (S : ℕ) (hS : 2 ≤ S) : Nat.choose ((S + 1) / 3 + 16) 16 ≤ R S := by
  classical
  let M := (S + 1) / 3
  let A := {b // b ∈ allowed}
  have hex : ∀ m : Sym A M, ∃ α : realizableCompositions S,
      ∃ (K : ℕ) (f : Fin K → {b // b ∈ fragments}),
        (∀ b (hb : b ∈ fragments), fragmentHistogram f b =
          m.val.count ⟨b, (Finset.mem_erase.mp hb).2⟩) ∧
        (fun b => (α.val b : ℤ)) = comp S (fragmentHistogram f) := by
    intro m
    obtain ⟨K, f, hK, hf⟩ := multiset_fragment_budget m.val
    have hk : K ≤ (S + 1) / 3 := by
      have hm : m.val.card = M := m.property
      rw [hm] at hK
      exact hK
    obtain ⟨hL, hKL, hs⟩ := chain_budget S K hS hk
    exact ⟨⟨composition (chainGraph f hKL), chainGraph_realizable f hKL hL hs⟩,
      K, f, hf, chainGraph_comp f hKL hs⟩
  let Fm : Sym A M → realizableCompositions S := fun m => Classical.choose (hex m)
  have hinj : Function.Injective Fm := by
    intro m n he
    obtain ⟨K, f, hf, hcf⟩ := Classical.choose_spec (hex m)
    obtain ⟨J, g, hg, hcg⟩ := Classical.choose_spec (hex n)
    change (fun b => ((Fm m).val b : ℤ)) = _ at hcf
    change (fun b => ((Fm n).val b : ℤ)) = _ at hcg
    have hc : comp S (fragmentHistogram f) = comp S (fragmentHistogram g) := by
      rw [← hcf, ← hcg, he]
    have hh := comp_injective S (fragmentHistogram_supported f)
      (fragmentHistogram_supported g) hc
    let a0 : A := ⟨Bond.CC, by decide⟩
    have hother : ∀ a : A, a ≠ a0 → m.val.count a = n.val.count a := by
      intro a ha
      have hb : a.val ∈ fragments := Finset.mem_erase.mpr
        ⟨fun h => ha (Subtype.ext h), a.property⟩
      have h := congrFun hh a.val
      rw [hf a.val hb, hg a.val hb] at h
      exact h
    have hm := sum_multiset_counts m.val
    have hn := sum_multiset_counts n.val
    have hsum : (∑ a ∈ Finset.univ.erase a0, m.val.count a) =
        ∑ a ∈ Finset.univ.erase a0, n.val.count a := by
      apply Finset.sum_congr rfl
      intro a ha
      exact hother a (Finset.mem_erase.mp ha).1
    have hma := Finset.sum_erase_add (f := fun a : A => m.val.count a)
      Finset.univ (Finset.mem_univ a0)
    have hna := Finset.sum_erase_add (f := fun a : A => n.val.count a)
      Finset.univ (Finset.mem_univ a0)
    change (∑ a ∈ Finset.univ.erase a0, m.val.count a) + m.val.count a0 =
      ∑ a : A, m.val.count a at hma
    change (∑ a ∈ Finset.univ.erase a0, n.val.count a) + n.val.count a0 =
      ∑ a : A, n.val.count a at hna
    have hcard : m.val.card = n.val.card := m.property.trans n.property.symm
    have hzero : m.val.count a0 = n.val.count a0 := by omega
    apply Subtype.ext
    apply Multiset.count_injective
    funext a
    by_cases ha : a = a0
    · subst a
      change m.val.count a0 = n.val.count a0
      exact hzero
    · exact hother a ha
  letI : Finite (realizableCompositions S) :=
    Finite.of_injective _ (compositionSym_injective S hS)
  letI := Fintype.ofFinite (realizableCompositions S)
  have hc := Fintype.card_le_of_injective Fm hinj
  have ha : Fintype.card A = 17 := by
    change Fintype.card {b // b ∈ allowed} = 17
    rw [Fintype.card_coe, card_allowed]
  have hs : Fintype.card (Sym A M) = Nat.choose (M + 16) 16 := by
    rw [Sym.card_sym_eq_choose, ha]
    have hn : 17 + M - 1 = M + 16 := by omega
    rw [hn]
    exact Nat.choose_symm_of_eq_add (by rfl : M + 16 = M + 16)
  rw [hs] at hc
  unfold R
  rw [Set.ncard_eq_toFinset_card']
  simpa [M] using hc

#print axioms R_lower

theorem R_bounds (S : ℕ) (hS : 2 ≤ S) :
    Nat.choose ((S + 1) / 3 + 16) 16 ≤ R S ∧ R S ≤ Nat.choose (S + 16) 16 :=
  ⟨R_lower S hS, R_upper S hS⟩

theorem ratio_identity (S : ℕ) :
    Nat.choose (S + 16) 16 * ((S + 18) * (S + 17)) = 306 * Nat.choose (S + 18) 18 := by
  have hstep (n k : ℕ) :
      (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
    first
    | exact Nat.succ_mul_choose_eq n k
    | rw [Nat.mul_comm (k + 1)]
      exact Nat.succ_mul_choose_eq n k
    | exact?
  have h17 : (S + 17) * Nat.choose (S + 16) 16 =
      17 * Nat.choose (S + 17) 17 := by
    simpa only [show S + 16 + 1 = S + 17 by omega] using hstep (S + 16) 16
  have h18 : (S + 18) * Nat.choose (S + 17) 17 =
      18 * Nat.choose (S + 18) 18 := by
    simpa only [show S + 17 + 1 = S + 18 by omega] using hstep (S + 17) 17
  calc
    Nat.choose (S + 16) 16 * ((S + 18) * (S + 17)) =
        (S + 18) * ((S + 17) * Nat.choose (S + 16) 16) := by ring
    _ = (S + 18) * (17 * Nat.choose (S + 17) 17) := by rw [h17]
    _ = 17 * ((S + 18) * Nat.choose (S + 17) 17) := by ring
    _ = 17 * (18 * Nat.choose (S + 18) 18) := by rw [h18]
    _ = 306 * Nat.choose (S + 18) 18 := by ring

#print axioms ratio_identity
#print axioms R_bounds
#print axioms generators_independent
#print axioms comp_injective

/-! ### Asymptotic growth (the chemical theorem)

The counting bounds above imply genuine Mathlib `IsTheta` statements
over real-valued sequences along `Filter.atTop` on the naturals.
No generating-function or quasipolynomial theorem is used.
-/

/-- Monotonicity of natural powers, with no dependence on the order API
for powers beyond the elementary multiplication inequalities. -/
private theorem chem_pow_mono (a b k : ℕ) (hab : a ≤ b) :
    a ^ k ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    exact (Nat.mul_le_mul_right a ih).trans
      (Nat.mul_le_mul_left (b ^ k) hab)

/-- Elementary polynomial bounds on a shifted binomial coefficient:
    n^k ≤ k! * choose(n+k,k) ≤ (n+k)^k. -/
private theorem choose_scaled_bounds (n k : ℕ) :
    n ^ k ≤ Nat.factorial k * Nat.choose (n + k) k ∧
      Nat.factorial k * Nat.choose (n + k) k ≤ (n + k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (n + k + 1) * Nat.choose (n + k) k =
        (k + 1) * Nat.choose (n + k + 1) (k + 1) := by
      first
      | exact Nat.succ_mul_choose_eq (n + k) k
      | rw [Nat.mul_comm (k + 1)]
        exact Nat.succ_mul_choose_eq (n + k) k
    have hsum : n + (k + 1) = n + k + 1 := by omega
    have hprod :
        Nat.factorial (k + 1) * Nat.choose (n + (k + 1)) (k + 1) =
          (n + k + 1) * (Nat.factorial k * Nat.choose (n + k) k) := by
      calc
        Nat.factorial (k + 1) * Nat.choose (n + (k + 1)) (k + 1) =
            Nat.factorial k * ((k + 1) * Nat.choose (n + k + 1) (k + 1)) := by
              rw [Nat.factorial_succ, hsum]
              ac_rfl
        _ = Nat.factorial k * ((n + k + 1) * Nat.choose (n + k) k) := by
              rw [← hstep]
        _ = _ := by ac_rfl
    change n ^ (k + 1) ≤
        Nat.factorial (k + 1) * Nat.choose (n + (k + 1)) (k + 1) ∧
      Nat.factorial (k + 1) * Nat.choose (n + (k + 1)) (k + 1) ≤
        (n + (k + 1)) ^ (k + 1)
    rw [hprod]
    constructor
    · calc
        n ^ (k + 1) = n ^ k * n := by rw [pow_succ]
        _ ≤ (Nat.factorial k * Nat.choose (n + k) k) * n :=
          Nat.mul_le_mul_right n ih.1
        _ ≤ (Nat.factorial k * Nat.choose (n + k) k) * (n + k + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = _ := Nat.mul_comm _ _
    · calc
        (n + k + 1) * (Nat.factorial k * Nat.choose (n + k) k) ≤
            (n + k + 1) * (n + k) ^ k :=
          Nat.mul_le_mul_left _ ih.2
        _ ≤ (n + k + 1) * (n + (k + 1)) ^ k :=
          Nat.mul_le_mul_left _
            (chem_pow_mono (n + k) (n + (k + 1)) k (by omega))
        _ = (n + (k + 1)) ^ (k + 1) := by
          rw [pow_succ, hsum]
          ac_rfl

/-- The upper power bound also holds without the factorial multiplier. -/
private theorem choose_power_upper (n k : ℕ) :
    Nat.choose (n + k) k ≤ (n + k) ^ k := by
  have hf : 1 ≤ Nat.factorial k := Nat.factorial_pos k
  calc
    Nat.choose (n + k) k = 1 * Nat.choose (n + k) k := by simp
    _ ≤ Nat.factorial k * Nat.choose (n + k) k :=
      Nat.mul_le_mul_right _ hf
    _ ≤ (n + k) ^ k := (choose_scaled_bounds n k).2

/-- Explicit uniform bounds giving R(S) = Θ(S^16).
The constants are deliberately coarse: only the growth exponent matters. -/
theorem R_power_bounds (S : ℕ) (hS : 18 ≤ S) :
    S ^ 16 ≤ (4 ^ 16 * Nat.factorial 16) * R S ∧
      R S ≤ 2 ^ 16 * S ^ 16 := by
  let M := (S + 1) / 3
  have hM : S ≤ 4 * M := by
    dsimp [M]
    omega
  have hb := R_bounds S (by omega)
  constructor
  · calc
      S ^ 16 ≤ (4 * M) ^ 16 := chem_pow_mono S (4 * M) 16 hM
      _ = 4 ^ 16 * M ^ 16 := by rw [mul_pow]
      _ ≤ 4 ^ 16 * (Nat.factorial 16 * Nat.choose (M + 16) 16) :=
        Nat.mul_le_mul_left _ (choose_scaled_bounds M 16).1
      _ ≤ 4 ^ 16 * (Nat.factorial 16 * R S) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb.1)
      _ = (4 ^ 16 * Nat.factorial 16) * R S := by rw [Nat.mul_assoc]
  · calc
      R S ≤ Nat.choose (S + 16) 16 := hb.2
      _ ≤ (S + 16) ^ 16 := choose_power_upper S 16
      _ ≤ (2 * S) ^ 16 :=
        chem_pow_mono (S + 16) (2 * S) 16 (by omega)
      _ = 2 ^ 16 * S ^ 16 := by rw [mul_pow]

/-- F(S) has growth exponent 18, since F(S) = choose(S+18,18). -/
theorem F_power_bounds (S : ℕ) (hS : 18 ≤ S) :
    S ^ 18 ≤ Nat.factorial 18 * F S ∧
      F S ≤ 2 ^ 18 * S ^ 18 := by
  unfold F
  constructor
  · exact (choose_scaled_bounds S 18).1
  · calc
      Nat.choose (S + 18) 18 ≤ (S + 18) ^ 18 :=
        choose_power_upper S 18
      _ ≤ (2 * S) ^ 18 :=
        chem_pow_mono (S + 18) (2 * S) 18 (by omega)
      _ = 2 ^ 18 * S ^ 18 := by rw [mul_pow]

/-- Convert two uniform natural-number bounds into the standard Mathlib
asymptotic equivalence after coercion to real numbers. -/
private theorem chem_isTheta_of_nat_bounds (f g : ℕ → ℕ) (C D N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → f n ≤ C * g n ∧ g n ≤ D * f n) :
    Asymptotics.IsTheta Filter.atTop
      (fun n : ℕ => (f n : ℝ)) (fun n : ℕ => (g n : ℝ)) := by
  constructor
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨(C : ℝ), Filter.eventually_atTop.2 ⟨N, ?_⟩⟩
    intro n hn
    have hh : (f n : ℝ) ≤ (C : ℝ) * (g n : ℝ) := by
      exact_mod_cast (h n hn).1
    have hf : (0 : ℝ) ≤ (f n : ℝ) := by positivity
    have hg : (0 : ℝ) ≤ (g n : ℝ) := by positivity
    change ‖(f n : ℝ)‖ ≤ (C : ℝ) * ‖(g n : ℝ)‖
    simpa only [Real.norm_eq_abs, abs_of_nonneg hf, abs_of_nonneg hg] using hh
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨(D : ℝ), Filter.eventually_atTop.2 ⟨N, ?_⟩⟩
    intro n hn
    have hh : (g n : ℝ) ≤ (D : ℝ) * (f n : ℝ) := by
      exact_mod_cast (h n hn).2
    have hf : (0 : ℝ) ≤ (f n : ℝ) := by positivity
    have hg : (0 : ℝ) ≤ (g n : ℝ) := by positivity
    change ‖(g n : ℝ)‖ ≤ (D : ℝ) * ‖(f n : ℝ)‖
    simpa only [Real.norm_eq_abs, abs_of_nonneg hf, abs_of_nonneg hg] using hh

/-- The exact chemical growth exponent: R(S) = Θ(S^16). -/
theorem R_isTheta :
    Asymptotics.IsTheta Filter.atTop
      (fun S : ℕ => (R S : ℝ)) (fun S : ℕ => (S : ℝ) ^ 16) := by
  simpa only [Nat.cast_pow] using
    (chem_isTheta_of_nat_bounds R (fun S : ℕ => S ^ 16)
      (2 ^ 16) (4 ^ 16 * Nat.factorial 16) 18
      (fun S hS => ⟨(R_power_bounds S hS).2, (R_power_bounds S hS).1⟩))

/-- The unrestricted composition space: F(S) = Θ(S^18). -/
theorem F_isTheta :
    Asymptotics.IsTheta Filter.atTop
      (fun S : ℕ => (F S : ℝ)) (fun S : ℕ => (S : ℝ) ^ 18) := by
  simpa only [Nat.cast_pow] using
    (chem_isTheta_of_nat_bounds F (fun S : ℕ => S ^ 18)
      (2 ^ 18) (Nat.factorial 18) 18
      (fun S hS => ⟨(F_power_bounds S hS).2, (F_power_bounds S hS).1⟩))

/-- Quadratic decay of the realizable proportion:
    R(S) / F(S) = Θ(S^(-2)).
We write the comparison function as 1 / S^2. -/
theorem ratio_isTheta :
    Asymptotics.IsTheta Filter.atTop
      (fun S : ℕ => (R S : ℝ) / (F S : ℝ))
      (fun S : ℕ => ((S : ℝ) ^ 2)⁻¹) := by
  have he :
      (fun S : ℕ => (S : ℝ) ^ 16 / (S : ℝ) ^ 18) =
        (fun S : ℕ => ((S : ℝ) ^ 2)⁻¹) := by
    funext S
    by_cases hS : S = 0
    · simp [hS]
    · have hne : (S : ℝ) ≠ 0 := by exact_mod_cast hS
      field_simp [hne] <;> ring
  rw [← he]
  exact R_isTheta.div F_isTheta

#print axioms R_power_bounds
#print axioms F_power_bounds
#print axioms R_isTheta
#print axioms F_isTheta
#print axioms ratio_isTheta

end Chem
end ConnectedSpectra
