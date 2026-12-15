import ConnectedSpectra.Certificate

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

noncomputable def composition {V : Type*} [DecidableEq V] [Fintype V]
    (G : TGraph chemLCS V) : Bond → ℕ := fun b => (G.edges.filter fun p => p.1 = b).card

def realizableCompositions (S : ℕ) : Set (Bond → ℕ) :=
  {α | ∃ (n : ℕ) (G : TGraph chemLCS (Fin n)),
    G.Admissible ∧ G.Connected ∧ composition G = α ∧ (∑ b : Bond, α b) = S}

noncomputable def R (S : ℕ) : ℕ := Set.ncard (realizableCompositions S)
def F (S : ℕ) : ℕ := Nat.choose (S + 18) 18

theorem R_upper (S : ℕ) (hS : 2 ≤ S) : R S ≤ Nat.choose (S + 16) 16 := by
  sorry

theorem R_lower (S : ℕ) (hS : 2 ≤ S) : Nat.choose ((S + 1) / 3 + 16) 16 ≤ R S := by
  sorry

theorem R_bounds (S : ℕ) (hS : 2 ≤ S) :
    Nat.choose ((S + 1) / 3 + 16) 16 ≤ R S ∧ R S ≤ Nat.choose (S + 16) 16 :=
  ⟨R_lower S hS, R_upper S hS⟩

theorem ratio_identity (S : ℕ) :
    Nat.choose (S + 16) 16 * ((S + 18) * (S + 17)) = 306 * Nat.choose (S + 18) 18 := by
  sorry

#print axioms generators_independent
#print axioms comp_injective
end Chem
end ConnectedSpectra
