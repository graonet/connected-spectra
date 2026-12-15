import ConnectedSpectra.CertificateEncoding
import ConnectedSpectra.Parikh

namespace ConnectedSpectra
namespace Encoding
open scoped BigOperators
noncomputable section
variable {L : LCS}

/-- Histograms of accepted derivations, before imposing residual balances. -/
def acceptedHistograms (L : LCS) : Set (LocalLabel.Alphabet L → ℕ) :=
  {y | ∃ (C : RareConfig L) (d : AcceptedDerivation C), d.histogram = y}

theorem acceptedHistograms_semilinear (L : LCS) :
    Arithmetic.IsSemilinear (acceptedHistograms L) := by
  classical
  let F : RareConfig L × TreeState L → Set (LocalLabel.Alphabet L → ℕ) :=
    fun z => if z.1.Valid ∧ z.1.Accepts z.2 then
      {y | ∃ d : (certificateGrammar z.1).Tree z.2,
        (certificateGrammar z.1).labelHistogram d = y}
    else ∅
  have hf : ∀ z, Arithmetic.IsSemilinear (F z) := by
    intro z
    by_cases hz : z.1.Valid ∧ z.1.Accepts z.2
    · simpa only [F, if_pos hz] using
        (certificateGrammar z.1).label_histograms_semilinear z.2
    · simpa only [F, if_neg hz] using
        (Arithmetic.semilinear_empty : Arithmetic.IsSemilinear
          (∅ : Set (LocalLabel.Alphabet L → ℕ)))
  have hu := Trees.Grammar.semilinear_list_union
    (Finset.univ : Finset (RareConfig L × TreeState L)).toList F
    (fun z _ => hf z)
  have he : {y | ∃ z ∈ (Finset.univ : Finset (RareConfig L × TreeState L)).toList,
      y ∈ F z} = acceptedHistograms L := by
    ext y
    constructor
    · rintro ⟨z, _, hy⟩
      by_cases hz : z.1.Valid ∧ z.1.Accepts z.2
      · have hy' : ∃ d : (certificateGrammar z.1).Tree z.2,
            (certificateGrammar z.1).labelHistogram d = y := by
          simpa only [F, if_pos hz, Set.mem_setOf_eq] using hy
        obtain ⟨d, hd⟩ := hy'
        exact ⟨z.1, ⟨hz.1, z.2, hz.2, d⟩, hd⟩
      · simp [F, hz] at hy
    · rintro ⟨C, d, hd⟩
      refine ⟨(C, d.root), by simp, ?_⟩
      have hz : C.Valid ∧ C.Accepts d.root := ⟨d.config_valid, d.root_accepts⟩
      simpa only [F, if_pos hz, Set.mem_setOf_eq] using
        (show ∃ t : (certificateGrammar C).Tree d.root,
          (certificateGrammar C).labelHistogram t = y from ⟨d.tree, hd⟩)
  rw [← he]
  exact hu

/-- The final projection from local labels to incidence profiles is additive. -/
noncomputable def profileMap (L : LCS) :
    (LocalLabel.Alphabet L → ℕ) →+ (L.Profile → ℕ) where
  toFun := histogramProfile
  map_zero' := by
    classical
    funext p
    simp [histogramProfile]
  map_add' x y := by
    classical
    funext p
    simp only [histogramProfile, Pi.add_apply, Nat.add_mul, Finset.sum_add_distrib]

#print axioms acceptedHistograms_semilinear
#print axioms profileMap

/-- Eliminate auxiliary nonnegative variables from a linear component. -/
theorem linear_exists_fibre {I J A : Type*} [Fintype J] [AddCommGroup A]
    (P : Arithmetic.LinearPresentation I) (f : (I → ℕ) →+ A)
    (g : (J → ℕ) →+ A) (b : A) :
    Arithmetic.IsSemilinear {x | x ∈ P.denote ∧ ∃ z, f x + g z = b} := by
  classical
  let C := Fin P.periods.length
  let u : ((Sum C J) → ℕ) →+ (I → ℕ) :=
    P.coeffMap.comp {
      toFun := fun w j => w (Sum.inl j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let v : ((Sum C J) → ℕ) →+ (J → ℕ) := {
    toFun := fun w j => w (Sum.inr j)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  let k := f.comp u + g.comp v
  let D : Set ((Sum C J) → ℕ) := {w | k w = b - f P.base}
  have hD : Arithmetic.IsSemilinear D :=
    Arithmetic.diophantine_fibre_semilinear k _
  have h := Arithmetic.semilinear_translate P.base (Arithmetic.semilinear_image u hD)
  have he : ((fun x => P.base + x) '' (u '' D)) =
      {x | x ∈ P.denote ∧ ∃ z, f x + g z = b} := by
    ext x
    constructor
    · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      change f (u w) + g (v w) = b - f P.base at hw
      refine ⟨(Arithmetic.LinearPresentation.mem_denote_iff _ _).mpr
        ⟨fun j => w (Sum.inl j), rfl⟩, v w, ?_⟩
      rw [map_add, add_assoc, hw]
      abel
    · rintro ⟨hx, z, hz⟩
      obtain ⟨c, hc⟩ := (Arithmetic.LinearPresentation.mem_denote_iff _ _).mp hx
      let w : Sum C J → ℕ := Sum.elim c z
      have hu : u w = P.coeffMap c := rfl
      have hv : v w = z := rfl
      change x = P.base + P.coeffMap c at hc
      refine ⟨u w, ⟨w, ?_, rfl⟩, ?_⟩
      · change f (u w) + g (v w) = b - f P.base
        rw [hu, hv]
        rw [hc, map_add, add_assoc] at hz
        calc
          f (P.coeffMap c) + g z =
              (f P.base + (f (P.coeffMap c) + g z)) - f P.base := by abel
          _ = b - f P.base := by rw [hz]
      · rw [hu]
        exact hc.symm
  rwa [he] at h

/-- Existential linear constraints preserve semilinearity. -/
theorem semilinear_exists_fibre {I J A : Type*} [Fintype J] [AddCommGroup A]
    {S : Set (I → ℕ)} (hS : Arithmetic.IsSemilinear S)
    (f : (I → ℕ) →+ A) (g : (J → ℕ) →+ A) (b : A) :
    Arithmetic.IsSemilinear {x | x ∈ S ∧ ∃ z, f x + g z = b} := by
  obtain ⟨P, rfl⟩ := hS
  let F : Arithmetic.LinearPresentation I → Set (I → ℕ) :=
    fun Q => {x | x ∈ Q.denote ∧ ∃ z, f x + g z = b}
  have h := Trees.Grammar.semilinear_list_union P F
    (fun Q _ => linear_exists_fibre Q f g b)
  have he : {x | ∃ Q ∈ P, x ∈ F Q} =
      {x | x ∈ Arithmetic.denote P ∧ ∃ z, f x + g z = b} := by
    ext x
    constructor
    · rintro ⟨Q, hQ, hx, z, hz⟩
      exact ⟨⟨Q, hQ, hx⟩, z, hz⟩
    · rintro ⟨⟨Q, hQ, hx⟩, z, hz⟩
      exact ⟨Q, hQ, hx, z, hz⟩
  rwa [he] at h

#print axioms linear_exists_fibre
#print axioms semilinear_exists_fibre


/-- One equation for each ordered endpoint pair and each endpoint side. -/
abbrev BalanceIndex (L : LCS) := L.E × L.T × L.T × Bool

def balanceType (i : BalanceIndex L) : L.T :=
  if i.2.2.2 then i.2.1 else i.2.2.1

def balanceFactor (i : BalanceIndex L) : ℕ :=
  if i.2.1 = i.2.2.1 then 2 else 1

noncomputable def residualBalanceMap (L : LCS) :
    (LocalLabel.Alphabet L → ℕ) →+ (BalanceIndex L → ℤ) where
  toFun y i := if L.ends i.1 = s(i.2.1, i.2.2.1) then
    (histogramResidual y i.1 (balanceType i) : ℤ) else 0
  map_zero' := by
    classical
    funext i
    simp [histogramResidual]
  map_add' x y := by
    classical
    funext i
    by_cases hi : L.ends i.1 = s(i.2.1, i.2.2.1)
    · have h : histogramResidual (x + y) i.1 (balanceType i) =
          histogramResidual x i.1 (balanceType i) +
          histogramResidual y i.1 (balanceType i) := by
        simp only [histogramResidual, Pi.add_apply, Nat.add_mul,
          Finset.sum_add_distrib]
      simp only [hi, if_pos, Pi.add_apply, h, Nat.cast_add]
    · simp [hi]

noncomputable def residualCountMap (L : LCS) :
    (L.E → ℕ) →+ (BalanceIndex L → ℤ) where
  toFun r i := if L.ends i.1 = s(i.2.1, i.2.2.1) then
    (balanceFactor i : ℤ) * (r i.1 : ℤ) else 0
  map_zero' := by
    classical
    funext i
    simp
  map_add' x y := by
    classical
    funext i
    by_cases hi : L.ends i.1 = s(i.2.1, i.2.2.1)
    · simp [hi, Pi.add_apply, Nat.cast_add, mul_add]
    · simp [hi]

theorem histogramBalances_iff_maps (y : LocalLabel.Alphabet L → ℕ)
    (r : L.E → ℕ) : HistogramBalances y r ↔
    (∀ e, r e = 0 ∨ TGraph.switchThreshold L.Delta ≤ r e) ∧
    residualBalanceMap L y = residualCountMap L r := by
  classical
  constructor
  · rintro ⟨ha, hh, hm⟩
    refine ⟨ha, ?_⟩
    funext i
    rcases i with ⟨e, t, u, side⟩
    by_cases he : L.ends e = s(t, u)
    · by_cases ht : t = u
      · subst u
        have h := hm e t he
        cases side <;> simp [residualBalanceMap, residualCountMap,
          balanceType, balanceFactor, he, h]
      · obtain ⟨h₁, h₂⟩ := hh e t u he ht
        cases side <;> simp [residualBalanceMap, residualCountMap,
          balanceType, balanceFactor, he, ht, h₁, h₂]
    · simp [residualBalanceMap, residualCountMap, he]
  · rintro ⟨ha, heq⟩
    refine ⟨ha, ?_, ?_⟩
    · intro e t u he ht
      have h₁ := congrFun heq (e, t, u, true)
      have h₂ := congrFun heq (e, t, u, false)
      simp [residualBalanceMap, residualCountMap, balanceType,
        balanceFactor, he, ht] at h₁ h₂
      exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
    · intro e t he
      have h := congrFun heq (e, t, t, true)
      simp [residualBalanceMap, residualCountMap, balanceType,
        balanceFactor, he] at h
      exact_mod_cast h

#print axioms residualBalanceMap
#print axioms residualCountMap
#print axioms histogramBalances_iff_maps


/-- Fixed support: the threshold contribution and the free excess. -/
noncomputable def abundantBase (L : LCS) (S : Finset L.E) : L.E → ℕ :=
  fun e => if e ∈ S then TGraph.switchThreshold L.Delta else 0

noncomputable def abundantExcess (L : LCS) (S : Finset L.E) :
    (L.E → ℕ) →+ (L.E → ℕ) where
  toFun z e := if e ∈ S then z e else 0
  map_zero' := by
    funext e
    simp
  map_add' x y := by
    funext e
    by_cases h : e ∈ S <;> simp [h, Pi.add_apply]

theorem abundant_iff (r : L.E → ℕ) :
    (∀ e, r e = 0 ∨ TGraph.switchThreshold L.Delta ≤ r e) ↔
    ∃ (S : Finset L.E) (z : L.E → ℕ),
      r = abundantBase L S + abundantExcess L S z := by
  classical
  constructor
  · intro h
    let S := Finset.univ.filter (fun e : L.E => r e ≠ 0)
    refine ⟨S, fun e => r e - TGraph.switchThreshold L.Delta, ?_⟩
    funext e
    by_cases he : r e = 0
    · simp [abundantBase, abundantExcess, S, he, Pi.add_apply]
    · have hk := (h e).resolve_left he
      simp [abundantBase, abundantExcess, S, he, Pi.add_apply]
      omega
  · rintro ⟨S, z, rfl⟩ e
    by_cases he : e ∈ S
    · right
      simp [abundantBase, abundantExcess, he, Pi.add_apply]
    · left
      simp [abundantBase, abundantExcess, he, Pi.add_apply]

def balancedAccepted (L : LCS) : Set (LocalLabel.Alphabet L → ℕ) :=
  {y | y ∈ acceptedHistograms L ∧ ∃ r, HistogramBalances y r}

theorem balancedAccepted_semilinear (L : LCS) :
    Arithmetic.IsSemilinear (balancedAccepted L) := by
  classical
  let F : Finset L.E → Set (LocalLabel.Alphabet L → ℕ) := fun S =>
    {y | y ∈ acceptedHistograms L ∧ ∃ z,
      residualBalanceMap L y + (-( (residualCountMap L).comp (abundantExcess L S))) z =
        residualCountMap L (abundantBase L S)}
  have hf : ∀ S, Arithmetic.IsSemilinear (F S) := by
    intro S
    exact semilinear_exists_fibre (acceptedHistograms_semilinear L)
      (residualBalanceMap L) (-((residualCountMap L).comp (abundantExcess L S)))
      (residualCountMap L (abundantBase L S))
  have hu := Trees.Grammar.semilinear_list_union
    (Finset.univ : Finset (Finset L.E)).toList F (fun S _ => hf S)
  have he : {y | ∃ S ∈ (Finset.univ : Finset (Finset L.E)).toList,
      y ∈ F S} = balancedAccepted L := by
    ext y
    constructor
    · rintro ⟨S, _, hy, z, hz⟩
      refine ⟨hy, abundantBase L S + abundantExcess L S z, ?_⟩
      apply (histogramBalances_iff_maps _ _).mpr
      refine ⟨(abundant_iff _).mpr ⟨S, z, rfl⟩, ?_⟩
      rw [map_add]
      change residualBalanceMap L y + -(residualCountMap L (abundantExcess L S z)) =
        residualCountMap L (abundantBase L S) at hz
      calc
        residualBalanceMap L y = (residualBalanceMap L y +
            -(residualCountMap L (abundantExcess L S z))) +
            residualCountMap L (abundantExcess L S z) := by abel
        _ = _ := by rw [hz]
    · rintro ⟨hy, r, hr⟩
      obtain ⟨ha, hb⟩ := (histogramBalances_iff_maps y r).mp hr
      obtain ⟨S, z, hz⟩ := (abundant_iff r).mp ha
      refine ⟨S, by simp, hy, z, ?_⟩
      change residualBalanceMap L y + -(residualCountMap L (abundantExcess L S z)) =
        residualCountMap L (abundantBase L S)
      rw [hb, hz, map_add]
      abel
  rw [← he]
  exact hu

theorem spectrum_eq_profile_image (L : LCS) :
    spectrum L = profileMap L '' balancedAccepted L := by
  ext h
  change Realizable L h ↔ _
  rw [realizable_iff_accepted]
  constructor
  · rintro ⟨C, d, r, hb, hh⟩
    exact ⟨d.histogram, ⟨⟨C, d, rfl⟩, r, hb⟩, hh⟩
  · rintro ⟨y, ⟨⟨C, d, hd⟩, r, hb⟩, hh⟩
    subst y
    exact ⟨C, d, r, hb, hh⟩

#print axioms abundant_iff
#print axioms balancedAccepted_semilinear
#print axioms spectrum_eq_profile_image

end
end Encoding

/-- The arithmetic spectrum of every local incidence system is semilinear. -/
theorem spectrum_semilinear (L : LCS) : Arithmetic.IsSemilinear (spectrum L) := by
  rw [Encoding.spectrum_eq_profile_image]
  exact Arithmetic.semilinear_image (Encoding.profileMap L)
    (Encoding.balancedAccepted_semilinear L)

#print axioms spectrum_semilinear
end ConnectedSpectra
