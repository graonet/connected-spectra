import ConnectedSpectra.MainTheorem
import ConnectedSpectra.EffectiveGrammar

/-!
Executable existential elimination and residual balances.

No choice-based enumeration occurs in the definitions. The remaining
finite-data front end supplies explicit enumerations (including an alphabet
indexing), the threshold and decidable equality of profiles. Correctness
relates these computations to the existing MainTheorem without changing it.
-/

namespace ConnectedSpectra
namespace Arithmetic
namespace Effective

open scoped BigOperators

variable {I R : Type*} {n m k : ℕ}

theorem sum_coordinateUnit (w : Fin n → ℕ) :
    (∑ j : Fin n, w j • coordinateUnit j) = w := by
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, nsmul_eq_mul, coordinateUnit]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- Turn an additive map into integer rows by evaluating it on unit vectors. -/
theorem rowMap_of_addHom (f : (Fin n → ℕ) →+ (R → ℤ))
    (w : Fin n → ℕ) (i : R) :
    rowMap (fun j => f (coordinateUnit j) i) w = f w i := by
  calc
    rowMap (fun j => f (coordinateUnit j) i) w =
        (∑ j : Fin n, w j • f (coordinateUnit j)) i := by
          simp [rowMap, Finset.sum_apply, Pi.smul_apply, nsmul_eq_mul, mul_comm]
    _ = f (∑ j : Fin n, w j • coordinateUnit j) i := by
          rw [map_sum]
          simp only [map_nsmul]
    _ = f w i := by rw [sum_coordinateUnit]

def solveHomRows (rows : List R)
    (f : (Fin n → ℕ) →+ (R → ℤ)) (b : R → ℤ) :
    SemilinearPresentation (Fin n) :=
  solveSystem (rows.map fun i => (fun j => f (coordinateUnit j) i, b i))

theorem solveHomRows_correct (rows : List R) (hrows : ∀ i : R, i ∈ rows)
    (f : (Fin n → ℕ) →+ (R → ℤ)) (b : R → ℤ) :
    denote (solveHomRows rows f b) = {w | f w = b} := by
  rw [solveHomRows, solveSystem_correct]
  ext w
  constructor
  · intro hw
    funext i
    have h := hw _ (List.mem_map.mpr ⟨i, hrows i, rfl⟩)
    change rowMap (fun j => f (coordinateUnit j) i) w = b i at h
    simpa only [rowMap_of_addHom] using h
  · intro hw r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    change rowMap (fun j => f (coordinateUnit j) i) w = b i
    rw [rowMap_of_addHom]
    exact congrFun hw i

/-- The two blocks of an augmented natural vector. -/
def leftPart (k m : ℕ) : (Fin (k + m) → ℕ) →+ (Fin k → ℕ) where
  toFun w j := w (Fin.castAdd m j)
  map_zero' := rfl
  map_add' _ _ := rfl

def rightPart (k m : ℕ) : (Fin (k + m) → ℕ) →+ (Fin m → ℕ) where
  toFun w j := w (Fin.natAdd k j)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Project the coefficient block through the original periods. -/
def augmentedProjection (P : LinearPresentation I) (m : ℕ) :
    (Fin (P.periods.length + m) → ℕ) →+ (I → ℕ) :=
  P.coeffMap.comp (leftPart P.periods.length m)

def augmentedHom (P : LinearPresentation I)
    (f : (I → ℕ) →+ (R → ℤ)) (g : (Fin m → ℕ) →+ (R → ℤ)) :
    (Fin (P.periods.length + m) → ℕ) →+ (R → ℤ) :=
  f.comp (augmentedProjection P m) + g.comp (rightPart P.periods.length m)

/-- Effective counterpart of linear_exists_fibre in MainTheorem. -/
def computeLinearExists (rows : List R) (P : LinearPresentation I)
    (f : (I → ℕ) →+ (R → ℤ)) (g : (Fin m → ℕ) →+ (R → ℤ))
    (b : R → ℤ) : SemilinearPresentation I :=
  translatePresentation P.base
    ((solveHomRows rows (augmentedHom P f g) (b - f P.base)).map
      (LinearPresentation.map (augmentedProjection P m)))

theorem computeLinearExists_correct (rows : List R)
    (hrows : ∀ i : R, i ∈ rows) (P : LinearPresentation I)
    (f : (I → ℕ) →+ (R → ℤ)) (g : (Fin m → ℕ) →+ (R → ℤ))
    (b : R → ℤ) :
    denote (computeLinearExists rows P f g b) =
      {x | x ∈ P.denote ∧ ∃ z, f x + g z = b} := by
  rw [computeLinearExists, denote_translatePresentation, denote_map,
    solveHomRows_correct rows hrows]
  ext x
  constructor
  · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
    change f (augmentedProjection P m w) +
      g (rightPart P.periods.length m w) = b - f P.base at hw
    refine ⟨(LinearPresentation.mem_denote_iff _ _).mpr
      ⟨leftPart P.periods.length m w, rfl⟩,
      rightPart P.periods.length m w, ?_⟩
    rw [map_add, add_assoc, hw]
    abel
  · rintro ⟨hx, z, hz⟩
    obtain ⟨c, hc⟩ := (LinearPresentation.mem_denote_iff _ _).mp hx
    let w : Fin (P.periods.length + m) → ℕ := Fin.addCases c z
    have hu : augmentedProjection P m w = P.coeffMap c := by
      change P.coeffMap (leftPart P.periods.length m w) = _
      congr 1
      funext j
      simp [leftPart, w]
    have hv : rightPart P.periods.length m w = z := by
      funext j
      simp [rightPart, w]
    change x = P.base + P.coeffMap c at hc
    refine ⟨augmentedProjection P m w, ⟨w, ?_, rfl⟩, ?_⟩
    · change f (augmentedProjection P m w) +
        g (rightPart P.periods.length m w) = b - f P.base
      rw [hu, hv]
      rw [hc, map_add, add_assoc] at hz
      calc
        f (P.coeffMap c) + g z =
            (f P.base + (f (P.coeffMap c) + g z)) - f P.base := by abel
        _ = b - f P.base := by rw [hz]
    · rw [hu]
      exact hc.symm

def computeExists (rows : List R) (P : SemilinearPresentation I)
    (f : (I → ℕ) →+ (R → ℤ)) (g : (Fin m → ℕ) →+ (R → ℤ))
    (b : R → ℤ) : SemilinearPresentation I :=
  P.flatMap (fun Q => computeLinearExists rows Q f g b)

theorem computeExists_correct (rows : List R) (hrows : ∀ i : R, i ∈ rows)
    (P : SemilinearPresentation I)
    (f : (I → ℕ) →+ (R → ℤ)) (g : (Fin m → ℕ) →+ (R → ℤ))
    (b : R → ℤ) :
    denote (computeExists rows P f g b) =
      {x | x ∈ denote P ∧ ∃ z, f x + g z = b} := by
  rw [computeExists, denote_flatMap]
  ext x
  constructor
  · rintro ⟨Q, hQ, hx⟩
    rw [computeLinearExists_correct rows hrows] at hx
    exact ⟨⟨Q, hQ, hx.1⟩, hx.2⟩
  · rintro ⟨⟨Q, hQ, hx⟩, hz⟩
    refine ⟨Q, hQ, ?_⟩
    rw [computeLinearExists_correct rows hrows]
    exact ⟨hx, hz⟩

#print axioms rowMap_of_addHom
#print axioms solveHomRows_correct
#print axioms computeLinearExists_correct
#print axioms computeExists_correct

-- The zero-dimensional unconstrained existential problem has one base.
private def emptyMap : (Fin 0 → ℕ) →+ (Fin 0 → ℤ) where
  toFun _ i := Fin.elim0 i
  map_zero' := by funext i; exact Fin.elim0 i
  map_add' _ _ := by funext i; exact Fin.elim0 i

#eval (computeExists (m := 0) [] (freePresentation 0)
  emptyMap emptyMap 0).map (fun Q => List.ofFn Q.base)

end Effective
end Arithmetic

namespace Encoding
namespace Effective

open scoped BigOperators
open Arithmetic Arithmetic.Effective

variable {L : LCS} {n m : ℕ}

/-! Explicit arithmetic maps on the certificate alphabet. -/

def balanceTypeExec (i : BalanceIndex L) : L.T :=
  if i.2.2.2 then i.2.1 else i.2.2.1

def balanceFactorExec (i : BalanceIndex L) : ℕ :=
  if i.2.1 = i.2.2.1 then 2 else 1

def toProfileExec (a : LocalLabel.Alphabet L) : L.Profile :=
  ⟨a.val.atomType, ⟨fun e =>
      (a.val.treeInc e).val + (a.val.rareInc e).val +
        (a.val.abundantInc e).val, a.property⟩⟩

theorem toProfileExec_eq (a : LocalLabel.Alphabet L) :
    toProfileExec a = LocalLabel.toProfile a := rfl

/-- The equality decisions are explicit parameters, not classical data. -/
def balanceMapExec (ea : Fin n ≃ LocalLabel.Alphabet L)
    (de : DecidableEq (Sym2 L.T)) :
    (LocalLabel.Alphabet L → ℕ) →+ (BalanceIndex L → ℤ) where
  toFun y i :=
    letI := de
    if L.ends i.1 = s(i.2.1, i.2.2.1) then
      ((∑ j : Fin n, y (ea j) *
        (if (ea j).val.atomType = balanceTypeExec i then
          ((ea j).val.abundantInc i.1).val else 0) : ℕ) : ℤ)
    else 0
  map_zero' := by
    funext i
    simp
  map_add' x y := by
    letI := de
    funext i
    change (if L.ends i.1 = s(i.2.1, i.2.2.1) then
      (↑(∑ j : Fin n, (x (ea j) + y (ea j)) *
        (if (ea j).val.atomType = balanceTypeExec i then
          ((ea j).val.abundantInc i.1).val else 0)) : ℤ)
      else 0) = _
    by_cases h : L.ends i.1 = s(i.2.1, i.2.2.1)
    · simp [h, Pi.add_apply, Nat.add_mul, Finset.sum_add_distrib, Nat.cast_add]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : (ea j).val.atomType = balanceTypeExec i <;> simp [hj]
    · simp [h, Pi.add_apply]

theorem balanceMapExec_eq (ea : Fin n ≃ LocalLabel.Alphabet L)
    (de : DecidableEq (Sym2 L.T)) (y : LocalLabel.Alphabet L → ℕ) :
    balanceMapExec ea de y = residualBalanceMap L y := by
  classical
  letI : DecidableEq L.T := L.dT
  funext i
  by_cases h : L.ends i.1 = s(i.2.1, i.2.2.1)
  · have hs := ea.sum_comp (fun a : LocalLabel.Alphabet L => y a *
        (if a.val.atomType = balanceType i then
          (a.val.abundantInc i.1).val else 0))
    simpa [balanceMapExec, residualBalanceMap, histogramResidual, h,
      balanceTypeExec, balanceType] using congrArg (fun q : ℕ => (q : ℤ)) hs
  · simp [balanceMapExec, residualBalanceMap, h]

def countMapExec (L : LCS) (de : DecidableEq (Sym2 L.T)) :
    (L.E → ℕ) →+ (BalanceIndex L → ℤ) where
  toFun r i :=
    letI := de
    if L.ends i.1 = s(i.2.1, i.2.2.1) then
      (balanceFactorExec i : ℤ) * (r i.1 : ℤ) else 0
  map_zero' := by
    funext i
    simp
  map_add' x y := by
    letI := de
    funext i
    by_cases h : L.ends i.1 = s(i.2.1, i.2.2.1) <;>
      simp [h, Pi.add_apply, Nat.cast_add, mul_add]

theorem countMapExec_eq (de : DecidableEq (Sym2 L.T)) (r : L.E → ℕ) :
    countMapExec L de r = residualCountMap L r := by
  classical
  funext i
  by_cases h : L.ends i.1 = s(i.2.1, i.2.2.1) <;>
    simp [countMapExec, residualCountMap, balanceFactorExec, balanceFactor, h]

def profileMapExec (ea : Fin n ≃ LocalLabel.Alphabet L)
    (dp : DecidableEq L.Profile) :
    (LocalLabel.Alphabet L → ℕ) →+ (L.Profile → ℕ) where
  toFun y p :=
    letI := dp
    ∑ j : Fin n, y (ea j) *
      (if toProfileExec (ea j) = p then 1 else 0)
  map_zero' := by
    funext p
    simp
  map_add' x y := by
    letI := dp
    funext p
    change (∑ j : Fin n, (x (ea j) + y (ea j)) *
        (if toProfileExec (ea j) = p then 1 else 0)) =
      (∑ j : Fin n, x (ea j) *
        (if toProfileExec (ea j) = p then 1 else 0)) +
      (∑ j : Fin n, y (ea j) *
        (if toProfileExec (ea j) = p then 1 else 0))
    simp only [Nat.add_mul, Finset.sum_add_distrib]

theorem profileMapExec_eq (ea : Fin n ≃ LocalLabel.Alphabet L)
    (dp : DecidableEq L.Profile) (y : LocalLabel.Alphabet L → ℕ) :
    profileMapExec ea dp y = profileMap L y := by
  classical
  have hd : dp = LCS.profileDecidableEq L := Subsingleton.elim _ _
  subst dp
  letI := LCS.profileDecidableEq L
  funext p
  change (∑ j : Fin n, y (ea j) *
    (if toProfileExec (ea j) = p then 1 else 0)) = _
  simp only [toProfileExec_eq]
  exact ea.sum_comp (fun a : LocalLabel.Alphabet L =>
    y a * (if LocalLabel.toProfile a = p then 1 else 0))

/-! Finite supports of abundant colours and existential balances. -/

def abundantBaseExec (K : ℕ) (S : Finset L.E) : L.E → ℕ :=
  fun e => if e ∈ S then K else 0

def abundantExcessExec (S : Finset L.E) :
    (L.E → ℕ) →+ (L.E → ℕ) where
  toFun z e := if e ∈ S then z e else 0
  map_zero' := by
    funext e
    simp
  map_add' x y := by
    funext e
    by_cases h : e ∈ S <;> simp [h, Pi.add_apply]

theorem abundantBaseExec_eq (K : ℕ)
    (hK : K = TGraph.switchThreshold L.Delta) (S : Finset L.E) :
    abundantBaseExec K S = abundantBase L S := by
  subst K
  funext e
  by_cases h : e ∈ S <;> simp [abundantBaseExec, abundantBase, h]

theorem abundantExcessExec_eq (S : Finset L.E) (z : L.E → ℕ) :
    abundantExcessExec S z = abundantExcess L S z := by
  funext e
  by_cases h : e ∈ S <;> simp [abundantExcessExec, abundantExcess, h]

def supportFinsets (ee : Fin m ≃ L.E) : List (Finset L.E) :=
  (subsetLists (List.ofFn ee)).map List.toFinset

theorem mem_supportFinsets (ee : Fin m ≃ L.E) (S : Finset L.E) :
    S ∈ supportFinsets ee := by
  let xs := (List.ofFn ee).filter (fun e => decide (e ∈ S))
  have hs : xs.toFinset = S := by
    ext e
    have he : e ∈ List.ofFn ee := by
      rw [List.mem_ofFn]
      exact ⟨ee.symm e, ee.apply_symm_apply e⟩
    simp [xs, he]
  exact List.mem_map.mpr ⟨xs, filter_mem_subsetLists _ _, hs⟩

def computeFixedAbundant (ea : Fin n ≃ LocalLabel.Alphabet L)
    (ee : Fin m ≃ L.E) (de : DecidableEq (Sym2 L.T))
    (rows : List (BalanceIndex L)) (K : ℕ)
    (P : SemilinearPresentation (LocalLabel.Alphabet L)) (S : Finset L.E) :
    SemilinearPresentation (LocalLabel.Alphabet L) :=
  computeExists rows P (balanceMapExec ea de)
    (-((countMapExec L de).comp ((abundantExcessExec S).comp
      (Trees.Grammar.unindexMap ee))))
    (countMapExec L de (abundantBaseExec K S))

theorem computeFixedAbundant_correct (ea : Fin n ≃ LocalLabel.Alphabet L)
    (ee : Fin m ≃ L.E) (de : DecidableEq (Sym2 L.T))
    (rows : List (BalanceIndex L)) (hrows : ∀ i : BalanceIndex L, i ∈ rows)
    (K : ℕ) (hK : K = TGraph.switchThreshold L.Delta)
    (P : SemilinearPresentation (LocalLabel.Alphabet L)) (S : Finset L.E) :
    denote (computeFixedAbundant ea ee de rows K P S) =
      {y | y ∈ denote P ∧ ∃ z : L.E → ℕ,
        residualBalanceMap L y -
          residualCountMap L (abundantExcess L S z) =
          residualCountMap L (abundantBase L S)} := by
  rw [computeFixedAbundant, computeExists_correct rows hrows]
  ext y
  constructor
  · rintro ⟨hy, z, hz⟩
    change balanceMapExec ea de y + -(countMapExec L de
      (abundantExcessExec S (Trees.Grammar.unindexMap ee z))) =
      countMapExec L de (abundantBaseExec K S) at hz
    rw [balanceMapExec_eq, countMapExec_eq, abundantExcessExec_eq,
      abundantBaseExec_eq K hK, countMapExec_eq, ← sub_eq_add_neg] at hz
    exact ⟨hy, Trees.Grammar.unindexMap ee z, hz⟩
  · rintro ⟨hy, z, hz⟩
    let w : Fin m → ℕ := fun j => z (ee j)
    have hw : Trees.Grammar.unindexMap ee w = z := by
      funext e
      simp [Trees.Grammar.unindexMap, w]
    refine ⟨hy, w, ?_⟩
    change balanceMapExec ea de y + -(countMapExec L de
      (abundantExcessExec S (Trees.Grammar.unindexMap ee w))) =
      countMapExec L de (abundantBaseExec K S)
    rw [hw, balanceMapExec_eq, countMapExec_eq, abundantExcessExec_eq,
      abundantBaseExec_eq K hK, countMapExec_eq, ← sub_eq_add_neg]
    exact hz

def computeBalanced (ea : Fin n ≃ LocalLabel.Alphabet L)
    (ee : Fin m ≃ L.E) (de : DecidableEq (Sym2 L.T))
    (rows : List (BalanceIndex L)) (K : ℕ)
    (P : SemilinearPresentation (LocalLabel.Alphabet L)) :
    SemilinearPresentation (LocalLabel.Alphabet L) :=
  (supportFinsets ee).flatMap (computeFixedAbundant ea ee de rows K P)

theorem computeBalanced_correct (ea : Fin n ≃ LocalLabel.Alphabet L)
    (ee : Fin m ≃ L.E) (de : DecidableEq (Sym2 L.T))
    (rows : List (BalanceIndex L)) (hrows : ∀ i : BalanceIndex L, i ∈ rows)
    (K : ℕ) (hK : K = TGraph.switchThreshold L.Delta)
    (P : SemilinearPresentation (LocalLabel.Alphabet L)) :
    denote (computeBalanced ea ee de rows K P) =
      {y | y ∈ denote P ∧ ∃ r, HistogramBalances y r} := by
  rw [computeBalanced, denote_flatMap]
  ext y
  constructor
  · rintro ⟨S, _, hy⟩
    rw [computeFixedAbundant_correct ea ee de rows hrows K hK P S] at hy
    obtain ⟨hy, z, hz⟩ := hy
    refine ⟨hy, abundantBase L S + abundantExcess L S z, ?_⟩
    apply (histogramBalances_iff_maps _ _).mpr
    refine ⟨(abundant_iff _).mpr ⟨S, z, rfl⟩, ?_⟩
    rw [map_add]
    calc
      residualBalanceMap L y = (residualBalanceMap L y -
          residualCountMap L (abundantExcess L S z)) +
          residualCountMap L (abundantExcess L S z) := by abel
      _ = _ := by rw [hz]
  · rintro ⟨hy, r, hr⟩
    obtain ⟨ha, hb⟩ := (histogramBalances_iff_maps y r).mp hr
    obtain ⟨S, z, hz⟩ := (abundant_iff r).mp ha
    refine ⟨S, mem_supportFinsets ee S, ?_⟩
    rw [computeFixedAbundant_correct ea ee de rows hrows K hK P S]
    refine ⟨hy, z, ?_⟩
    rw [hb, hz, map_add]
    abel

/-- Terminal arithmetic stage. The input presentation is the result of
the accepted-grammar compiler, not the result of a classical existence proof. -/
def computeSpectrumFromAccepted (ea : Fin n ≃ LocalLabel.Alphabet L)
    (ee : Fin m ≃ L.E) (de : DecidableEq (Sym2 L.T))
    (dp : DecidableEq L.Profile)
    (rows : List (BalanceIndex L)) (K : ℕ)
    (P : SemilinearPresentation (LocalLabel.Alphabet L)) :
    SemilinearPresentation L.Profile :=
  (computeBalanced ea ee de rows K P).map (LinearPresentation.map (profileMapExec ea dp))

theorem computeSpectrumFromAccepted_correct (ea : Fin n ≃ LocalLabel.Alphabet L)
    (ee : Fin m ≃ L.E) (de : DecidableEq (Sym2 L.T))
    (dp : DecidableEq L.Profile)
    (rows : List (BalanceIndex L)) (hrows : ∀ i : BalanceIndex L, i ∈ rows)
    (K : ℕ) (hK : K = TGraph.switchThreshold L.Delta)
    (P : SemilinearPresentation (LocalLabel.Alphabet L))
    (hP : denote P = acceptedHistograms L) :
    denote (computeSpectrumFromAccepted ea ee de dp rows K P) = spectrum L := by
  rw [computeSpectrumFromAccepted, denote_map,
    computeBalanced_correct ea ee de rows hrows K hK P, hP,
    spectrum_eq_profile_image]
  have he : profileMapExec ea dp = profileMap L := by
    apply AddMonoidHom.ext
    intro y
    exact profileMapExec_eq ea dp y
  rw [he]; rfl

#print axioms balanceMapExec_eq
#print axioms countMapExec_eq
#print axioms profileMapExec_eq
#print axioms computeFixedAbundant_correct
#print axioms computeBalanced_correct
#print axioms computeSpectrumFromAccepted_correct

end Effective
end Encoding
end ConnectedSpectra
