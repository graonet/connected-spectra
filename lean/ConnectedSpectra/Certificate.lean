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

theorem certificate_of_realizable (h : Histogram L) (hreal : Realizable L h) :
    HasCertificate L h := by
  sorry

theorem realizable_of_certificate (h : Histogram L) (hcert : HasCertificate L h) :
    Realizable L h := by
  sorry

theorem realizable_iff_certificate (h : Histogram L) : Realizable L h ↔ HasCertificate L h :=
  ⟨certificate_of_realizable h, realizable_of_certificate h⟩

theorem spectrum_eq_certificates : spectrum L = {h | HasCertificate L h} := by
  ext h; exact realizable_iff_certificate h
end ConnectedSpectra
