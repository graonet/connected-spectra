
import Mathlib

namespace ConnectedSpectra

open scoped BigOperators

/-! ### Endpoint multiplicities -/

def smult {V : Type*} [DecidableEq V] (v : V) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun a b =>
    (if a = v then 1 else 0) +
    (if b = v then 1 else 0), by
    intro a b
    ring⟩

@[simp] lemma smult_mk
    {V : Type*} [DecidableEq V] (v a b : V) :
    smult v s(a, b) =
      (if a = v then 1 else 0) +
      (if b = v then 1 else 0) := rfl

lemma smult_le_two
    {V : Type*} [DecidableEq V] (v : V) (s : Sym2 V) :
    smult v s ≤ 2 := by
  induction s using Sym2.ind with
  | _ a b =>
    simp only [smult_mk]
    split <;> split <;> simp

lemma smult_eq_zero_iff
    {V : Type*} [DecidableEq V] (v : V) (s : Sym2 V) :
    smult v s = 0 ↔ v ∉ s := by
  induction s using Sym2.ind with
  | _ a b =>
    simp only [smult_mk, Sym2.mem_iff]
    constructor
    · intro h hmem
      rcases hmem with rfl | rfl <;> simp at h
    · intro h
      push_neg at h
      simp [Ne.symm h.1, Ne.symm h.2]

/-- Every unordered pair contributes exactly two
endpoint incidences, including diagonal pairs. -/
lemma sum_smult_eq_two
    {V : Type*}
    [DecidableEq V]
    [Fintype V]
    (s : Sym2 V) :
    (∑ v : V, smult v s) = 2 := by
  induction s using Sym2.ind with
  | _ a b =>
    simp only [smult_mk, Finset.sum_add_distrib]
    simp [eq_comm]

/-- The total endpoint multiplicity of a multiset
of unordered pairs is twice its cardinality. -/
lemma sum_smult_multiset
    {V : Type*}
    [DecidableEq V]
    [Fintype V]
    (M : Multiset (Sym2 V)) :
    (∑ v : V, (M.map (smult v)).sum) =
      2 * M.card := by
  induction M using Multiset.induction_on with
  | empty =>
    simp
  | cons s M ih =>
    simp only [Multiset.map_cons,
      Multiset.sum_cons, Multiset.card_cons,
      Finset.sum_add_distrib]
    rw [sum_smult_eq_two, ih]
    omega

/-! ### Multiset partitions -/

/-- Partitioning a multiset according to a function
into a finite type preserves its total cardinality. -/
lemma sum_color_card
    {A E : Type*}
    [DecidableEq E]
    [Fintype E]
    (color : A → E)
    (M : Multiset A) :
    (∑ e : E, (M.filter fun p => color p = e).card) =
      M.card := by
  induction M using Multiset.induction_on with
  | empty =>
    simp
  | cons p M ih =>
    rw [Multiset.card_cons]
    calc
      (∑ e : E,
        ((p ::ₘ M).filter fun q => color q = e).card) =
          ∑ e : E,
            ((if color p = e then 1 else 0) +
              (M.filter fun q => color q = e).card) := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : color p = e
        · simp [Multiset.filter_cons, he, Nat.add_comm]
        · simp [Multiset.filter_cons, he]
      _ =
          (∑ e : E, (if color p = e then 1 else 0)) +
          (∑ e : E,
            (M.filter fun q => color q = e).card) := by
        rw [Finset.sum_add_distrib]
      _ = M.card + 1 := by
        rw [ih]
        simp [eq_comm, Nat.add_comm]

/-! ### Local constraint systems -/

structure LCS where
  T : Type
  E : Type
  [fT : Fintype T]
  [fE : Fintype E]
  [dT : DecidableEq T]
  [dE : DecidableEq E]
  ends : E → Sym2 T
  Q : T → Finset (E → ℕ)
  supported : ∀ (t : T) (q : E → ℕ),
    q ∈ Q t → ∀ e : E, q e ≠ 0 → t ∈ ends e

attribute [instance] LCS.fT LCS.fE LCS.dT LCS.dE

namespace LCS

variable (L : LCS)

/-- Maximum incidence degree permitted by the local
constraint system. -/
noncomputable def Delta : ℕ :=
  Finset.sup Finset.univ fun t : L.T =>
    (L.Q t).sup fun q => ∑ e : L.E, q e

/-- A vertex type together with an admissible
local incidence vector. -/
def Profile : Type :=
  Σ t : L.T, {q : L.E → ℕ // q ∈ L.Q t}

/-- The set of admissible typed profiles is finite. -/
noncomputable instance profileFintype :
    Fintype L.Profile := by
  unfold Profile
  infer_instance

/-- Equality of admissible typed profiles is decidable. -/
noncomputable instance profileDecidableEq :
    DecidableEq L.Profile :=
  Classical.decEq _

end LCS

/-! ### Typed multigraphs -/

variable {L : LCS}

structure TGraph (L : LCS) (V : Type*) where
  typing : V → L.T
  edges : Multiset (L.E × Sym2 V)

namespace TGraph

variable {V : Type*}
  [DecidableEq V]
  [Fintype V]
  (G : TGraph L V)

/-- Incidence count of a given colour at a vertex.
Loops contribute two incidences. -/
def inc (e : L.E) (v : V) : ℕ :=
  ((G.edges.filter fun p => p.1 = e).map
    fun p => smult v p.2).sum

/-- Local incidence profile of a vertex. -/
def profile (v : V) : L.E → ℕ :=
  fun e => G.inc e v

/-- Total incidence degree of a vertex. -/
noncomputable def deg (v : V) : ℕ :=
  ∑ e : L.E, G.inc e v

/-- An edge is legal when its endpoint types agree
with the prescribed endpoint types of its colour. -/
def LegalEdge (p : L.E × Sym2 V) : Prop :=
  Sym2.map G.typing p.2 = L.ends p.1

/-- Simplicity across all colours:
no loops and no repeated unordered vertex pairs. -/
def IsSimple : Prop :=
  (G.edges.map Prod.snd).Nodup ∧
    ∀ p ∈ G.edges, ¬ p.2.IsDiag

/-- Adjacency in the underlying simple graph. -/
def Adj (u v : V) : Prop :=
  u ≠ v ∧ ∃ p ∈ G.edges, p.2 = s(u, v)

instance : DecidableRel (G.Adj) := by
  intro u v
  unfold Adj
  infer_instance

/-- Connectivity of the underlying simple graph. -/
def Connected : Prop :=
  (SimpleGraph.mk (fun u v => G.Adj u v)
      (by
        intro u v h
        refine ⟨h.1.symm, ?_⟩
        obtain ⟨p, hp, hpe⟩ := h.2
        exact ⟨p, hp, by
          rw [hpe]
          exact Sym2.eq_swap⟩)
      (by
        intro v h
        exact h.1 rfl)).Connected

/-- An admissible graph is nonempty, simple,
legally typed, and satisfies all local constraints. -/
def Admissible : Prop :=
  Nonempty V ∧
    G.IsSimple ∧
    (∀ p ∈ G.edges, G.LegalEdge p) ∧
    ∀ v : V, G.profile v ∈ L.Q (G.typing v)

/-! ### Degree bounds -/

/-- Every graph whose vertex profiles are admissible
has incidence degree bounded by Delta.

Simplicity is not required: this also applies to the
intermediate multigraphs of the switching argument. -/
lemma deg_le_Delta
    (hprofile : ∀ w : V,
      G.profile w ∈ L.Q (G.typing w))
    (v : V) :
    G.deg v ≤ L.Delta := by
  unfold LCS.Delta
  calc
    G.deg v =
        ∑ e : L.E, G.profile v e := rfl
    _ ≤ (L.Q (G.typing v)).sup
        (fun q => ∑ e : L.E, q e) :=
      Finset.le_sup (hprofile v)
    _ ≤ Finset.sup Finset.univ
        (fun t : L.T =>
          (L.Q t).sup
            (fun q => ∑ e : L.E, q e)) := by
      exact Finset.le_sup
        (f := fun t : L.T =>
          (L.Q t).sup
            (fun q => ∑ e : L.E, q e))
        (Finset.mem_univ (G.typing v))

/-! ### Handshake identities -/

/-- Handshake lemma for a fixed edge colour.

Every edge contributes exactly two incidences,
including loops. No simplicity or legality
assumptions are required. -/
lemma handshake_color (e : L.E) :
    (∑ v : V, G.inc e v) =
      2 * (G.edges.filter fun p => p.1 = e).card := by
  unfold inc
  let M : Multiset (Sym2 V) :=
    (G.edges.filter fun p => p.1 = e).map Prod.snd
  have h := sum_smult_multiset M
  simpa [M, Multiset.map_map, Function.comp_def] using h

/-- The colour classes partition the edge multiset. -/
lemma sum_edge_color_card :
    (∑ e : L.E,
      (G.edges.filter fun p => p.1 = e).card) =
        G.edges.card := by
  exact sum_color_card Prod.fst G.edges

/-- Global handshake lemma.

The sum of vertex degrees equals twice the
total number of edges, counted with multiplicity.

This identity holds for arbitrary typed multigraphs,
including graphs with loops and parallel edges. -/
lemma handshake :
    (∑ v : V, G.deg v) = 2 * G.edges.card := by
  classical
  unfold deg
  rw [Finset.sum_comm]
  simp only [G.handshake_color]
  rw [← Finset.mul_sum]
  rw [G.sum_edge_color_card]

end TGraph

/-! ### Histograms and realizability -/

/-- A histogram records the number of vertices
having each admissible typed incidence profile. -/
def Histogram (L : LCS) : Type :=
  L.Profile → ℕ

/-- Histogram of a typed graph. -/
noncomputable def hist
    {V : Type*}
    [DecidableEq V]
    [Fintype V]
    (G : TGraph L V) :
    Histogram L :=
  fun p =>
    (Finset.univ.filter fun v : V =>
      G.typing v = p.1 ∧
      G.profile v = (p.2 : L.E → ℕ)).card

/-- The histogram of a graph with admissible
vertex profiles counts every vertex exactly once.

No simplicity, connectivity or edge legality
assumptions are required. -/
lemma hist_sum
    {V : Type*}
    [DecidableEq V]
    [Fintype V]
    (G : TGraph L V)
    (hprofile : ∀ v : V,
      G.profile v ∈ L.Q (G.typing v)) :
    (∑ p : L.Profile, hist G p) =
      Fintype.card V := by
  classical

  let f : V → L.Profile :=
    fun v =>
      ⟨G.typing v, ⟨G.profile v, hprofile v⟩⟩

  have hf (v : V) (p : L.Profile) :
      f v = p ↔
        G.typing v = p.1 ∧
        G.profile v = (p.2 : L.E → ℕ) := by
    constructor
    · intro h
      subst p
      exact ⟨rfl, rfl⟩
    · intro h
      rcases p with ⟨t, ⟨q, hq⟩⟩
      rcases h with ⟨ht, hq'⟩
      change G.typing v = t at ht
      change G.profile v = q at hq'
      subst t
      subst q
      rfl

  calc
    (∑ p : L.Profile, hist G p) =
        ∑ p : L.Profile,
          (Finset.univ.filter
            fun v : V => f v = p).card := by
      apply Finset.sum_congr rfl
      intro p _
      unfold hist
      apply congrArg Finset.card
      ext v
      simp only [Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact (hf v p).symm
    _ = Fintype.card V := by
      have h := sum_color_card f
        (Finset.univ : Finset V).val
      simpa using h

/-- A histogram is realizable when it is the histogram
of a connected admissible finite graph. -/
def Realizable (L : LCS) (h : Histogram L) : Prop :=
  ∃ (n : ℕ) (G : TGraph L (Fin n)),
    G.Admissible ∧
    G.Connected ∧
    hist G = h

/-- The arithmetic spectrum of a local constraint system. -/
def spectrum (L : LCS) : Set (Histogram L) :=
  {h | Realizable L h}

/-! ### Axiom audit -/

#print axioms smult_mk
#print axioms smult_le_two
#print axioms smult_eq_zero_iff
#print axioms sum_smult_eq_two
#print axioms sum_smult_multiset
#print axioms sum_color_card
#print axioms TGraph.deg_le_Delta
#print axioms TGraph.handshake_color
#print axioms TGraph.sum_edge_color_card
#print axioms TGraph.handshake
#print axioms hist_sum

end ConnectedSpectra
