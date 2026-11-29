import ADMath.Statement
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Sequences

/-! Finiteness for monomial ideals with a prescribed standard-monomial count. -/

noncomputable section
open Filter MvPolynomial
open scoped Topology
namespace ADMath.IdealLimits

abbrev term {d : ℕ} (a : Exponent d) : Poly d := monomial a 1

def IsMonomialIdeal {d : ℕ} (I : Ideal (Poly d)) : Prop :=
  ∃ S : Set (Exponent d), I = Ideal.span (term '' S)

private def degreeBound (d n : ℕ) : Finset (Exponent d) :=
  (Finsupp.finite_of_degree_le (σ := Fin d) n).toFinset

/-- Standard monomials of precisely degree n in the quotient by I. -/
def standardLayer {d : ℕ} (I : Ideal (Poly d)) (n : ℕ) : Finset (Exponent d) := by
  classical
  exact (degreeBound d n).filter (fun a => a.degree = n ∧ term a ∉ I)

private theorem mem_standardLayer {d n : ℕ} {I : Ideal (Poly d)} {a : Exponent d} :
    a ∈ standardLayer I n ↔ a.degree = n ∧ term a ∉ I := by
  classical
  simp [standardLayer, degreeBound]
  omega

/-- The polynomials which eventually belong to all the ideals form an ideal. -/
def eventualIdeal {d : ℕ} (J : ℕ → Ideal (Poly d)) : Ideal (Poly d) where
  carrier := {p | ∀ᶠ k in atTop, p ∈ J k}
  zero_mem' := Eventually.of_forall (fun k => (J k).zero_mem)
  add_mem' := fun hp hq => (hp.and hq).mono (fun k h => (J k).add_mem h.1 h.2)
  smul_mem' := fun c _ hp => hp.mono (fun k h => (J k).smul_mem c h)

/-- In a Noetherian polynomial ring, finitely many polynomial witnesses give
a single index after which the entire eventual ideal is contained in J k. -/
theorem eventually_contains_limit {d : ℕ} (J : ℕ → Ideal (Poly d)) :
    ∀ᶠ k in atTop, eventualIdeal J ≤ J k := by
  obtain ⟨s, hs⟩ := (isNoetherianRing_iff_ideal_fg (Poly d)).mp inferInstance (eventualIdeal J)
  have he : ∀ᶠ k in atTop, ∀ p ∈ s, p ∈ J k := by
    apply (eventually_all_finset s).mpr
    intro p hp
    change p ∈ eventualIdeal J
    rw [← hs]
    exact Ideal.subset_span hp
  filter_upwards [he] with k hk
  rw [← hs, Ideal.span_le]
  exact hk

/-- Pointwise eventual stabilization of each monomial membership bit. -/
def StabilizesOnTerms {d : ℕ} (J : ℕ → Ideal (Poly d)) : Prop :=
  ∀ a : Exponent d, (∀ᶠ k in atTop, term a ∈ J k) ∨ (∀ᶠ k in atTop, term a ∉ J k)

theorem eventually_standardLayer_eq {d : ℕ} {J : ℕ → Ideal (Poly d)}
    (hst : StabilizesOnTerms J) (n : ℕ) :
    ∀ᶠ k in atTop, standardLayer (J k) n = standardLayer (eventualIdeal J) n := by
  classical
  have hp (a : Exponent d) : ∀ᶠ k in atTop, (term a ∈ J k ↔ term a ∈ eventualIdeal J) := by
    rcases hst a with ha | ha
    · exact ha.mono fun _ h => iff_of_true h ha
    · have hn : term a ∉ eventualIdeal J := fun h => (ha.and h).exists.elim fun _ e => e.1 e.2
      exact ha.mono fun _ h => iff_of_false h hn
  filter_upwards [(eventually_all_finset (degreeBound d n)).mpr (fun a _ => hp a)] with k hk
  ext a
  unfold standardLayer
  by_cases ha : a ∈ degreeBound d n
  · simp [ha, hk a ha]
  · simp [ha]

/-- If standard-monomial counts in every degree are fixed, pointwise
membership stabilization implies simultaneous stabilization of the ideals. -/
theorem eventually_equal_of_fixed_counts {d : ℕ} {J : ℕ → Ideal (Poly d)} {H : ℕ → ℕ}
    (hmon : ∀ k, IsMonomialIdeal (J k))
    (hcounts : ∀ k n, (standardLayer (J k) n).card = H n)
    (hst : StabilizesOnTerms J) :
    ∀ᶠ k in atTop, J k = eventualIdeal J := by
  have hlim (n : ℕ) : (standardLayer (eventualIdeal J) n).card = H n := by
    obtain ⟨k, hk⟩ := (eventually_standardLayer_eq hst n).exists
    exact hk ▸ hcounts k n
  filter_upwards [eventually_contains_limit J] with k hk
  have heq (n : ℕ) : standardLayer (J k) n = standardLayer (eventualIdeal J) n := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨hdeg, hnot⟩ := mem_standardLayer.mp ha
      exact mem_standardLayer.mpr ⟨hdeg, fun h => hnot (hk h)⟩
    · rw [hlim, hcounts]
  apply le_antisymm _ hk
  obtain ⟨S, hS⟩ := hmon k
  rw [hS, Ideal.span_le]
  rintro _ ⟨a, ha, rfl⟩
  by_contra hn
  have h : a ∈ standardLayer (eventualIdeal J) a.degree := mem_standardLayer.mpr ⟨rfl, hn⟩
  rw [← heq a.degree] at h
  apply (mem_standardLayer.mp h).2
  rw [hS]
  exact Ideal.subset_span ⟨a, ha, rfl⟩

#print axioms eventually_contains_limit
#print axioms eventually_equal_of_fixed_counts

/-- Diagonal extraction on the countable set of monomials. -/
theorem exists_stabilizing_subsequence {d : ℕ} (J : ℕ → Ideal (Poly d)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StabilizesOnTerms (J ∘ φ) := by
  classical
  letI : Countable (Exponent d) :=
    Function.Injective.countable (f := fun a : Exponent d => (a : Fin d → ℕ)) DFunLike.coe_injective
  let bits (k : ℕ) (a : Exponent d) : Fin 2 := if term a ∈ J k then 1 else 0
  obtain ⟨b, φ, hφ, hb⟩ := CompactSpace.tendsto_subseq bits
  refine ⟨φ, hφ, fun a => ?_⟩
  have ha := (tendsto_pi_nhds.mp hb) a
  have hs : ∀ᶠ k in atTop, bits (φ k) a = b a :=
    ha (isOpen_discrete ({b a} : Set (Fin 2)) |>.mem_nhds (Set.mem_singleton _))
  by_cases h : b a = 1
  · left
    filter_upwards [hs] with k hk
    by_contra hn
    change term a ∉ J (φ k) at hn
    simp [bits, hn, h] at hk
  · right
    filter_upwards [hs] with k hk
    intro hm
    change term a ∈ J (φ k) at hm
    exact h (by simpa [bits, hm] using hk.symm)

/-- In finitely many variables there are only finitely many monomial ideals
with any prescribed standard-monomial counts, simultaneously in all degrees. -/
theorem finite_monomial_ideals_of_fixed_counts (d : ℕ) (H : ℕ → ℕ) :
    {I : Ideal (Poly d) | IsMonomialIdeal I ∧ ∀ n, (standardLayer I n).card = H n}.Finite := by
  classical
  let F := {I : Ideal (Poly d) | IsMonomialIdeal I ∧ ∀ n, (standardLayer I n).card = H n}
  change F.Finite
  by_contra hinf
  let e : ℕ ↪ F := Set.Infinite.natEmbedding F hinf
  let J (k : ℕ) : Ideal (Poly d) := (e k).val
  obtain ⟨φ, hφ, hst⟩ := exists_stabilizing_subsequence J
  have he := eventually_equal_of_fixed_counts (H := H) (fun k => (e (φ k)).property.1)
    (fun k => (e (φ k)).property.2) hst
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  have hsame : J (φ N) = J (φ (N+1)) := (hN N le_rfl).trans (hN (N+1) (by omega)).symm
  have heq : N = N+1 := hφ.injective (e.injective (Subtype.ext hsame))
  omega

#print axioms exists_stabilizing_subsequence
#print axioms finite_monomial_ideals_of_fixed_counts

private theorem term_span_iff {d : ℕ} {a : Exponent d} {S : Set (Exponent d)} :
    term a ∈ Ideal.span (term '' S) ↔ ∃ b ∈ S, b ≤ a := by
  classical
  simp [term, mem_ideal_span_monomial_image, support_monomial]

private theorem monomial_ideal_mem_iff {d : ℕ} {I : Ideal (Poly d)}
    (hI : IsMonomialIdeal I) (f : Poly d) :
    f ∈ I ↔ ∀ a ∈ f.support, term a ∈ I := by
  obtain ⟨S, rfl⟩ := hI
  simp_rw [term_span_iff]
  exact mem_ideal_span_monomial_image

/-- The degree-n source space S_n and the ideal slice I ∩ S_n,
with the latter regarded as a submodule of the former. -/
abbrev degreeSpace (d n : ℕ) := homogeneousSubmodule (Fin d) ℂ n

def idealSlice {d : ℕ} (I : Ideal (Poly d)) (n : ℕ) :
    Submodule ℂ (degreeSpace d n) :=
  (I.restrictScalars ℂ).comap (degreeSpace d n).subtype

/-- The value of the usual Hilbert function dim_C(S_n / (I ∩ S_n)). -/
def hilbertValue {d : ℕ} (I : Ideal (Poly d)) (n : ℕ) : ℕ :=
  Module.finrank ℂ ((degreeSpace d n) ⧸ idealSlice I n)

private def standardCoefficients {d : ℕ} (I : Ideal (Poly d)) (n : ℕ) :
    degreeSpace d n →ₗ[ℂ] (↥(standardLayer I n) → ℂ) where
  toFun f a := coeff a.val f.val
  map_add' x y := by funext a; simp
  map_smul' r f := by funext a; simp

private theorem ker_standardCoefficients {d : ℕ} {I : Ideal (Poly d)}
    (hI : IsMonomialIdeal I) (n : ℕ) :
    LinearMap.ker (standardCoefficients I n) = idealSlice I n := by
  ext f
  change (fun a : ↥(standardLayer I n) => coeff a.val f.val) = 0 ↔ f.val ∈ I
  rw [monomial_ideal_mem_iff hI]
  constructor
  · intro h a ha
    by_contra hn
    have hdeg : a.degree = n := by
      simpa [Finsupp.degree_eq_weight_one] using f.property (mem_support_iff.mp ha)
    let b : ↥(standardLayer I n) := ⟨a, mem_standardLayer.mpr ⟨hdeg, hn⟩⟩
    exact (mem_support_iff.mp ha) (congrFun h b)
  · intro h
    funext a
    by_contra hn
    exact (mem_standardLayer.mp a.property).2 (h a.val (mem_support_iff.mpr hn))

private theorem surjective_standardCoefficients {d : ℕ} (I : Ideal (Poly d)) (n : ℕ) :
    Function.Surjective (standardCoefficients I n) := by
  classical
  intro v
  let f : Poly d := ∑ a : ↥(standardLayer I n), monomial a.val (v a)
  have hf : f ∈ degreeSpace d n := (degreeSpace d n).sum_mem fun a _ =>
    isHomogeneous_monomial (v a) (mem_standardLayer.mp a.property).1
  refine ⟨⟨f, hf⟩, ?_⟩
  funext a
  change coeff a.val f = v a
  simp only [f, coeff_sum, coeff_monomial, Subtype.val_inj]
  simp

/-- The usual Hilbert function of a monomial quotient is its count of standard
monomials because their free coefficients identify the entire quotient slice. -/
theorem hilbertValue_eq_standard_count {d : ℕ} {I : Ideal (Poly d)}
    (hI : IsMonomialIdeal I) (n : ℕ) :
    hilbertValue I n = (standardLayer I n).card := by
  classical
  unfold hilbertValue
  rw [← ker_standardCoefficients hI n,
    ((standardCoefficients I n).quotKerEquivOfSurjective
      (surjective_standardCoefficients I n)).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem finite_monomial_ideals_of_hilbert_function (d : ℕ) (H : ℕ → ℕ) :
    {I : Ideal (Poly d) | IsMonomialIdeal I ∧ ∀ n, hilbertValue I n = H n}.Finite := by
  apply (finite_monomial_ideals_of_fixed_counts d H).subset
  rintro I ⟨hI, hH⟩
  exact ⟨hI, fun n => (hilbertValue_eq_standard_count hI n).symm.trans (hH n)⟩

#print axioms hilbertValue_eq_standard_count
#print axioms finite_monomial_ideals_of_hilbert_function

end ADMath.IdealLimits
