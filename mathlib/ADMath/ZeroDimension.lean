import ADMath.Orthogonality
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.KrullDimension.Zero

/-! Zero-dimensional affine quotients and the polynomial DA quotient core. -/

noncomputable section
namespace ADMath

/-- A proper affine complex algebra of Krull dimension zero is finite-dimensional
as a complex vector space. Neither reducedness nor homogeneity is needed. -/
theorem zero_dimension_quotient_finite {d : ℕ} {I : Ideal (Poly d)}
    (hproper : I ≠ ⊤) (hdim : HasDimension I 0) :
    FiniteDimensional ℂ (Poly d ⧸ I) := by
  letI : Nontrivial (Poly d ⧸ I) := Ideal.Quotient.nontrivial hproper
  letI : Algebra.FiniteType ℂ (Poly d) := Algebra.FiniteType.mvPolynomial ℂ (Fin d)
  apply (Module.finite_iff_krullDimLE_zero ℂ (Poly d ⧸ I)).mpr
  apply ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr
  simpa [HasDimension] using hdim

private theorem daPair_scalar_left {d : ℕ} (c : ℂ) (f g : Poly d) :
    daPair (c • f) g = c * daPair f g := by
  classical
  by_cases hc : c = 0
  · simp [hc, daPair]
  · simp [daPair, MvPolynomial.support_smul_eq hc, Finset.mul_sum, mul_assoc]

/-- The polynomial vectors orthogonal to the ideal form a complex subspace. -/
def polynomialQuotientCore {d : ℕ} (I : Ideal (Poly d)) : Submodule ℂ (Poly d) where
  carrier := {f | InQuotientCore I f}
  zero_mem' := by intro g _; simp [daPair]
  add_mem' := by
    intro f g hf hg h hh
    rw [daPair_add_left, hf h hh, hg h hh, add_zero]
  smul_mem' := by
    intro c f hf g hg
    rw [daPair_scalar_left, hf g hg, mul_zero]

/-- Sending an orthogonal representative to its coset gives a linear map. -/
def coreToAlgebraicQuotient {d : ℕ} (I : Ideal (Poly d)) :
    polynomialQuotientCore I →ₗ[ℂ] (Poly d ⧸ I) :=
  (Ideal.Quotient.mkₐ ℂ I).toLinearMap.comp (polynomialQuotientCore I).subtype

theorem coreToAlgebraicQuotient_injective {d : ℕ} (I : Ideal (Poly d)) :
    Function.Injective (coreToAlgebraicQuotient I) := by
  intro x y h
  change Ideal.Quotient.mk I x.val = Ideal.Quotient.mk I y.val at h
  exact Subtype.ext (quotient_rep_unique (f := x.val) x.property y.property
    (by simp) (Ideal.Quotient.eq.mp h))

/-- Gradedness ensures that the coset of each polynomial has an orthogonal
representative which is again a polynomial. -/
theorem coreToAlgebraicQuotient_surjective {d : ℕ} {I : Ideal (Poly d)}
    (hI : GradedIdeal I) : Function.Surjective (coreToAlgebraicQuotient I) := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, ⟨hq, hfq⟩, _⟩ := polynomial_core_representative hI f
  refine ⟨⟨q, hq⟩, ?_⟩
  change Ideal.Quotient.mk I q = Ideal.Quotient.mk I f
  exact (Ideal.Quotient.eq.mpr hfq).symm

theorem zero_dimension_core_finite {d : ℕ} {I : Ideal (Poly d)}
    (hproper : I ≠ ⊤) (hdim : HasDimension I 0) :
    FiniteDimensional ℂ (polynomialQuotientCore I) := by
  letI := zero_dimension_quotient_finite hproper hdim
  exact FiniteDimensional.of_injective _ (coreToAlgebraicQuotient_injective I)

#print axioms zero_dimension_quotient_finite
#print axioms coreToAlgebraicQuotient_injective
#print axioms coreToAlgebraicQuotient_surjective
#print axioms zero_dimension_core_finite

end ADMath
