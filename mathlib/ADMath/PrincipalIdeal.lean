import ADMath.PrincipalSlice
import ADMath.SliceTransfer
import ADMath.GradedPieces
import ADMath.PaperStatement

/-! An unconditional Fischer gradient and Hilbert commutator estimate for
principal homogeneous ideals. The scalar derivative inequality is applied
on every complex coordinate slice, including identically zero slices. -/
noncomputable section
open MvPolynomial
namespace ADMath.PrincipalIdeal
open CompletedQuotient
open scoped ADMath.CompletedQuotient
variable {d D : ℕ}

theorem fischer_product_bound (f g : Poly d) :
    (∑ i, fischerSq (pderiv i f * g)) ≤ (d:ℝ) * (f.totalDegree:ℝ)^2 * fischerSq (f*g) := by
  calc
    _ ≤ ∑ _ : Fin d, (f.totalDegree:ℝ)^2 * fischerSq (f*g) :=
      Finset.sum_le_sum (fun i _ => SliceTransfer.coordinate_bound PrincipalSlice.derivative_gaussian_bound f g i)
    _ = _ := by simp [mul_assoc]

theorem gradient {f : Poly d} (hf : f.IsHomogeneous D) :
    GradientEstimate (Ideal.span {f}) := by
  classical
  apply GradientTail.gradientEstimate_of_tail (K := D)
  refine ⟨(d:ℝ)*(f.totalDegree:ℝ)^2,by positivity,?_⟩
  intro n hn h hi hh
  obtain ⟨g,eq⟩ := Ideal.mem_span_singleton.mp hi
  let q := homogeneousComponent (n+1-D) g
  have hrepr : h = f*q := by
    simpa only [if_pos (by omega : D ≤ n+1)] using GradedPieces.component_decomposition (n+1) D hf hh eq.symm
  have hq := homogeneousComponent_isHomogeneous (n+1-D) g
  refine ⟨fun i => f*pderiv i q,fun i => ⟨Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)),?_⟩,?_⟩
  · have hder := hq.pderiv (i := i)
    apply (show D+(n+1-D-1)=n by omega) ▸ hf.mul hder
  · have eqi (i : Fin d) : pderiv i h - f*pderiv i q = pderiv i f * q := by
      rw [hrepr,pderiv_mul]; ring
    simp_rw [eqi]
    rw [hrepr]
    exact fischer_product_bound f q

theorem paper_principal {f : Poly d} (hf : f.IsHomogeneous D) (proper : Ideal.span {f} ≠ ⊤) :
    let I := Ideal.span {f}
    (HasDimension I 0 → FiniteDimensional ℂ (quotient I)) ∧
    ∀ m : ℕ, 0 < m → HasDimension I m → ∀ i j : Fin d,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, approxNumber (commutator I i j) k ≤ C * ((k:ℝ)+1)^(-1/(m:ℝ))) ∧
      ∀ p : ℝ, (m:ℝ) < p → Summable (fun k => (approxNumber (commutator I i j) k)^p) := by
  have graded := GradedPieces.graded_principal hf
  refine ⟨finite_quotient_of_dim_zero graded proper,?_⟩
  intro m hm dimI i j
  obtain ⟨R,rep⟩ := exists_compression graded
  have weak := AffineGrowth.weakEndpoint_of_ideal_gradient hm proper graded dimI rep (gradient hf)
  exact ⟨weak_completed graded rep weak i j, fun p hp =>
    strong_completed graded rep ((Nat.cast_pos.mpr hm).trans hp) (strongSchatten_of_weakEndpoint hm weak hp) i j⟩

#print axioms fischer_product_bound
#print axioms gradient
#print axioms paper_principal
end ADMath.PrincipalIdeal
