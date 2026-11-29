import ADMath.Statement
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The Fischer estimate for a coordinate hyperplane

These theorems use the concrete complex polynomials and the Fischer energy
from the manuscript statement. For h = f Xₖ use the correction
(∂ᵢ f) Xₖ. The remaining derivative is f in direction k and zero in all
other directions. Multiplication by Xₖ increases each factorial monomial
weight, so the estimate holds with constant one.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace ADMath

@[simp] theorem fischerSq_zero (d : ℕ) : fischerSq (0 : Poly d) = 0 := by
  simp [fischerSq]

theorem gradientEstimate_bot (d : ℕ) : GradientEstimate (⊥ : Ideal (Poly d)) := by
  refine ⟨0, le_rfl, ?_⟩
  intro n h hh _
  have h0 : h = 0 := hh
  subst h
  refine ⟨0, ?_, ?_⟩
  · intro i
    exact ⟨Ideal.zero_mem _, MvPolynomial.isHomogeneous_zero _ _ _⟩
  · simp

private theorem multiFactorial_le_add_single {d : ℕ} (a : Exponent d) (k : Fin d) :
    multiFactorial a ≤ multiFactorial (a + Finsupp.single k 1) := by
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro j _
  apply Nat.factorial_le
  exact Nat.le_add_right _ _

theorem fischerSq_le_mul_X {d : ℕ} (f : Poly d) (k : Fin d) :
    fischerSq f ≤ fischerSq (f * X k) := by
  classical
  simp only [fischerSq, support_mul_X, Finset.sum_map, addRightEmbedding_apply, coeff_mul_X]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
  exact_mod_cast multiFactorial_le_add_single a k

private theorem homogeneous_of_mul_X {d n : ℕ} {f : Poly d} {k : Fin d}
    (hf : (f * X k).IsHomogeneous (n + 1)) : f.IsHomogeneous n := by
  intro a ha
  have hn : coeff (a + Finsupp.single k 1) (f * X k) ≠ 0 := by simpa using ha
  have hw := hf hn
  simp only [map_add, Finsupp.weight_single, Pi.one_apply, one_smul, Nat.add_right_cancel_iff] at hw
  exact hw

theorem gradientEstimate_coordinate {d : ℕ} (k : Fin d) :
    GradientEstimate (Ideal.span ({X k} : Set (Poly d))) := by
  classical
  refine ⟨1, zero_le_one, ?_⟩
  intro n h hh hhom
  obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton'.mp hh
  have hf := homogeneous_of_mul_X hhom
  let v : Fin d → Poly d := fun i => pderiv i f * X k
  have herr (i : Fin d) : pderiv i (f * X k) - v i = if i = k then f else 0 := by
    by_cases h : i = k
    · subst i
      simp [v, pderiv_mul, mul_comm]
    · simp [v, pderiv_mul, mul_comm, h, pderiv_X_of_ne (Ne.symm h)]
  refine ⟨v, ?_, ?_⟩
  · intro i
    refine ⟨Ideal.mem_span_singleton'.mpr ⟨pderiv i f, rfl⟩, ?_⟩
    have hd : (pderiv i (f * X k)).IsHomogeneous n := by
      simpa using (hhom.pderiv (i := i))
    have hr : (if i = k then f else 0).IsHomogeneous n := by
      split
      · exact hf
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    have hv : v i = pderiv i (f * X k) - (if i = k then f else 0) := by
      rw [← herr i, sub_sub_cancel]
    rw [hv]
    exact hd.sub hr
  · simp_rw [herr]
    simp only [apply_ite fischerSq, fischerSq_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, one_mul]
    exact fischerSq_le_mul_X f k

end ADMath

#print axioms ADMath.gradientEstimate_bot
#print axioms ADMath.gradientEstimate_coordinate
