import ADMath.Differentiation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The passage from the local coefficient metric to Fischer energy in
Proposition 5.1. The two sphere moment identities and the weighted lift
are hypotheses; the degree cancellation and integration are proved. -/
noncomputable section
namespace ADMath.IntegratedLift
open MeasureTheory

/-- s is the complex dimension of projective space. -/
def sphereFactor (s k : ℕ) : ℝ := ((k+s).factorial : ℝ) / (s.factorial : ℝ)

theorem sphereFactor_succ (s k : ℕ) :
    sphereFactor s (k+1) = ((k:ℝ)+s+1) * sphereFactor s k := by
  unfold sphereFactor
  rw [show k+1+s = (k+s)+1 by omega, Nat.factorial_succ]
  push_cast
  ring

theorem integrated_generator_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {d k n s : ℕ} (h : Poly d) (f a : Fin k → Poly d)
    (v u q : X → ℝ) (vint : Integrable v μ) (uint : Integrable u μ)
    {D C R : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (pointwise : ∀ x, v x ≤ (D^2 / (R / Real.sqrt ((n:ℝ)+1))^2) * u x)
    (weighted_lift : (∫ x, u x ∂μ) ≤ C * ∫ x, q x ∂μ)
    (derivative_moments : (∑ i : Fin d, fischerSq (generatorDerivative f a i)) =
      sphereFactor s n * ∫ x, v x ∂μ)
    (input_moment : fischerSq h = sphereFactor s (n+1) * ∫ x, q x ∂μ)
    (qnonneg : ∀ x, 0 ≤ q x) :
    (∑ i : Fin d, fischerSq (generatorDerivative f a i)) ≤ (D^2 / R^2 * C) * fischerSq h := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hsqrt : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.2 hn
  have rescale : D^2 / (R / Real.sqrt ((n:ℝ)+1))^2 = (D^2 / R^2) * ((n:ℝ)+1) := by
    rw [div_pow, Real.sq_sqrt hn.le]
    field_simp
  set A : ℝ := D^2 / R^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have point (x : X) : v x ≤ (A*((n:ℝ)+1)) * u x := rescale ▸ pointwise x
  have integral_bound := integral_mono vint (uint.const_mul (A*((n:ℝ)+1))) point
  rw [integral_const_mul] at integral_bound
  have hF : 0 ≤ sphereFactor s n := by unfold sphereFactor; positivity
  have hq : 0 ≤ ∫ x, q x ∂μ := integral_nonneg qnonneg
  rw [derivative_moments, input_moment, sphereFactor_succ]
  calc
    _ ≤ sphereFactor s n * ((A*((n:ℝ)+1)) * (C * ∫ x, q x ∂μ)) :=
      mul_le_mul_of_nonneg_left (integral_bound.trans
        (mul_le_mul_of_nonneg_left weighted_lift (mul_nonneg hA hn.le))) hF
    _ = (A*C) * (sphereFactor s n * (∫ x, q x ∂μ)) * ((n:ℝ)+1) := by ring
    _ ≤ (A*C) * (sphereFactor s n * (∫ x, q x ∂μ)) * ((n:ℝ)+s+1) :=
      mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) s])
        (mul_nonneg (mul_nonneg hA hC) (mul_nonneg hF hq))
    _ = _ := by dsimp [A]; ring

#print axioms sphereFactor_succ
#print axioms integrated_generator_bound
end ADMath.IntegratedLift
