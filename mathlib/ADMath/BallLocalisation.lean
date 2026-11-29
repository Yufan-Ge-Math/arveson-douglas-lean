import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! The scale and ball integration steps in Sections 3 and 4. -/
noncomputable section
namespace ADMath.BallLocalisation
open MeasureTheory Set Metric
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ]

/-- Integrating the local energy in either order gives the exact volume
of the set of admissible centers, even when the volume varies with z. -/
theorem ball_integral (b : ℝ) (h : X → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ y, ∫⁻ z in ball y b, h z ∂μ ∂μ) = ∫⁻ z, μ (ball z b) * h z ∂μ := by
  classical
  let F (y z : X) : ℝ≥0∞ := if dist z y < b then h z else 0
  have meas : Measurable (Function.uncurry F) := by
    exact (hh.comp measurable_snd).ite
      (measurableSet_lt (continuous_snd.dist continuous_fst).measurable measurable_const)
      measurable_const
  have first (y : X) : (∫⁻ z, F y z ∂μ) = ∫⁻ z in ball y b, h z ∂μ := by
    exact lintegral_indicator (f := h) (μ := μ) (s := ball y b) isOpen_ball.measurableSet
  have second (z : X) : (∫⁻ y, F y z ∂μ) = μ (ball z b) * h z := by
    have eqn (y : X) : F y z = (ball z b).indicator (fun _ => h z) y := by
      simp only [F, Set.indicator_apply, mem_ball, dist_comm z y]
    simp_rw [eqn]
    rw [lintegral_indicator isOpen_ball.measurableSet, setLIntegral_const, mul_comm]
  simpa only [first,second] using lintegral_lintegral_swap (μ := μ) (ν := μ) meas.aemeasurable

/-- Submean supplies the first bound and volume growth supplies the second.
Their respective scale factors now multiply in an integral on the whole space. -/
theorem local_energy (b : ℝ) (v h : X → ℝ≥0∞) (hh : Measurable h)
    (A B : ℝ≥0∞) (hA : A ≠ ∞) (point : ∀ y, v y ≤ A * ∫⁻ z in ball y b, h z ∂μ)
    (volume : ∀ z, μ (ball z b) ≤ B) :
    (∫⁻ y, v y ∂μ) ≤ (A*B) * ∫⁻ z, h z ∂μ := by
  calc
    _ ≤ ∫⁻ y, A * ∫⁻ z in ball y b, h z ∂μ ∂μ := lintegral_mono point
    _ = A * ∫⁻ z, μ (ball z b) * h z ∂μ := by
      rw [lintegral_const_mul' _ _ hA, ball_integral μ b h hh]
    _ ≤ A * ∫⁻ z, B * h z ∂μ :=
      mul_le_mul_left' (lintegral_mono fun z => mul_le_mul_right' (volume z) _) _
    _ = _ := by rw [lintegral_const_mul B hh, mul_assoc]

/-- Norm of the standard affine frame of O(k) at [1:rζ], in exponential
coordinates for the real power.  The Gaussian lower bound is uniform in n. -/
theorem frame_bounds (R z : ℝ) {k n : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    let r := R / Real.sqrt n
    let weight := Real.exp (-((k:ℝ)/2) * Real.log (1 + r^2*z^2))
    Real.exp (-(R^2*z^2/2)) ≤ weight ∧ weight ≤ 1 := by
  dsimp only
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have poslog : 0 ≤ Real.log (1+(R/Real.sqrt n)^2*z^2) :=
    Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have lbound := Real.log_le_sub_one_of_pos (show 0 < 1+(R/Real.sqrt n)^2*z^2 by positivity)
  have rescale : (n:ℝ) * ((R / Real.sqrt n)^2*z^2) = R^2*z^2 := by
    rw [div_pow, Real.sq_sqrt pos.le]; field_simp
  constructor
  · apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left lbound (Nat.cast_nonneg (α := ℝ) k)
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (k:ℝ) ≤ n)
      (mul_nonneg (sq_nonneg (R / Real.sqrt n)) (sq_nonneg z))
    nlinarith only [h₁, h₂, rescale]
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) poslog)

#print axioms ball_integral
#print axioms local_energy
#print axioms frame_bounds
end ADMath.BallLocalisation
