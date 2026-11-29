import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith

/-! The transverse metric before taking tensor powers in Section 3. -/
noncomputable section
namespace ADMath.Scaling
open scoped ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def proj (K : Submodule ℂ E) [CompleteSpace K] (x : E) : E := K.orthogonalProjection x

def transverse (K : Submodule ℂ E) [CompleteSpace K] (r : ℝ) (x : E) : E :=
  (r : ℂ) • (x - proj K x) + proj K x

theorem norm_sq (K : Submodule ℂ E) [CompleteSpace K] (r : ℝ) (x : E) :
    ‖transverse K r x‖ ^ 2 = r^2 * ‖x - proj K x‖^2 + ‖proj K x‖^2 := by
  have z : inner (𝕜 := ℂ) (x - proj K x) (proj K x) = 0 :=
    K.orthogonalProjection_inner_eq_zero x _ (K.orthogonalProjection x).property
  have zs : inner (𝕜 := ℂ) ((r : ℂ) • (x - proj K x)) (proj K x) = 0 := by
    rw [inner_smul_left, z, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ zs
  rw [norm_smul, Complex.norm_real] at h
  unfold transverse
  calc
    _ = (‖r‖ * ‖x - proj K x‖)^2 + ‖proj K x‖^2 := by simpa only [sq] using h
    _ = _ := by rw [mul_pow, Real.norm_eq_abs, sq_abs]

theorem scale_bounds (K : Submodule ℂ E) [CompleteSpace K] {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (x : E) :
    r * ‖x‖ ≤ ‖transverse K r x‖ ∧ ‖transverse K r x‖ ≤ ‖x‖ := by
  have h := norm_sq K r x
  have hunit := norm_sq K 1 x
  simp only [transverse, Complex.ofReal_one, one_smul, sub_add_cancel, one_pow, one_mul] at hunit
  have hs : r^2 ≤ 1 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1)]
  have hlow : (r * ‖x‖)^2 ≤ ‖transverse K r x‖^2 := by
    rw [mul_pow, hunit, h, mul_add]
    nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖proj K x‖)]
  have hhi : ‖transverse K r x‖^2 ≤ ‖x‖^2 := by
    rw [h, hunit]
    nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg ‖x - proj K x‖)]
  exact ⟨(sq_le_sq₀ (mul_nonneg hr (norm_nonneg _)) (norm_nonneg _)).mp hlow,
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hhi⟩

/-- If centers a distance comparable to r give projections a distance ≤ br,
their transverse metrics are comparable by a constant independent of r. -/
theorem nearby_center (K L : Submodule ℂ E) [CompleteSpace K] [CompleteSpace L]
    {r b : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hb : 0 ≤ b)
    (close : ∀ x : E, ‖proj L x - proj K x‖ ≤ (b*r) * ‖x‖) (x : E) :
    ‖transverse L r x‖ ≤ (1+b) * ‖transverse K r x‖ := by
  have diff : transverse L r x = transverse K r x +
      ((1-r:ℝ):ℂ) • (proj L x - proj K x) := by
    simp only [transverse, smul_sub, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    abel
  have gain : ‖((1-r:ℝ):ℂ) • (proj L x - proj K x)‖ ≤ b*‖transverse K r x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr1)]
    calc
      _ ≤ 1 * ‖proj L x - proj K x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (b*r)*‖x‖ := by simpa using close x
      _ = b*(r*‖x‖) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (scale_bounds K hr.le hr1 x).1 hb
  calc
    _ ≤ ‖transverse K r x‖ + ‖((1-r:ℝ):ℂ) • (proj L x - proj K x)‖ :=
      diff ▸ norm_add_le _ _
    _ ≤ _ := by linarith

#print axioms scale_bounds
#print axioms nearby_center
end ADMath.Scaling
