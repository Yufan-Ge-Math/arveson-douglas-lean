import ADMath.PolynomialSubmean
import ADMath.ProjectiveNeighborhoodVolume
import ADMath.UnitaryResolution

/-! The scalar, critically scaled L² submean estimate in arbitrary unitary
projective frames. Coordinate balls use the product sup norm. -/
noncomputable section
open Set Metric MeasureTheory MvPolynomial
open scoped BigOperators ENNReal ADMath.ProjectiveMeasure
namespace ADMath.ProjectiveSubmean
open SphereMoments SphereLift ProjectiveMeasure ProjectiveInvariance MovingTensorNorm
open ProjectiveChartVolume ProjectiveChartTransport ProjectiveNeighborhoodVolume
variable {s n : ℕ}

private def coefficient (U : Unitary s) (h : Poly (s+1)) : Poly s :=
  AffineChart.restrict s (ResolutionScaling.substitute (UnitaryResolution.coeffMatrix U) h)

private theorem coefficient_eval (U : Unitary s) (h : Poly (s+1)) (z : Fin s → ℂ) :
    eval z (coefficient U h) = eval (fun i => U (affineVec z) i) h := by
  rw [coefficient,ResolutionTensors.chart_eval]
  exact UnitaryResolution.eval_pull U (affineVec z) h

private theorem affine_sq (z : Fin s → ℂ) :
    ‖affineVec z‖^2 = 1 + ∑ i, ‖z i‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
  change ‖(1 : ℂ)‖^2 + (∑ i : Fin s, ‖z i‖^2) = _
  simp

private theorem coefficient_sq (U : Unitary s) {h : Poly (s+1)} (hh : h.IsHomogeneous n)
    (z : Fin s → ℂ) :
    ‖eval z (coefficient U h)‖^2 =
      (‖affineVec z‖^2)^n * descend (valueSq h) (chart U z) := by
  have hn := norm_ne_zero_iff.mpr (affine_ne z)
  have eq : affineVec z = (‖affineVec z‖ : ℂ) • (affineUnit z : Space s) := by
    rw [Complex.coe_smul]
    change _ = ‖affineVec z‖ • (‖affineVec z‖⁻¹ • affineVec z)
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
  rw [coefficient_eval,eq,map_smul,chart,rotate_hopf,descend_hopf (phase_valueSq hh)]
  change ‖eval (fun i => (‖affineVec z‖ : ℂ) * U (affineUnit z : Space s) i) h‖^2 = _
  rw [eval_scale hh,norm_mul,norm_pow, Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    mul_pow, ←pow_mul, Nat.mul_comm, pow_mul]
  rw [←eq]
  rfl

private theorem growth {r R : ℝ} (hs : (n:ℝ)*r^2 ≤ R^2)
    (z : Fin s → ℂ) (hz : ‖z‖ < r) :
    (‖affineVec z‖^2)^n ≤ Real.exp ((s:ℝ)*R^2) := by
  let t := ∑ i, ‖z i‖^2
  have ht : 0 ≤ t := Finset.sum_nonneg (fun i _ => sq_nonneg (‖z i‖))
  have bounds (i : Fin s) : ‖z i‖^2 ≤ r^2 :=
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hz.le)).mpr ((norm_le_pi_norm z i).trans hz.le)
  have b : t ≤ (s:ℝ)*r^2 := by
    simpa [t] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => bounds i)
  calc
    _ = (1+t)^n := by rw [affine_sq]
    _ ≤ (Real.exp t)^n := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) _
    _ = Real.exp ((n:ℝ)*t) := (Real.exp_nat_mul ..).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (n:ℝ)*((s:ℝ)*r^2) := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)
        _ = (s:ℝ)*((n:ℝ)*r^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

private theorem density_integral (g : (Fin s → ℂ) → ℝ) (r : ℝ) :
    (∫ z in ball 0 r, g z ∂chartMeasure s) = ∫ z in ball 0 r, weight z * g z := by
  rw [chartMeasure,setIntegral_withDensity_eq_setIntegral_toReal_smul
    ((continuous_weight s).measurable.ennreal_ofReal) (Filter.Eventually.of_forall (fun _ =>
      ENNReal.ofReal_lt_top)) _ isOpen_ball.measurableSet]
  simp only [ENNReal.toReal_ofReal (weight_pos _).le,smul_eq_mul]

/-- A homogeneous scalar section is controlled by its local Fubini–Study
square integral. For fixed R the explicit constant is uniform in the
degree, the radius, the center, and the choice of unitary coordinates. -/
theorem chart_submean (U : Unitary s) {h : Poly (s+1)} (hh : h.IsHomogeneous n)
    {r R : ℝ} (hr : r ≤ 1) (hs : (n:ℝ)*r^2 ≤ R^2) :
    lowerWeight s * (descend (valueSq h) (chart U 0) * volume.real (ball (0 : Fin s → ℂ) r)) ≤
      Real.exp ((s:ℝ)*R^2) *
        ∫ z in ball (0 : Fin s → ℂ) r, descend (valueSq h) (chart U z) ∂chartMeasure s := by
  let q := coefficient U h
  let g := fun z : Fin s → ℂ => descend (valueSq h) (chart U z)
  let E := Real.exp ((s:ℝ)*R^2)
  let B := ball (0 : Fin s → ℂ) r
  have c : Continuous g := ((continuous_descend (phase_valueSq hh) (continuous_valueSq h)).comp
    (continuous_rotateBase U)).comp ProjectiveAtlas.continuous_affine
  have nn (z) : 0 ≤ g z := by
    change 0 ≤ descend _ (hopf (rotate U (affineUnit z)))
    rw [descend_hopf (phase_valueSq hh)]
    exact sq_nonneg _
  have ci {f : (Fin s → ℂ) → ℝ} (hf : Continuous f) : IntegrableOn f B :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ r)).mono_set ball_subset_closedBall
  have cq : Continuous (fun z : Fin s → ℂ => ‖eval z q‖^2) := by
    simp_rw [eval_eq']
    exact ((continuous_finset_sum _ fun a _ => continuous_const.mul
      (continuous_finset_prod _ fun i _ => (continuous_apply i).pow _)).norm).pow _
  have atzero : ‖eval 0 q‖^2 = g 0 := by
    rw [coefficient_sq U hh,affine_sq]
    simp [g]
  have mid := mul_le_mul_of_nonneg_left (PolynomialSubmean.submean q 0 r) (lowerWeight_pos s).le
  rw [atzero] at mid
  refine mid.trans ?_
  change lowerWeight s * (∫ z in B, ‖eval z q‖^2) ≤ E * ∫ z in B, g z ∂chartMeasure s
  rw [density_integral g r,← integral_const_mul, ← integral_const_mul]
  apply setIntegral_mono_on (ci (continuous_const.mul cq))
    (ci (continuous_const.mul ((continuous_weight s).mul c))) isOpen_ball.measurableSet
  intro z hz
  have hz' : ‖z‖ < r := by simpa [B,mem_ball] using hz
  have hw := lowerWeight_le (hz'.le.trans hr)
  rw [show ‖eval z q‖^2 = (‖affineVec z‖^2)^n * g z from coefficient_sq U hh z]
  calc
    _ ≤ weight z * (E*g z) := mul_le_mul hw
      (mul_le_mul_of_nonneg_right (growth hs z hz') (nn z))
      (mul_nonneg (pow_nonneg (sq_nonneg _) _) (nn z)) (weight_pos z).le
    _ = _ := by ring

#print axioms chart_submean
end ADMath.ProjectiveSubmean
