import ADMath.ProjectiveChartTransport

/-! Uniform volume growth of the rotated affine coordinate neighborhoods
used for local division. The coordinate norm here is the product sup norm. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ADMath.ProjectiveMeasure ENNReal
namespace ADMath.ProjectiveNeighborhoodVolume
open SphereLift ProjectiveMeasure HopfCoordinates ProjectiveAtlas ProjectiveChartVolume
open ProjectiveChartTransport ProjectiveInvariance
variable {s : ℕ}

def neighborhood (U : Unitary s) (r : ℝ) : Set (Base s) :=
  rotateBase U ⁻¹' (domain s ∩ coords ⁻¹' ball (0 : Fin s → ℂ) r)

theorem volume_neighborhood (U : Unitary s) (r : ℝ) :
    projectiveVolume s (neighborhood U r) = chartMeasure s (ball 0 r) := by
  let S : Set (Base s) := domain s ∩ coords ⁻¹' ball (0 : Fin s → ℂ) r
  have hm : MeasurableSet S := (open_chart_preimage isOpen_ball).measurableSet
  have eq : affine ⁻¹' S = ball (0 : Fin s → ℂ) r := by
    ext z; simp [S,affine_mem,coords_affine]
  change projectiveVolume s (rotateBase U ⁻¹' S) = _
  rw [(rotate_preserves_projectiveVolume U).measure_preimage hm.nullMeasurableSet,
    ← (affine_preserving s).measure_preimage hm.nullMeasurableSet, eq]

def lowerWeight (s : ℕ) : ℝ := normalization s * ((1+(s:ℝ))^(s+1))⁻¹

theorem lowerWeight_pos (s : ℕ) : 0 < lowerWeight s := by
  unfold lowerWeight normalization
  have := GaussianFischer.discArea_pos
  positivity

theorem lowerWeight_le {z : Fin s → ℂ} (hz : ‖z‖ ≤ 1) : lowerWeight s ≤ weight z := by
  have hi (i : Fin s) : ‖z i‖^2 ≤ (1:ℝ) := by
    have h := (norm_le_pi_norm z i).trans hz
    nlinarith [norm_nonneg (z i)]
  have hs : AffineGaussian.squareNorm z ≤ (s:ℝ) := by
    simpa [AffineGaussian.squareNorm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  have hn : 0 ≤ normalization s := (weight_pos (0 : Fin s → ℂ)).le.trans (weight_le _)
  apply mul_le_mul_of_nonneg_left _ hn
  exact inv_anti₀ (pow_pos (by linarith [AffineGaussian.sq_nonnegative z]) _)
    (pow_le_pow_left₀ (by linarith [AffineGaussian.sq_nonnegative z]) (by linarith) _)

/-- Two-sided estimates on projective probability, uniform over all
centers and all positive radii up to one, including dimension zero. -/
theorem volume_bounds (U : Unitary s) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    let V := (volume : Measure (Fin s → ℂ)) (ball 0 1)
    let scale := ENNReal.ofReal (r^(2*s)) * V
    ENNReal.ofReal (lowerWeight s) * scale ≤ projectiveVolume s (neighborhood U r) ∧
    projectiveVolume s (neighborhood U r) ≤ ENNReal.ofReal (normalization s) * scale := by
  have dim : Module.finrank ℝ (Fin s → ℂ) = 2*s := by
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, Module.finrank_pi]
    simp
  dsimp only
  rw [volume_neighborhood, chartMeasure, withDensity_apply _ isOpen_ball.measurableSet,
    ← dim, ← Measure.addHaar_ball_of_pos volume (0 : Fin s → ℂ) hr]
  constructor
  · rw [← setLIntegral_const]
    apply setLIntegral_mono' isOpen_ball.measurableSet
    intro z hz
    exact ENNReal.ofReal_le_ofReal (lowerWeight_le ((by simpa [mem_ball] using hz : ‖z‖ < r).le.trans hr1))
  · rw [← setLIntegral_const]
    apply lintegral_mono
    exact fun z => ENNReal.ofReal_le_ofReal (weight_le z)

#print axioms volume_bounds
end ADMath.ProjectiveNeighborhoodVolume
