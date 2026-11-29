import ADMath.HopfCoordinates
import ADMath.FubiniStudyChart
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The full affine pushforward of the Hopf probability measure, identified
on arbitrary Borel sets with the determinant density of the Kähler metric. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ADMath.ProjectiveMeasure ENNReal
namespace ADMath.ProjectiveChartVolume
open SphereMoments SphereLift ProjectiveMeasure FischerIdentity GaussianFischer HopfCoordinates
variable {s : ℕ}
local instance (s : ℕ) : MeasurableSpace (Space s) := borel (Space s)
local instance (s : ℕ) : BorelSpace (Space s) := ⟨rfl⟩

def normalization (s : ℕ) : ℝ := (s.factorial:ℝ)/discArea^s

def weight (z : Fin s → ℂ) : ℝ :=
  normalization s * ((1+AffineGaussian.squareNorm z)^(s+1))⁻¹

theorem weight_pos (z : Fin s → ℂ) : 0 < weight z := by
  unfold weight normalization
  have := AffineGaussian.sq_nonnegative z
  have := discArea_pos
  positivity

theorem weight_le (z : Fin s → ℂ) : weight z ≤ normalization s := by
  have hn : 0 ≤ normalization s := by unfold normalization; have := discArea_pos; positivity
  apply mul_le_of_le_one_right hn
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (AffineGaussian.sq_nonnegative z)))

theorem continuous_weight (s : ℕ) : Continuous (@weight s) := by
  have ne (z : Fin s → ℂ) : (1+AffineGaussian.squareNorm z)^(s+1) ≠ 0 := by
    have := AffineGaussian.sq_nonnegative z; positivity
  exact continuous_const.mul ((by unfold AffineGaussian.squareNorm; fun_prop :
    Continuous (fun z : Fin s → ℂ => (1+AffineGaussian.squareNorm z)^(s+1))).inv₀ ne)

theorem integral_chart_measurable (g : (Fin s → ℂ) → ℝ) (hg : Measurable g) (gi : Integrable g)
    {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) :
    (∫ z, g z ∂(projectiveVolume s).map coords) = ∫ z, g z * weight z := by
  have hm : Measurable (fun p : Base s => g (coords p)) := hg.comp (measurable_coords s)
  rw [integral_map (measurable_coords s).aemeasurable hg.aestronglyMeasurable,
    projectiveVolume,integral_map (continuous_hopf s).measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [coords_hopf]
  have E := angular_gaussian (fun z : Fin (s+1) → ℂ => g (ratio z)) (fun r hr v =>
    congrArg g (ratio_scale v (Complex.ofReal_ne_zero.mpr hr.ne')))
  change _ * discArea^(s+1) = (∫ v, g (AffineGaussian.ratio v)*density v) at E
  rw [AffineGaussian.integral_ratio_measurable hg gi hC,pow_succ] at E
  have rewriteIntegral : (∫ z, g z * weight z) =
      normalization s * ∫ z, g z *((1+AffineGaussian.squareNorm z)^(s+1))⁻¹ := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    unfold weight; ring
  rw [rewriteIntegral]
  apply (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero s discArea_pos.ne') discArea_pos.ne'))
  rw [E]
  unfold normalization
  field_simp [discArea_pos.ne']; ring

/-- Equality of the pushforward and weighted volume on finite-Lebesgue-
measure Borel sets. -/
theorem measurable_set_finite {U : Set (Fin s → ℂ)} (hU : MeasurableSet U) (hu : volume U < ∞) :
    (projectiveVolume s).map coords U = ∫⁻ z in U, ENNReal.ofReal (weight z) := by
  classical
  let g : (Fin s → ℂ) → ℝ := U.indicator (fun _ => 1)
  have hm : Measurable g := measurable_const.indicator hU
  have hi : Integrable g := (integrable_indicator_iff hU).mpr (integrableOn_const.mpr (Or.inr hu))
  have hb (z) : ‖g z‖ ≤ 1 := by by_cases hz : z ∈ U <;> simp [g,hz]
  have eq := integral_chart_measurable g hm hi hb
  have left : (∫ z, g z ∂(projectiveVolume s).map coords) = ((projectiveVolume s).map coords).real U := by
    simp [g,integral_indicator hU]
  have prod (z) : g z * weight z = U.indicator weight z := by by_cases hz : z ∈ U <;> simp [g,hz]
  rw [left] at eq
  simp_rw [prod] at eq
  rw [integral_indicator hU] at eq
  have iw : IntegrableOn weight U := by
    apply ((integrableOn_const (C := normalization s)).mpr (Or.inr hu)).mono'
      (continuous_weight s).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_pos (weight_pos z)]
    exact weight_le z
  rw [←ofReal_integral_eq_lintegral_ofReal iw (Filter.Eventually.of_forall (fun z => (weight_pos z).le)),
    ←eq,ofReal_measureReal]

theorem map_coords (s : ℕ) :
    (projectiveVolume s).map coords = volume.withDensity (fun z : Fin s → ℂ => ENNReal.ofReal (weight z)) := by
  apply Measure.ext_of_iUnion_eq_univ (iUnion_spanningSets (volume : Measure (Fin s → ℂ)))
  intro i
  ext U hU
  rw [Measure.restrict_apply hU, Measure.restrict_apply hU, withDensity_apply _ (hU.inter (measurableSet_spanningSets ..))]
  exact measurable_set_finite (hU.inter (measurableSet_spanningSets ..))
    ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top _ _))

theorem weight_is_volume_factor (z : Fin s → ℂ) : weight z = normalization s *
    Real.sqrt ((((FubiniStudyChart.hessian z).toLin').restrictScalars ℝ).det) := by
  rw [FubiniStudyChart.volume_factor]
  have eq : 1+AffineGaussian.squareNorm z = ProjectiveCurvature.den 1 z := by
    unfold AffineGaussian.squareNorm ProjectiveCurvature.den
    simp only [one_pow,one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,pow_two,pow_two]
  rw [weight,eq]

#print axioms map_coords
#print axioms weight_is_volume_factor

theorem normalization_eq (s : ℕ) : normalization s = (s.factorial : ℝ) / Real.pi^s := by
  have area : discArea = Real.pi := by simp [discArea,Measure.real]
  rw [normalization,area]

/-- The affine-coordinate measure equals the normalized Riemannian
Fubini–Study volume, including the scalar relative to Lebesgue measure. -/
theorem normalized_fubiniStudy (s : ℕ) :
    (projectiveVolume s).map coords = volume.withDensity (fun z : Fin s → ℂ =>
      ENNReal.ofReal (((s.factorial:ℝ)/Real.pi^s) *
        Real.sqrt ((((FubiniStudyChart.hessian z).toLin').restrictScalars ℝ).det))) := by
  simp only [map_coords,weight_is_volume_factor,normalization_eq]

#print axioms normalized_fubiniStudy
end ADMath.ProjectiveChartVolume
