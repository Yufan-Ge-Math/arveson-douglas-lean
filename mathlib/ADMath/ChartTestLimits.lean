import ADMath.ProjectiveTransitionGerm
import ADMath.HyperplaneRemovability
import ADMath.AffineJointCore

/-! Strong affine L² convergence remains distributional convergence after
a projective change of variables. The positive probability measure is
invariant; its density is bounded on the whole source and invertible on
compact test supports. -/
noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal Topology ADMath.ProjectiveMeasure
namespace ADMath.ChartTestLimits
open ProjectiveCurvature ProjectiveCochainSections ProjectiveInvariance ProjectiveTransitionGerm
open ProjectiveChartVolume ProjectiveChartTransport ChartGreen MollifierL2 AffineJointCore
variable {s : ℕ}

theorem finite_chart (s : ℕ) : IsFiniteMeasure (chartMeasure s) := by
  have eq := (coords_preserving s).map_eq
  rw [←eq]
  infer_instance

private theorem weighted_int {f : Z s → ℂ} (h : MemLp f 2 volume) :
    Integrable (fun z => weight z*‖f z‖^2) := by
  have m := (continuous_weight s).aestronglyMeasurable.mul h.norm.integrable_sq.aestronglyMeasurable
  apply (h.norm.integrable_sq.const_mul (normalization s)).mono' m
  filter_upwards with z
  change ‖weight z*‖f z‖^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_pos z).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (weight_le z) (sq_nonneg _)

theorem measured_mem {f : Z s → ℂ} (h : MemLp f 2 volume) : MemLp f 2 (chartMeasure s) := by
  apply (memLp_two_iff_integrable_sq_norm (h.1.mono_ac (equivalent_volume s).2)).mpr
  rw [chartMeasure,integrable_withDensity_iff_integrable_smul'
    (continuous_weight s).measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (weight_pos _).le,smul_eq_mul] using weighted_int h

theorem measured_energy {f : Z s → ℂ} (h : MemLp f 2 volume) (U V : Unitary s) :
    (∫ z, ‖f (transitionMap U V z)‖^2 ∂chartMeasure s) ≤ normalization s * energy f := by
  let T := transitionMap U V
  let μ := chartMeasure s
  have hp := preserving U V
  have e : (∫ z, ‖f (T z)‖^2 ∂μ) = ∫ w, ‖f w‖^2 ∂μ := by
    change _ = ∫ w, ‖f w‖^2 ∂chartMeasure s
    conv_rhs => rw [←hp.map_eq]
    have mm : AEStronglyMeasurable (fun w => ‖f w‖^2) ((chartMeasure s).map (transitionMap U V)) := by
      rw [hp.map_eq]; exact (measured_mem h).norm.integrable_sq.aestronglyMeasurable
    exact (integral_map hp.measurable.aemeasurable mm).symm
  change (∫ z, ‖f (T z)‖^2 ∂μ) ≤ _
  rw [e]
  change (∫ w, ‖f w‖^2 ∂chartMeasure s) ≤ _
  rw [chartMeasure,integral_withDensity_eq_integral_toReal_smul
    (continuous_weight s).measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (weight_pos _).le,smul_eq_mul,energy,←integral_const_mul]
  exact integral_mono (weighted_int h) (h.norm.integrable_sq.const_mul _)
    (fun w => mul_le_mul_of_nonneg_right (weight_le w) (sq_nonneg _))

/-- Pairing a pulled-back error with an arbitrary continuous compact test
function tends to zero for the actual Lebesgue distribution pairing. -/
theorem pair_zero (U V : Unitary s) {f : ℕ → Scalar s} (h : Small f) {b : Scalar s}
    (hb : Continuous b) (cb : HasCompactSupport b) :
    Tendsto (fun n => ∫ z, f n (transitionMap U V z)*b z) atTop (𝓝 0) := by
  let T := transitionMap U V
  let μ := chartMeasure s
  letI : IsFiniteMeasure μ := finite_chart s
  let a := fun z : Z s => b z/(weight z:ℂ)
  have ac : Continuous a := hb.div (Complex.continuous_ofReal.comp (continuous_weight s))
    (fun z => Complex.ofReal_ne_zero.mpr (weight_pos z).ne')
  have ca : HasCompactSupport a := by change HasCompactSupport (fun z => b z / _); simpa [div_eq_mul_inv] using
    (cb.mul_right (f' := fun z => ((weight z:ℂ))⁻¹))
  obtain ⟨B,bound⟩ := ca.exists_bound_of_continuous ac
  have b0 : 0 ≤ B := (norm_nonneg _).trans (bound 0)
  have eq (n) : (∫ z, f n (T z)*b z) = ∫ z, f n (T z)*a z ∂μ := by
    change _ = ∫ z, _ ∂chartMeasure s
    rw [chartMeasure,integral_withDensity_eq_integral_toReal_smul
      (continuous_weight s).measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards with z
    rw [ENNReal.toReal_ofReal (weight_pos _).le,Complex.real_smul]
    change _ = (weight z:ℂ)*(f n (T z)*(b z/(weight z:ℂ)))
    field_simp [Complex.ofReal_ne_zero.mpr (weight_pos z).ne']
  have bnd (n) : ‖∫ z, f n (T z)*b z‖ ≤
      B * (Real.sqrt (normalization s * energy (f n)) * Real.sqrt (μ.real univ)) := by
    rw [eq]
    have fm := (measured_mem (h.mem n)).comp_measurePreserving (preserving U V)
    have hInt : Integrable (fun z => B*‖f n (T z)‖) μ := (fm.integrable (by norm_num)).norm.const_mul _
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ z, B*‖f n (T z)‖ ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) hInt
        filter_upwards with z
        rw [norm_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right (bound z) (norm_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul]
        apply mul_le_mul_of_nonneg_left _ b0
        have cs := HyperplaneRemovability.cs_set μ univ (measure_lt_top μ univ) fm
        simp only [Measure.restrict_univ,Function.comp_apply] at cs
        exact cs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (measured_energy (h.mem n) U V)) (Real.sqrt_nonneg _))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) bnd
  have lim := (Real.continuous_sqrt.tendsto _).comp (h.lim.const_mul (normalization s))
  simpa [Function.comp_def] using (lim.mul_const (Real.sqrt (μ.real univ))).const_mul B

theorem pair_integrable (U V : Unitary s) {f b : Scalar s} (hf : MemLp f 2 volume)
    (hb : Continuous b) (cb : HasCompactSupport b) :
    Integrable (fun z => f (transitionMap U V z)*b z) := by
  let T := transitionMap U V
  let μ := chartMeasure s
  letI : IsFiniteMeasure μ := finite_chart s
  let a := fun z : Z s => b z/(weight z:ℂ)
  have ac : Continuous a := hb.div (Complex.continuous_ofReal.comp (continuous_weight s))
    (fun z => Complex.ofReal_ne_zero.mpr (weight_pos z).ne')
  have ca : HasCompactSupport a := by change HasCompactSupport (fun z => b z / _); simpa [div_eq_mul_inv] using
    (cb.mul_right (f' := fun z => ((weight z:ℂ))⁻¹))
  obtain ⟨B,bound⟩ := ca.exists_bound_of_continuous ac
  have fm : Integrable (fun z => f (T z)) μ :=
    ((measured_mem hf).comp_measurePreserving (preserving U V)).integrable (by norm_num)
  have i : Integrable (fun z => f (T z)*a z) μ := (fm.norm.mul_const B).mono'
    (fm.aestronglyMeasurable.mul ac.aestronglyMeasurable)
    (ae_of_all _ (fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bound z) (norm_nonneg _)))
  have raw := (integrable_withDensity_iff_integrable_smul'
    (continuous_weight s).measurable.ennreal_ofReal (ae_of_all volume (fun _ => ENNReal.ofReal_lt_top))).mp i
  apply raw.congr
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (weight_pos z).le,Complex.real_smul]
  dsimp only [a,T]
  field_simp [Complex.ofReal_ne_zero.mpr (weight_pos z).ne']

theorem pair_limit (U V : Unitary s) {f : ℕ → Scalar s} {v b : Scalar s}
    (h : Small (fun n z => f n z-v z)) (hv : MemLp v 2 volume)
    (hb : Continuous b) (cb : HasCompactSupport b) :
    Tendsto (fun n => ∫ z, f n (transitionMap U V z)*b z) atTop
      (𝓝 (∫ z, v (transitionMap U V z)*b z)) := by
  have lim := pair_zero U V h hb cb
  have e (n) (z : Z s) : f n (transitionMap U V z)*b z =
      (f n (transitionMap U V z)-v (transitionMap U V z))*b z + v (transitionMap U V z)*b z := by ring
  simp_rw [e,integral_add (pair_integrable U V (h.mem _) hb cb) (pair_integrable U V hv hb cb)]
  simpa only [zero_add] using lim.add_const (∫ z, v (transitionMap U V z)*b z)

#print axioms pair_limit
#print axioms pair_zero
end ADMath.ChartTestLimits
