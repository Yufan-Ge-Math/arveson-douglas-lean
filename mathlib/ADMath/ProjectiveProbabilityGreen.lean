import ADMath.ProjectiveChartTransport
import ADMath.ProjectiveFormGreen

/-! The chart Green pairing integrated against normalized Hopf projective volume.
The test form has compact support in the affine chart. -/
noncomputable section
open MeasureTheory Set
open scoped ADMath.ProjectiveMeasure ENNReal ComplexConjugate
namespace ADMath.ProjectiveProbabilityGreen
open ProjectiveMeasure ProjectiveAtlas HopfCoordinates ProjectiveChartVolume
open ProjectiveChartTransport ProjectiveCurvature ChartGreen ChartFormsGreen ChartMetricGreen
open ProjectiveFormGreen
variable {s a q t : ℕ}

theorem affine_embedding (s : ℕ) : MeasurableEmbedding (@affine s) where
  injective := (show Function.LeftInverse (@coords s) affine from coords_affine).injective
  measurable := continuous_affine.measurable
  measurableSet_image' := by
    intro U hU
    have eq : affine '' U = domain s ∩ coords ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨affine_mem z,by simpa only [mem_preimage,coords_affine] using hz⟩
      · rintro ⟨hx,hz⟩
        exact ⟨_,hz,affine_coords hx⟩
    rw [eq]
    exact (open_domain s).measurableSet.inter ((measurable_coords s) hU)

theorem integral_coords (g : Z s → ℂ) :
    (∫ x, g (coords x) ∂projectiveVolume s) = ∫ z, g z ∂chartMeasure s := by
  have h := (affine_preserving s).integral_comp (affine_embedding s) (fun x => g (coords x))
  simpa only [coords_affine] using h.symm

theorem weight_eq (z : Z s) :
    (weight z : ℂ) = (normalization s : ℂ) * density z := by
  rw [weight_is_volume_factor,FubiniStudyChart.volume_factor,Complex.ofReal_mul,density,fsDen_eq,
    Complex.ofReal_inv,Complex.ofReal_pow]

theorem density_pair (H : KahlerChern.Metric s a) (f g : Section s a) (z : Z s) :
    density z * pair H (fun _ => 1) f g z = pair H density f g z := by
  simp only [pair,mass,one_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun u _ => by ring)

theorem probability_pair (H : KahlerChern.Metric s a) (f g : Section s a) :
    (∫ x, pair H (fun _ => 1) f g (coords x) ∂projectiveVolume s) =
      (normalization s : ℂ) * ∫ z, pair H density f g z := by
  rw [integral_coords,chartMeasure,integral_withDensity_eq_integral_toReal_smul
    ((continuous_weight s).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (weight_pos z).le,Complex.real_smul,weight_eq,mul_assoc,density_pair]

/-- Dolbeault Green identity for a chart-supported test form on projective probability space. -/
theorem projective_probability_green (p k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) {f : Section s (count s p q)} {g : Section s (count s (p+1) q)}
    (hf : ∀ u, Smooth (f u)) (cf : ∀ u, HasCompactSupport (f u)) (hg : ∀ u, Smooth (g u)) :
    let H := twistedGram k r F
    let A := formMetric p H
    let B := formMetric (p+1) H
    let L := symbol s p q
    (∫ x, pair B (fun _ => 1) (firstOrder L f) g (coords x) ∂projectiveVolume s) =
      ∫ x, pair A (fun _ => 1) f (formAdjoint L A B density g) (coords x) ∂projectiveVolume s := by
  dsimp only
  rw [probability_pair,probability_pair,projective_form_green p k hr hF hf cf hg]

#print axioms projective_probability_green
end ADMath.ProjectiveProbabilityGreen
