import ADMath.GaussianFischer
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Lebesgue Jacobian of a common nonzero complex dilation in finite coordinates. -/
noncomputable section
open MeasureTheory Complex
namespace ADMath.ComplexDilation
variable {s : ℕ}

theorem integral_smul (c : ℂ) (hc : c ≠ 0) (g : (Fin s → ℂ) → ℝ) :
    (∫ x : Fin s → ℂ, g (c • x)) = (‖c‖^(2*s))⁻¹ * ∫ x, g x := by
  have hn := norm_pos_iff.mpr hc
  let a : Circle := ⟨c / (‖c‖ : ℝ), by
    change c / (‖c‖ : ℝ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    simp [norm_div,hn.ne']⟩
  let e := Homeomorph.piCongrRight (fun _ : Fin s => (rotation a).toHomeomorph)
  have mp : MeasurePreserving e := volume_preserving_pi fun _ : Fin s => (rotation a).measurePreserving
  have eq (x : Fin s → ℂ) : c • x = ‖c‖ • e x := by
    funext i
    change c*x i = (‖c‖:ℂ) * rotation a (x i)
    rw [rotation_apply]
    change c*x i = (‖c‖:ℂ) * ((c/(‖c‖:ℂ))*x i)
    field_simp [Complex.ofReal_ne_zero.mpr hn.ne']
  simp_rw [eq]
  rw [mp.integral_comp e.measurableEmbedding (fun y => g (‖c‖ • y))]
  rw [Measure.integral_comp_smul_of_nonneg volume g ‖c‖ (hR := hn.le)]
  have dim : Module.finrank ℝ (Fin s → ℂ) = 2*s := by
    rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,Module.finrank_pi]
    simp
  rw [dim,smul_eq_mul]

#print axioms integral_smul
end ADMath.ComplexDilation
