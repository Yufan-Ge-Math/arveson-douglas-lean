import ADMath.ChartMetricGreen

/-! The coordinate formal adjoint expressed through the actual Chern
connection and the logarithmic derivative of the affine volume density. -/
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate
namespace ADMath.ChartChernAdjoint
open ProjectiveCurvature KahlerChern ChartGreen ChartMetricGreen
variable {s q t : ℕ}

theorem derivative_mass {H : Metric s q} {ρ : Scalar s} {g : Section s q}
    (hH : ∀ u v, Smooth (H u v)) (hρ : Smooth ρ) (hg : ∀ u, Smooth (g u))
    (i : Fin s) (z : Z s) :
    (fun v => wirtinger false i (mass H ρ g v) z) =
      ρ z • ((Matrix.of (fun u v => wirtinger false i (H u v) z)).mulVec (fun v => g v z) +
        (matrix H z).mulVec (fun v => wirtinger false i (g v) z)) +
      (wirtinger false i ρ z) • ((matrix H z).mulVec (fun v => g v z)) := by
  funext v
  have hm (k) := ((hH v k).mul (hg k)).differentiable (by simp) z
  change wirtinger false i (fun y => ρ y * ∑ k, H v k y * g k y) z = _
  simp only [w_prod (hρ.differentiable (by simp) z) (DifferentiableAt.sum fun k _ => hm k),
    w_sum (fun k => hm k),w_prod ((hH v _).differentiable (by simp) z) ((hg _).differentiable (by simp) z),
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.of_apply,matrix,
    Finset.sum_add_distrib]
  simp only [mul_comm,add_comm]

theorem adjoint_eq_chern {H : Metric s q} {ρ : Scalar s} {g : Section s q}
    (hH : ∀ u v, Smooth (H u v)) (hρ : Smooth ρ) (hg : ∀ u, Smooth (g u))
    (i : Fin s) (u : Fin q) (z : Z s) (det : IsUnit (matrix H z).det) (h0 : ρ z ≠ 0) :
    adjoint H ρ i g u z = -(nabla H i g u z + (ρ z)⁻¹ * wirtinger false i ρ z * g u z) := by
  let A := matrix H z
  let B := Matrix.of (fun k l => wirtinger false i (H k l) z)
  have undo (v : Fin q → ℂ) : A⁻¹.mulVec (A.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec,A.nonsing_inv_mul det,Matrix.one_mulVec]
  have chr (k l) : (A⁻¹ * B) k l = christoffel H i k l z := rfl
  unfold adjoint
  rw [derivative_mass hH hρ hg i z]
  change - (ρ z)⁻¹ * (A⁻¹.mulVec (ρ z • (B.mulVec (fun v => g v z) + A.mulVec (fun v => _)) +
    wirtinger false i ρ z • A.mulVec (fun v => g v z))) u = _
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_add,undo,undo,Matrix.mulVec_mulVec]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,chr,KahlerChern.nabla]
  field_simp
  ring

private theorem density_first (i : Fin s) : wirtinger false i density (0 : Z s) = 0 := by
  change wirtinger false i (lineMetric (s+1)) 0 = 0
  exact ProjectiveCurvature.lineMetric_first _ _ _

theorem adjoint_twisted_center (k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) {g : Section s q} (hg : ∀ u, Smooth (g u)) (i : Fin s) (u : Fin q) :
    adjoint (twistedGram k r F) density i g u 0 = -nabla (twistedGram k r F) i g u 0 := by
  rw [adjoint_eq_chern (twistedGram_smooth k hr F) (density_smooth s) hg i u 0 (twisted_det k hr hF 0)
      (density_ne _),density_first,mul_zero,zero_mul,add_zero]

#print axioms adjoint_eq_chern
#print axioms adjoint_twisted_center
end ADMath.ChartChernAdjoint
