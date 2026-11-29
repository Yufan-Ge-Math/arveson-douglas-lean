import ADMath.ChartFormsGreen
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-! The Hessian of the Fubini–Study potential in affine coordinates,
its inverse on the cotangent space, and the determinant volume factor. -/
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace ADMath.FubiniStudyChart
open ProjectiveCurvature ChartGreen ChartMetricGreen
variable {s : ℕ}

def potential (z : Z s) : ℂ := Complex.log (fsDen z)

theorem denominator_ne (z : Z s) : fsDen z ≠ 0 := by
  rw [fsDen_eq]; exact_mod_cast (den_pos 1 z).ne'

theorem potential_first (b : Bool) (i : Fin s) (z : Z s) :
    wirtinger b i potential z = (fsDen z)⁻¹ * (if b then z i else conj (z i)) := by
  have slit : fsDen z ∈ Complex.slitPlane := by
    rw [fsDen_eq]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (den_pos 1 z))
  let d := fderiv ℝ (@fsDen s) z
  have de : fderiv ℝ potential z =
      ((fsDen z)⁻¹ • (1 : ℂ →L[ℝ] ℂ)).comp d :=
    ((Complex.hasStrictFDerivAt_log_real slit).hasFDerivAt.comp z
      ((fsDen_smooth.differentiable (by simp) z).hasFDerivAt)).fderiv
  rw [← w_fsDen b i z]
  change (2:ℂ)⁻¹ * (fderiv ℝ potential z _ + _ * fderiv ℝ potential z _) =
    (fsDen z)⁻¹ * ((2:ℂ)⁻¹ * (d _ + _ * d _))
  simp only [de,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,smul_eq_mul]
  ring

theorem inverse_first (b : Bool) (i : Fin s) (z : Z s) :
    wirtinger b i (fun y => (fsDen y)⁻¹) z =
      -((fsDen z)⁻¹)^2 * (if b then z i else conj (z i)) := by
  have h1 : (fun y : Z s => fsDen y * (fsDen y)⁻¹) = fun _ => 1 := by
    funext y; exact mul_inv_cancel₀ (denominator_ne y)
  have h := w_prod (fsDen_smooth.differentiable (by simp) z)
    ((fsDen_smooth.differentiable (by simp) z).inv (denominator_ne z)) b i
  rw [h1,w_fsDen b i z] at h
  have zero : wirtinger b i (fun _ : Z s => (1:ℂ)) z = 0 := by
    change (2:ℂ)⁻¹ * (fderiv ℝ (fun _ : Z s => (1:ℂ)) z _ + _ * fderiv ℝ (fun _ : Z s => (1:ℂ)) z _) = _
    simp
  rw [zero] at h
  field_simp [denominator_ne z] at h ⊢
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at h ⊢ <;> linear_combination -h

/-- Complex Hessian in the dz_i dbar_z_j convention. -/
def hessian (z : Z s) : Matrix (Fin s) (Fin s) ℂ :=
  fun i j => (fsDen z)⁻¹ * (if i=j then 1 else 0) - ((fsDen z)⁻¹)^2 * conj (z i) * z j

theorem potential_hessian (i j : Fin s) (z : Z s) :
    wirtinger true j (wirtinger false i potential) z = hessian z i j := by
  have first : wirtinger false i potential = fun y => (fsDen y)⁻¹ * conj (y i) :=
    funext fun y => potential_first false i y
  have hc : DifferentiableAt ℝ (fun y : Z s => conj (y i)) z :=
    Complex.conjCLE.differentiableAt.comp z ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℂ) i).differentiable z)
  rw [first,w_prod ((fsDen_smooth.differentiable (by simp) z).inv (denominator_ne z)) hc,
    inverse_first,w_conj_coord]
  simp only [hessian,Bool.true_eq,if_true,true_and,eq_comm]
  ring

private def col (z : Z s) := Matrix.replicateCol Unit (fun i => conj (z i))
private def row (z : Z s) := Matrix.replicateRow Unit z
private def out (z : Z s) : Matrix (Fin s) (Fin s) ℂ := col z * row z

private theorem out_apply (z : Z s) (i j : Fin s) : out z i j = conj (z i) * z j := by
  simp [out,col,row,Matrix.mul_apply]

private theorem hessian_expr (z : Z s) :
    hessian z = (fsDen z)⁻¹ • (1 - (fsDen z)⁻¹ • out z) := by
  ext i j
  simp only [Matrix.one_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,out_apply,hessian]
  ring

def dual (z : Z s) : Matrix (Fin s) (Fin s) ℂ := fsDen z • (1+out z)

theorem dual_apply (z : Z s) (i j : Fin s) :
    dual z i j = fsDen z * ((if i=j then 1 else 0) + conj (z i)*z j) := by
  simp only [dual,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.one_apply,out_apply]

private theorem out_square (z : Z s) : out z * out z = (fsDen z-1) • out z := by
  ext i j
  simp only [Matrix.mul_apply,out_apply,Matrix.smul_apply,smul_eq_mul,fsDen,add_sub_cancel_left]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem dual_inverse (z : Z s) : hessian z * dual z = 1 := by
  rw [hessian_expr,dual]
  simp only [smul_mul_assoc,mul_smul_comm,mul_add,sub_mul,mul_sub,add_mul,
    one_mul,mul_one,out_square,smul_sub,smul_add,smul_smul, inv_mul_cancel₀ (denominator_ne z),one_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [denominator_ne z]
  ring

theorem det_dual (z : Z s) : (dual z).det = fsDen z ^ (s+1) := by
  rw [dual,Matrix.det_smul]
  simp only [out,col,row,Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct,
    Fintype.card_fin,fsDen,pow_succ]

theorem det_hessian (z : Z s) : (hessian z).det = density z := by
  apply eq_inv_of_mul_eq_one_left
  change (hessian z).det * fsDen z^(s+1) = 1
  rw [←det_dual,←Matrix.det_mul,dual_inverse,Matrix.det_one]

theorem dual_eq_inverse (z : Z s) : dual z = (hessian z)⁻¹ :=
  Matrix.inv_eq_right_inv (dual_inverse z) |>.symm

/-- In real coordinates the determinant of the Hermitian metric endomorphism
is the squared density; its positive square root is the Riemannian factor. -/
theorem real_det (z : Z s) :
    (((hessian z).toLin').restrictScalars ℝ).det = ((den 1 z)^(s+1))⁻¹ ^ 2 := by
  rw [LinearMap.det_restrictScalars,LinearMap.det_toLin',Algebra.norm_complex_apply,det_hessian,
    density,fsDen_eq, ←Complex.ofReal_pow, ← Complex.ofReal_inv,Complex.normSq_ofReal,sq]

theorem volume_factor (z : Z s) :
    Real.sqrt ((((hessian z).toLin').restrictScalars ℝ).det) = ((den 1 z)^(s+1))⁻¹ := by
  rw [real_det,Real.sqrt_sq (inv_nonneg.mpr (pow_nonneg (den_pos 1 z).le _))]

#print axioms volume_factor
#print axioms potential_hessian
#print axioms det_hessian
#print axioms dual_eq_inverse
end ADMath.FubiniStudyChart
