import ADMath.ResolutionScaling
import ADMath.TensorDerivative
import ADMath.AffineChart

/-! Naturality of the Fischer-normalized symmetric tensor under arbitrary
linear changes of variables. The diagonal normal scaling identifies the
actual affine matrix entries on the two charts. -/
noncomputable section
open MvPolynomial
namespace ADMath.ResolutionTensors
open ResolutionScaling TensorDerivative
variable {d s D : ℕ}

theorem derivative_forms (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    pderiv i (linearForms M j) = C (M i j) := by
  simp [linearForms,map_sum,pderiv_C_mul,Pi.single_apply,mul_ite]

theorem derivative_substitute (M : Matrix (Fin d) (Fin d) ℂ) (f : Poly d) (i : Fin d) :
    pderiv i (substitute M f) = ∑ j, C (M i j) * substitute M (pderiv j f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [substitute,aeval_C,algebraMap_eq]
  | add p q hp hq => simp [map_add,hp,hq,mul_add,Finset.sum_add_distrib]
  | mul_X p j h =>
    have hx : substitute M (X j) = linearForms M j := aeval_X _ _
    have dx (k : Fin d) : substitute M (pderiv k (X j)) = if j=k then 1 else 0 := by
      by_cases e : j=k <;> simp [pderiv_X,Pi.single_apply,e]
    simp only [map_mul,pderiv_mul,hx,h,derivative_forms,map_add,mul_add,dx,
      Finset.sum_add_distrib,Finset.sum_mul,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,mul_assoc]
    rw [mul_comm (substitute M p)]

theorem tensor_sum {ι : Type*} (v : Finset ι) (F : ι → Poly d) (a : Word d D) :
    tensor D (∑ j ∈ v, F j) a = ∑ j ∈ v, tensor D (F j) a := by
  simp [tensor,coeff_sum,Finset.mul_sum,Finset.sum_div]

theorem tensor_scalar (c : ℂ) (f : Poly d) (a : Word d D) :
    tensor D (C c * f) a = c * tensor D f a := by
  simp [tensor,coeff_C_mul]; ring

theorem power_cons (M : Matrix (Fin d) (Fin d) ℂ) (t : TensorMetric.Tensor d (D+1))
    (i : Fin d) (a : Word d D) :
    TensorMetric.power M t (Fin.cons i a) =
      ∑ j, M i j * TensorMetric.power M (fun b => t (Fin.cons j b)) a := by
  classical
  rw [TensorMetric.power,TensorDerivative.sum_cons]
  apply Finset.sum_congr rfl
  intro j _
  simp only [TensorMetric.power,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  ring

/-- Equality of ordered tensors, including the multinomial normalization
for repeated coordinate indices. -/
theorem tensor_substitute (M : Matrix (Fin d) (Fin d) ℂ) {f : Poly d}
    (hf : f.IsHomogeneous D) :
    tensor D (substitute M f) = TensorMetric.power M (tensor D f) := by
  induction D generalizing f with
  | zero =>
    have h := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr hf)
    rw [h]
    funext a
    simp [substitute,tensor,exponent,TensorMetric.power,algebraMap_eq,multiFactorial]
  | succ D ih =>
    funext w
    rw [← Fin.cons_self_tail w,tensor_cons,power_cons,derivative_substitute,tensor_sum]
    simp_rw [tensor_scalar]
    have deriv (j : Fin d) : (pderiv j f).IsHomogeneous D := by simpa using hf.pderiv (i := j)
    simp_rw [ih (deriv _),tensor_cons]
    simp only [TensorMetric.power,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    ring

def point (z : Fin s → ℂ) : Fin (s+1) → ℂ := Fin.cons 1 z
def pole (s : ℕ) : Fin (s+1) → ℂ := Pi.single 0 1

theorem pole_unit (s : ℕ) : ∑ i, ‖pole s i‖^2 = 1 := by
  rw [Fin.sum_univ_succ]
  simp [pole,Pi.single_apply]

theorem eval_substitute (M : Matrix (Fin d) (Fin d) ℂ) (z : Fin d → ℂ) (f : Poly d) :
    eval z (substitute M f) = eval (fun j => ∑ i, M i j * z i) f := by
  have h : (eval z).comp (substitute M).toRingHom = eval (fun j => ∑ i, M i j * z i) := by
    apply ringHom_ext
    · intro c; simp [substitute,algebraMap_eq]
    · intro j; simp [substitute,linearForms]
  exact DFunLike.congr_fun h f

theorem affine_eval (r : ℝ) (z : Fin s → ℂ) (f : Poly (s+1)) :
    eval (point z) (substitute (scaleMatrix (pole s) r) f) = eval (point (r • z)) f := by
  rw [eval_substitute]
  apply congrArg (fun x => eval x f)
  funext j
  rw [Fin.sum_univ_succ]
  cases j using Fin.cases with
  | zero => simp [scaleMatrix,TensorMetric.transverse,pole,Pi.single_apply,point]
  | succ k => simp [scaleMatrix,TensorMetric.transverse,pole,Pi.single_apply,point,
      ite_mul,Complex.real_smul,Ne.symm (Fin.succ_ne_zero k)]

theorem affine_pullback (r : ℝ) (hr : 0<r) (z : Fin s → ℂ) (f : Poly (s+1)) :
    eval (point (r • z)) ((transverseChange (pole s) (pole_unit s) r hr).symm f) =
      eval (point z) f := by
  rw [← affine_eval]
  exact congrArg (eval (point z)) ((transverseChange (pole s) (pole_unit s) r hr).apply_symm_apply f)

theorem chart_eval (z : Fin s → ℂ) (f : Poly (s+1)) :
    eval z (AffineChart.restrict s f) = eval (point z) f := by
  have h : (eval z).comp (AffineChart.restrict s) = eval (point z) := by
    apply ringHom_ext
    · intro c
      simp [AffineChart.restrict,finSuccEquiv_apply]
    · intro j
      cases j using Fin.cases with
      | zero => simp [AffineChart.restrict,point,finSuccEquiv_X_zero]
      | succ j => simp [AffineChart.restrict,point,finSuccEquiv_X_succ]
  exact DFunLike.congr_fun h f

/-- Every entry of the pulled-back resolution on the magnified original
chart is the corresponding dehomogenized compact-family entry. -/
theorem chart_matrices {D H} (p : ResolutionParameter.Param (s+1) D H)
    (r : ℝ) (hr : 0<r) (z : Fin s → ℂ) (j i l) :
    eval (point (r • z)) ((transverseChange (pole s) (pole_unit s) r hr).symm
      (ResolutionParameter.matrices p j i l)) =
        eval z (AffineChart.mat (ResolutionParameter.matrices p j) i l) :=
  (affine_pullback r hr z _).trans (chart_eval z _).symm

#print axioms tensor_substitute
#print axioms affine_pullback
#print axioms chart_matrices
end ADMath.ResolutionTensors
