import ADMath.ProjectiveOneEnergy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth convex penalty which is identically zero on the fixed chart
ball and restores uniform Euclidean positivity at infinity. -/
noncomputable section
open Matrix MeasureTheory
open scoped ContDiff ComplexConjugate
namespace ADMath.AffineCurvatureBarrier
open ProjectiveCurvature ChartGreen FubiniStudyChart
variable {s : ℕ}

def profile (x : ℝ) := x^2 * expNegInvGlue x
def slope (x : ℝ) := (2*x+1) * expNegInvGlue x
def accel (x : ℝ) := 2 * expNegInvGlue x + (2*x+1) * (x⁻¹^2 * expNegInvGlue x)

theorem profile_smooth : ContDiff ℝ ∞ profile := (contDiff_id.pow 2).mul expNegInvGlue.contDiff
theorem slope_smooth : ContDiff ℝ ∞ slope := ((contDiff_const.mul contDiff_id).add contDiff_const).mul expNegInvGlue.contDiff

private theorem glue_deriv (x : ℝ) : HasDerivAt expNegInvGlue (x⁻¹^2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x

theorem profile_deriv (x : ℝ) : HasDerivAt profile (slope x) x := by
  convert ((hasDerivAt_id x).pow 2).mul (glue_deriv x) using 1
  unfold slope
  by_cases h : x=0
  · simp [h]
  · field_simp [h]
    ring

theorem slope_deriv (x : ℝ) : HasDerivAt slope (accel x) x := by
  convert ((((hasDerivAt_id x).const_mul 2).add_const 1).mul (glue_deriv x)) using 1
  simp [accel]

theorem profile_zero {x : ℝ} (hx : x≤0) : profile x = 0 := by simp [profile,expNegInvGlue.zero_of_nonpos hx]
theorem profile_nonneg (x : ℝ) : 0 ≤ profile x := mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)

theorem slope_nonneg (x : ℝ) : 0 ≤ slope x := by
  by_cases h : x ≤ 0
  · simp [slope,expNegInvGlue.zero_of_nonpos h]
  · exact mul_nonneg (by linarith) (expNegInvGlue.nonneg _)

theorem accel_nonneg (x : ℝ) : 0 ≤ accel x := by
  by_cases h : x≤0
  · simp [accel,expNegInvGlue.zero_of_nonpos h]
  · unfold accel
    exact add_nonneg (mul_nonneg (by norm_num) (expNegInvGlue.nonneg _))
      (mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)))

theorem slope_far {x : ℝ} (hx : 1 ≤ x) : Real.exp (-1) ≤ slope x := by
  have pos : 0 < x := by linarith
  have e : Real.exp (-1) ≤ expNegInvGlue x := by
    rw [expNegInvGlue,if_neg (not_le_of_gt pos)]
    apply Real.exp_le_exp.mpr
    linarith [(inv_le_one₀ pos).mpr hx]
  exact e.trans (le_mul_of_one_le_left (expNegInvGlue.nonneg x) (by linarith) : _ ≤ (2*x+1)*expNegInvGlue x)

def tval (z : Z s) : ℝ := den 1 z - 2
def penalty (z : Z s) : ℝ := profile (tval z)

private theorem den_smooth : ContDiff ℝ ∞ (fun z : Z s => den 1 z) := by
  simpa only [Function.comp_def,fsDen_eq,Complex.ofReal_re] using Complex.reCLM.contDiff.comp (@fsDen_smooth s)

theorem tval_smooth : ContDiff ℝ ∞ (@tval s) := den_smooth.sub contDiff_const
theorem penalty_smooth : ContDiff ℝ ∞ (@penalty s) := profile_smooth.comp tval_smooth
theorem penalty_zero {z : Z s} (h : den 1 z ≤ 2) : penalty z = 0 := profile_zero (sub_nonpos.mpr h)
theorem penalty_nonneg (z : Z s) : 0 ≤ penalty z := profile_nonneg _

private theorem w_real_comp (f : ℝ → ℝ) {x : Z s → ℝ} (hx : DifferentiableAt ℝ x z)
    {a : ℝ} (hf : HasDerivAt f a (x z)) (b : Bool) (i : Fin s) :
    wirtinger b i (fun y => (f (x y) : ℂ)) z = (a:ℂ) * wirtinger b i (fun y => (x y:ℂ)) z := by
  have e : fderiv ℝ (fun y => (f (x y):ℂ)) z =
      Complex.ofRealCLM.comp ((a • ContinuousLinearMap.id ℝ ℝ).comp (fderiv ℝ x z)) := by
    have hfr : HasFDerivAt f (a • ContinuousLinearMap.id ℝ ℝ) (x z) := by
      convert hf.hasFDerivAt using 1; ext; simp [mul_comm]
    exact (Complex.ofRealCLM.hasFDerivAt.comp z (hfr.comp z hx.hasFDerivAt)).fderiv
  have u : fderiv ℝ (fun y => (x y:ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ x z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hx.hasFDerivAt).fderiv
  change (2:ℂ)⁻¹ * (fderiv ℝ (fun y => (f (x y):ℂ)) z _ + _ * fderiv ℝ (fun y => (f (x y):ℂ)) z _) =
    (a:ℂ) * ((2:ℂ)⁻¹ * (fderiv ℝ (fun y => (x y:ℂ)) z _ + _ * fderiv ℝ (fun y => (x y:ℂ)) z _))
  rw [e,u]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul,Complex.ofRealCLM_apply,Complex.ofReal_mul]
  ring

private theorem tval_first (b : Bool) (i : Fin s) (z : Z s) :
    wirtinger b i (fun y => (tval y:ℂ)) z = if b then z i else conj (z i) := by
  have eq : (fun y : Z s => (tval y:ℂ)) = fun y => fsDen y + (-(2:ℂ)) := by
    funext y; simp [tval,fsDen_eq,sub_eq_add_neg]
  rw [eq,w_add (fsDen_smooth.differentiable (by simp) z) (differentiableAt_const _),w_fsDen]
  have c : wirtinger b i (fun _ : Z s => -(2:ℂ)) z = 0 := by
    change (2:ℂ)⁻¹ * (fderiv ℝ (fun _ : Z s => -(2:ℂ)) z _ + _ * fderiv ℝ (fun _ : Z s => -(2:ℂ)) z _) = 0
    simp
  rw [c,add_zero]

theorem penalty_first (b : Bool) (i : Fin s) (z : Z s) :
    wirtinger b i (fun y => (penalty y:ℂ)) z = (slope (tval z):ℂ) * (if b then z i else conj (z i)) :=
  (w_real_comp profile (tval_smooth.differentiable (by simp) z) (profile_deriv _) b i).trans
    (congrArg _ (tval_first b i z))

theorem penalty_levi (i j : Fin s) (z : Z s) :
    wirtinger true j (wirtinger false i (fun y => (penalty y:ℂ))) z =
      (slope (tval z):ℂ) * (if i=j then 1 else 0) + (accel (tval z):ℂ) * conj (z i) * z j := by
  have e : wirtinger false i (fun y => (penalty y:ℂ)) =
      fun z : Z s => (slope (tval z):ℂ) * conj (z i) := funext (penalty_first false i)
  have hs : Smooth (fun y : Z s => (slope (tval y):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (slope_smooth.comp tval_smooth)
  have hc : Smooth (fun y : Z s => conj (y i)) := Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i)
  rw [e,w_prod (hs.differentiable (by simp) z) (hc.differentiable (by simp) z),w_conj_coord,
    w_real_comp slope (tval_smooth.differentiable (by simp) z) (slope_deriv _) true j,tval_first]
  simp only [true_and,if_true,eq_comm]
  ring

def radialMatrix (z : Z s) (a b : ℝ) : Matrix (Fin s) (Fin s) ℂ := fun i j =>
  (a:ℂ) * (if i=j then 1 else 0) + (b:ℂ)*conj (z i)*z j

def quadratic (A : Matrix (Fin s) (Fin s) ℂ) (v : Z s) : ℂ := ∑ i, ∑ j, A i j * v i * conj (v j)
def normSum (v : Z s) : ℝ := ∑ i, ‖v i‖^2
def radialPair (z v : Z s) : ℂ := ∑ i, conj (z i) * v i

theorem quadratic_radial (a b : ℝ) (z v : Z s) :
    quadratic (radialMatrix z a b) v = ((a*normSum v+b*‖radialPair z v‖^2:ℝ):ℂ) := by
  have diag : (∑ i : Fin s, ∑ j : Fin s, (a:ℂ)*(if i=j then 1 else 0)*v i*conj (v j)) =
      (a:ℂ)*∑ i, v i*conj (v i) := by
    simp only [mul_ite,ite_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.mul_sum,mul_assoc]
  have bil : (∑ i, ∑ j, (b:ℂ)*conj (z i)*z j*v i*conj (v j)) =
      (b:ℂ)*(radialPair z v*conj (radialPair z v)) := by
    simp only [radialPair,map_sum,map_mul,Complex.conj_conj,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [quadratic,radialMatrix,add_mul,Finset.sum_add_distrib,diag,bil,
    normSum,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum]

theorem normSum_nonneg (v : Z s) : 0 ≤ normSum v := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem radial_cauchy (z v : Z s) : ‖radialPair z v‖^2 ≤ (den 1 z-1)*normSum v := by
  have sumz : (∑ i, ‖z i‖^2) = den 1 z-1 := by
    simp only [den,one_pow,one_mul,add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,pow_two,pow_two]
  have h : ‖radialPair z v‖ ≤ ∑ i, ‖z i‖*‖v i‖ := by
    simpa only [radialPair,norm_mul,RCLike.norm_conj] using norm_sum_le _ (fun i => conj (z i)*v i)
  have h2 := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr h
  exact h2.trans (by simpa only [sumz,normSum] using
    Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun i => ‖z i‖) (fun i => ‖v i‖))

theorem fs_lower (z v : Z s) :
    (den 1 z ^ 2)⁻¹ * normSum v ≤ (quadratic (hessian z) v).re := by
  have e : hessian z = radialMatrix z ((den 1 z)⁻¹) (-((den 1 z)^2)⁻¹) := by
    ext i j
    simp only [hessian,fsDen_eq,radialMatrix,Complex.ofReal_inv,Complex.ofReal_neg,Complex.ofReal_pow,inv_pow]
    ring
  rw [e,quadratic_radial,Complex.ofReal_re]
  have pos := den_pos 1 z
  have nz := pos.ne'
  have cs := radial_cauchy z v
  have id : (den 1 z)⁻¹*normSum v + (-(den 1 z^2)⁻¹)*‖radialPair z v‖^2 =
      (den 1 z^2)⁻¹*(den 1 z * normSum v - ‖radialPair z v‖^2) := by field_simp [nz]; ring
  rw [id]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
  linarith

def levi (z : Z s) : Matrix (Fin s) (Fin s) ℂ := fun i j =>
  wirtinger true j (wirtinger false i (fun y => (penalty y:ℂ))) z

theorem levi_formula (z v : Z s) : (quadratic (levi z) v).re =
    slope (tval z)*normSum v+accel (tval z)*‖radialPair z v‖^2 := by
  have eq : levi z = radialMatrix z (slope (tval z)) (accel (tval z)) := by ext i j; exact penalty_levi i j z
  rw [eq,quadratic_radial,Complex.ofReal_re]

theorem levi_lower (z v : Z s) :
    slope (tval z)*normSum v ≤ (quadratic (levi z) v).re := by
  rw [levi_formula]
  linarith [mul_nonneg (accel_nonneg (tval z)) (sq_nonneg ‖radialPair z v‖)]

def uniformConstant : ℝ := min (1/9) (Real.exp (-1))
theorem constant_pos : 0 < uniformConstant := lt_min (by norm_num) (Real.exp_pos _)

/-- A uniformly positive Euclidean complex Hessian on the entire chart.
The penalty itself vanishes on den ≤ 2, independently of the twist degree. -/
theorem uniform_levi_lower (z v : Z s) :
    uniformConstant * normSum v ≤ (quadratic (hessian z) v).re + (quadratic (levi z) v).re := by
  unfold uniformConstant
  have base := fs_lower z v
  have hlev := levi_lower z v
  have hv := normSum_nonneg v
  by_cases h : den 1 z ≤ 3
  · have d : (1:ℝ)/9 ≤ (den 1 z ^ 2)⁻¹ := by
      apply (le_inv_comm₀ (by norm_num) (sq_pos_of_pos (den_pos 1 z))).mpr
      norm_num
      nlinarith [sq_le_sq₀ (den_pos 1 z).le (by norm_num : (0:ℝ)≤3) |>.mpr h]
    have e := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans d : uniformConstant ≤ _) hv
    linarith [mul_nonneg (slope_nonneg (tval z)) hv]
  · have h' : 1 ≤ tval z := by unfold tval; linarith
    have e := mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (slope_far h') : uniformConstant ≤ _) hv
    linarith [mul_nonneg (inv_nonneg.mpr (sq_nonneg (den 1 z))) hv]

#print axioms uniform_levi_lower
#print axioms penalty_levi
end ADMath.AffineCurvatureBarrier
