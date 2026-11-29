import ADMath.AffineCurvatureBarrier
import ADMath.ProjectiveLineBochner

/-! Scalar twists of the actual matrix Chern connection at every chart
point, including the nonanalytic smooth penalty used for affine estimates. -/
noncomputable section
open Matrix
open scoped ComplexConjugate ContDiff
namespace ADMath.ScalarChernTwist
open ProjectiveCurvature ChartGreen KahlerChern MatrixBochner FubiniStudyChart AffineCurvatureBarrier
variable {s q t : ℕ}

def change (h : Scalar s) (H : Metric s q) : Metric s q := fun u v z => h z * H u v z

theorem change_smooth {h : Scalar s} (hh : Smooth h) {H : Metric s q} (hH : Regular H) :
    Regular (change h H) := fun u v => hh.mul (hH u v)

theorem change_det {h : Scalar s} (hn : ∀ z, h z ≠ 0) {H : Metric s q} (nd : Nonsingular H) :
    Nonsingular (change h H) := by
  intro z
  have eq : matrix (change h H) z = h z • matrix H z := rfl
  rw [eq,Matrix.det_smul]
  exact ((isUnit_iff_ne_zero.mpr (hn z)).pow _).mul (nd z)

theorem change_inverse {h : Scalar s} (hn : ∀ z, h z ≠ 0) {H : Metric s q} (nd : Nonsingular H)
    (u v : Fin q) (z : Z s) : inverse (change h H) u v z = (h z)⁻¹ * inverse H u v z := by
  have eq : matrix (change h H) z = h z • matrix H z := rfl
  unfold inverse
  rw [eq]
  letI := invertibleOfNonzero (hn z)
  rw [(matrix H z).inv_smul (h z) (nd z),Matrix.smul_apply,invOf_eq_inv,smul_eq_mul]

theorem change_christoffel {h : Scalar s} (hh : Smooth h) (hn : ∀ z, h z ≠ 0)
    {H : Metric s q} (hH : Regular H) (nd : Nonsingular H) {a : Fin s → Scalar s}
    (slope : ∀ i z, wirtinger false i h z = h z * a i z) (j : Fin s) (u v : Fin q) (z : Z s) :
    christoffel (change h H) j u v z = christoffel H j u v z + a j z * (if u=v then 1 else 0) := by
  have undo : (∑ l, inverse H u l z * H l v z) = if u=v then 1 else 0 :=
    (congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M u v)
      ((matrix H z).nonsing_inv_mul (nd z))).trans Matrix.one_apply
  have term (l : Fin q) :
      inverse (change h H) u l z * wirtinger false j (change h H l v) z =
      inverse H u l z * wirtinger false j (H l v) z + a j z * (inverse H u l z * H l v z) := by
    rw [change_inverse hn nd]
    change _ * wirtinger false j (fun y => h y * H l v y) z = _
    rw [w_prod (hh.differentiable (by simp) z) ((hH l v).differentiable (by simp) z),slope]
    field_simp [hn z]
    ring
  simp only [christoffel,term,Finset.sum_add_distrib,←Finset.mul_sum,undo]

private theorem w_const (c : ℂ) (b : Bool) (i : Fin s) (z : Z s) :
    wirtinger b i (fun _ : Z s => c) z = 0 := by
  change (2:ℂ)⁻¹ * (fderiv ℝ (fun _ : Z s => c) z _ + _ * fderiv ℝ (fun _ : Z s => c) z _) = 0
  simp

theorem change_curvature {h : Scalar s} (hh : Smooth h) (hn : ∀ z, h z ≠ 0)
    {H : Metric s q} (hH : Regular H) (nd : Nonsingular H) {a : Fin s → Scalar s}
    (ha : ∀ j, Smooth (a j)) (slope : ∀ i z, wirtinger false i h z = h z * a i z)
    (j i : Fin s) (g : Section s q) (u : Fin q) (z : Z s) :
    curvature (change h H) j i g u z =
      curvature H j i g u z - wirtinger true i (a j) z * g u z := by
  have gamma (v) : christoffel (change h H) j u v =
      fun y => christoffel H j u v y + a j y * (if u=v then 1 else 0) :=
    funext (change_christoffel hh hn hH nd slope j u v)
  have d (v : Fin q) : wirtinger true i (christoffel (change h H) j u v) z =
      wirtinger true i (christoffel H j u v) z + (if u=v then 1 else 0) * wirtinger true i (a j) z := by
    rw [gamma,w_add ((connection_smooth H hH nd j u v).differentiable (by simp) z)
      (((ha j).mul contDiff_const).differentiable (by simp) z),
      w_prod ((ha j).differentiable (by simp) z) (differentiableAt_const _),w_const,mul_zero,zero_add]
  simp only [curvature,d,add_mul,Finset.sum_add_distrib,ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring

theorem const_w (c : ℂ) {f : Scalar s} (hf : Smooth f) (b : Bool) (i : Fin s) (z : Z s) :
    wirtinger b i (fun y => c * f y) z = c * wirtinger b i f z := by
  rw [w_prod (differentiableAt_const _) (hf.differentiable (by simp) z),w_const,mul_zero,add_zero]

def attenuation (n : ℕ) (z : Z s) : ℂ := (Real.exp (-(n:ℝ) * penalty z) : ℂ)

theorem attenuation_smooth (n : ℕ) : Smooth (@attenuation s n) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul penalty_smooth))

theorem attenuation_ne (n : ℕ) (z : Z s) : attenuation n z ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem attenuation_bound (n : ℕ) (z : Z s) : ‖attenuation n z‖ ≤ 1 := by
  rw [attenuation,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (penalty_nonneg z)

theorem attenuation_inner (n : ℕ) {z : Z s} (hz : den 1 z ≤ 2) : attenuation n z = 1 := by
  simp only [attenuation,penalty_zero hz,mul_zero,Real.exp_zero,Complex.ofReal_one]

private theorem d_exp {f : Scalar s} (hf : Smooth f) (b : Bool) (i : Fin s) (z : Z s) :
    wirtinger b i (fun y => Complex.exp (f y)) z = Complex.exp (f z)*wirtinger b i f z := by
  let d := fderiv ℝ f z
  let m : ℂ →L[ℝ] ℂ := ((Complex.exp (f z)) • (1 : ℂ →L[ℝ] ℂ))
  have eq : fderiv ℝ (fun y => Complex.exp (f y)) z = m.comp d := by
    have h := (((Complex.hasDerivAt_exp (f z)).hasFDerivAt.restrictScalars ℝ).comp z
      (hf.differentiable (by simp) z).hasFDerivAt).fderiv
    convert h using 1
    ext v
    simp [m,d,mul_comm]
  change (2:ℂ)⁻¹ * (fderiv ℝ (fun y => Complex.exp (f y)) z _ + _ * fderiv ℝ (fun y => Complex.exp (f y)) z _) =
    Complex.exp (f z) * ((2:ℂ)⁻¹ * (d _ + _ * d _))
  rw [eq]
  simp only [m,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,smul_eq_mul]
  ring

private theorem penalty_complex : Smooth (fun y : Z s => (penalty y:ℂ)) :=
  Complex.ofRealCLM.contDiff.comp penalty_smooth

theorem attenuation_deriv (n : ℕ) (j : Fin s) (z : Z s) :
    wirtinger false j (attenuation n) z = attenuation n z *
      (-(n:ℂ) * wirtinger false j (fun y => (penalty y:ℂ)) z) := by
  have e : attenuation n = fun y : Z s => Complex.exp (-(n:ℂ) * (penalty y:ℂ)) := by
    funext y; simp [attenuation,Complex.ofReal_exp,Complex.ofReal_mul]
  rw [e,d_exp (contDiff_const.mul penalty_complex),const_w _ penalty_complex]

theorem penalized_curvature (n : ℕ) {H : Metric s q} (hH : Regular H) (nd : Nonsingular H)
    (j i : Fin s) (g : Section s q) (u : Fin q) (z : Z s) :
    curvature (change (attenuation n) H) j i g u z =
      curvature H j i g u z + (n:ℂ) * levi z j i * g u z := by
  rw [change_curvature (attenuation_smooth n) (attenuation_ne n) hH nd
    (fun j => contDiff_const.mul (w_smooth penalty_complex false j)) (attenuation_deriv n),const_w]
  · change _ - (-(n:ℂ) * levi z j i)*g u z = _
    ring
  · exact w_smooth penalty_complex false j

theorem positive_line_smooth (k : ℕ) : Smooth (@lineMetric s k) :=
  (fsDen_smooth.pow k).inv (fun z => pow_ne_zero _ (denominator_ne z))

theorem positive_line_ne (k : ℕ) (z : Z s) : lineMetric k z ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ (denominator_ne z))

private theorem potential_first_smooth (i : Fin s) : Smooth (wirtinger false i potential) := by
  have e : wirtinger false i potential = fun z : Z s => (fsDen z)⁻¹ * conj (z i) :=
    funext (potential_first false i)
  rw [e]
  exact (fsDen_smooth.inv denominator_ne).mul (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i))

theorem positive_line_deriv (k : ℕ) (i : Fin s) (z : Z s) :
    wirtinger false i (lineMetric k) z = lineMetric k z * (-(k:ℂ) * wirtinger false i potential z) := by
  rw [w_lineMetric,potential_first]
  change (-((k:ℂ) * fsDen z ^ (k-1)) / (fsDen z ^ k)^2) * conj (z i) =
    (fsDen z ^ k)⁻¹ * (-(k:ℂ) * ((fsDen z)⁻¹ * conj (z i)))
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one,pow_succ,Nat.cast_succ]
    field_simp [denominator_ne z]
    ring

theorem line_curvature (k : ℕ) {H : Metric s q} (hH : Regular H) (nd : Nonsingular H)
    (j i : Fin s) (g : Section s q) (u : Fin q) (z : Z s) :
    curvature (change (lineMetric k) H) j i g u z =
      curvature H j i g u z + (k:ℂ)*hessian z j i*g u z := by
  rw [change_curvature (positive_line_smooth k) (positive_line_ne k) hH nd
    (fun j => contDiff_const.mul (potential_first_smooth j)) (positive_line_deriv k),const_w _ (potential_first_smooth j),
    potential_hessian]
  ring

/-- The complete-space weight agrees with the manuscript's volume-absorbed metric
on the fixed inner chart and adds exactly n times the barrier Levi form everywhere. -/
theorem projective_penalty_curvature (k n : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) (j i : Fin s) (g : Section s q) (u : Fin q) (z : Z s) :
    curvature (change (attenuation n) (ProjectiveRaisedOne.weighted (twistedGram k r F))) j i g u z =
      curvature (physicalGram r F) j i g u z +
        (((k+s+1:ℕ):ℂ) * hessian z j i + (n:ℂ) * levi z j i) * g u z := by
  have eq : ProjectiveRaisedOne.weighted (twistedGram k r F) =
      change (lineMetric (k+s+1)) (physicalGram r F) := by
    funext a b y
    simp only [ProjectiveRaisedOne.weighted,twistedGram,ChartMetricGreen.density,change,lineMetric,
      show k+s+1=k+(s+1) by omega,pow_add,_root_.mul_inv_rev,mul_assoc]
  rw [eq,penalized_curvature n (change_smooth (positive_line_smooth _) (physicalGram_smooth hr F))
    (change_det (positive_line_ne _) (ChartMetricGreen.physical_det hr hF)),
    line_curvature _ (physicalGram_smooth hr F) (ChartMetricGreen.physical_det hr hF)]
  ring

#print axioms projective_penalty_curvature
end ADMath.ScalarChernTwist
