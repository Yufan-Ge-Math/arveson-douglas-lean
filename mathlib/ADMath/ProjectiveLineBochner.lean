import ADMath.ProjectiveProbabilityGreen

/-! A polarized weighted Bochner identity for the actual projective line metric. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace ADMath.ProjectiveLineBochner
open ProjectiveCurvature ChartGreen FubiniStudyChart
variable {s : ℕ}

def pairing (k : ℕ) (f g : Scalar s) : ℂ :=
  ∫ z, conj (f z) * (lineMetric k z * g z)

def connection (k : ℕ) (i : Fin s) (f : Scalar s) (z : Z s) : ℂ :=
  wirtinger false i f z + (-(k:ℂ) * wirtinger false i potential z) * f z

private theorem line_smooth (k : ℕ) : Smooth (lineMetric (s := s) k) :=
  (fsDen_smooth.pow k).inv (fun z => pow_ne_zero _ (denominator_ne z))

private theorem potential_slope_smooth (i : Fin s) : Smooth (wirtinger false i potential) := by
  have e : wirtinger false i potential = fun z : Z s => (fsDen z)⁻¹ * conj (z i) :=
    funext (potential_first false i)
  rw [e]
  exact (fsDen_smooth.inv denominator_ne).mul (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i))

private theorem slope_smooth (k : ℕ) (i : Fin s) :
    Smooth (fun z : Z s => -(k:ℂ) * wirtinger false i potential z) :=
  contDiff_const.mul (potential_slope_smooth i)

theorem connection_smooth (k : ℕ) (i : Fin s) {f : Scalar s} (hf : Smooth f) :
    Smooth (connection k i f) :=
  (w_smooth hf false i).add ((slope_smooth k i).mul hf)

theorem connection_compact (k : ℕ) (i : Fin s) {f : Scalar s} (cf : HasCompactSupport f) :
    HasCompactSupport (connection k i f) := (compact_w cf false i).add cf.mul_left

private theorem integrable_pair (k : ℕ) {f g : Scalar s} (hf : Smooth f)
    (cf : HasCompactSupport f) (hg : Smooth g) :
    Integrable (fun z => conj (f z) * (lineMetric k z * g z)) :=
  ((Complex.conjCLE.contDiff.comp hf).mul ((line_smooth k).mul hg)).continuous.integrable_of_hasCompactSupport
    ((cf.comp_left (map_zero _)).mul_right)

theorem pair_symm (k : ℕ) (f g : Scalar s) : conj (pairing k f g) = pairing k g f := by
  unfold pairing
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  simp only [map_mul,Complex.conj_conj,lineMetric,fsDen_eq,map_inv₀,map_pow,Complex.conj_ofReal]
  ring

private theorem line_derivative (k : ℕ) (i : Fin s) (z : Z s) :
    wirtinger false i (lineMetric k) z =
      lineMetric k z * (-(k:ℂ) * wirtinger false i potential z) := by
  rw [w_lineMetric,potential_first]
  change (-((k:ℂ) * fsDen z ^ (k-1)) / (fsDen z ^ k)^2) * conj (z i) =
    (fsDen z ^ k)⁻¹ * (-(k:ℂ) * ((fsDen z)⁻¹ * conj (z i)))
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one,pow_succ, Nat.cast_succ]
    field_simp [denominator_ne z]
    ring

theorem green (k : ℕ) (i : Fin s) {f g : Scalar s} (hf : Smooth f)
    (cf : HasCompactSupport f) (hg : Smooth g) :
    pairing k (wirtinger true i f) g = -pairing k f (connection k i g) := by
  rw [pairing,scalar_green hf cf ((line_smooth k).mul hg) i,pairing]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [w_prod ((line_smooth k).differentiable (by simp) z) (hg.differentiable (by simp) z),line_derivative]
  unfold connection
  ring

theorem commutator (k : ℕ) (i j : Fin s) {g : Scalar s} (hg : Smooth g) (z : Z s) :
    connection k j (wirtinger true i g) z - wirtinger true i (connection k j g) z =
      (k:ℂ) * hessian z j i * g z := by
  have sl (z : Z s) : wirtinger true i (fun y : Z s => -(k:ℂ) * wirtinger false j potential y) z =
      -(k:ℂ) * hessian z j i := by
    rw [w_prod (differentiableAt_const _) ((potential_slope_smooth j).differentiable (by simp) z),potential_hessian]
    have zero : wirtinger true i (fun _ : Z s => -(k:ℂ)) z = 0 := by
      change (2:ℂ)⁻¹ * (fderiv ℝ (fun _ : Z s => -(k:ℂ)) z _ + _ * fderiv ℝ (fun _ : Z s => -(k:ℂ)) z _) = 0
      simp
    rw [zero,mul_zero,add_zero]
  unfold connection
  rw [w_add ((w_smooth hg false j).differentiable (by simp) z)
      (((slope_smooth k j).mul hg).differentiable (by simp) z),
    w_prod ((slope_smooth k j).differentiable (by simp) z) (hg.differentiable (by simp) z),
    sl,KahlerChern.wirtinger_commute hg false true]
  ring

theorem hessian_smooth (i j : Fin s) : Smooth (fun z : Z s => hessian z i j) := by
  have e : (fun z : Z s => hessian z i j) = wirtinger true j (wirtinger false i potential) :=
    funext fun z => (potential_hessian i j z).symm
  rw [e]
  exact w_smooth (potential_slope_smooth i) true j

/-- All mixed coordinate terms are retained. In particular the diagonal
specialization is a difference of two squared norms and an actual curvature integral. -/
theorem polarized_bochner (k : ℕ) (i j : Fin s) {f g : Scalar s} (hf : Smooth f)
    (cf : HasCompactSupport f) (hg : Smooth g) (cg : HasCompactSupport g) :
    pairing k (connection k i f) (connection k j g) =
      pairing k (wirtinger true j f) (wirtinger true i g) +
      pairing k f (fun z => (k:ℂ) * hessian z j i * g z) := by
  have a := congrArg (fun z : ℂ => conj z)
    (green k i (connection_smooth k j hg) (connection_compact k j cg) hf)
  simp only [map_neg,pair_symm] at a
  have b := green k j hf cf (w_smooth hg true i)
  have rev : pairing k (connection k i f) (connection k j g) =
      -pairing k f (wirtinger true i (connection k j g)) := by rw [a,neg_neg]
  rw [b,rev]
  have int₁ := integrable_pair k hf cf (connection_smooth k j (w_smooth hg true i))
  have int₂ := integrable_pair k hf cf (w_smooth (connection_smooth k j hg) true i)
  have eq : pairing k f (fun z => (k:ℂ) * hessian z j i * g z) =
      pairing k f (connection k j (wirtinger true i g)) -
        pairing k f (wirtinger true i (connection k j g)) := by
    unfold pairing
    rw [← integral_sub int₁ int₂]
    apply integral_congr_ae
    filter_upwards with z
    rw [← commutator k i j hg z]
    ring
  rw [eq]
  ring

private theorem pair_self_real (k : ℕ) (f : Scalar s) :
    pairing k f f = ((∫ z, ((den 1 z)^k)⁻¹ * ‖f z‖^2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  unfold pairing
  apply integral_congr_ae
  filter_upwards with z
  rw [lineMetric,fsDen_eq,Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  simp only [Complex.ofReal_inv,Complex.ofReal_pow]
  ring

theorem pair_self_nonneg (k : ℕ) (f : Scalar s) : 0 ≤ (pairing k f f).re := by
  rw [pair_self_real,Complex.ofReal_re]
  apply integral_nonneg
  intro z
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (den_pos 1 z).le _)) (sq_nonneg _)

section ProjectiveLine
open ProjectiveMeasure HopfCoordinates ProjectiveAtlas ProjectiveChartVolume
open ProjectiveChartTransport ProjectiveProbabilityGreen ChartMetricGreen
open scoped ADMath.ProjectiveMeasure ENNReal

private theorem den1 (z : Z 1) : fsDen z = 1 + z 0 * conj (z 0) := by
  simp [fsDen,Fin.sum_univ_one]

theorem line_hessian (z : Z 1) : hessian z 0 0 = (fsDen z ^ 2)⁻¹ := by
  have h := den1 z
  simp only [hessian,if_pos rfl,mul_one]
  field_simp [denominator_ne z]
  rw [h]
  ring

theorem line_cotangent (z : Z 1) : ProjectiveOneForms.cotangent z 0 0 = fsDen z ^ 2 := by
  rw [ProjectiveOneForms.cotangent_apply,if_pos rfl,mul_comm (conj _) _,← den1,pow_two]

def raised (u : Scalar 1) : Scalar 1 := fun z => fsDen z ^ 2 * u z

def formalAdjoint (k : ℕ) (u : Scalar 1) : Scalar 1 :=
  fun z => -(fsDen z ^ 2 * connection k 0 u z)

/-- Raising the (0,1) coordinate is the anticanonical twist in complex dimension one. -/
theorem raised_derivative (k : ℕ) {u : Scalar 1} (hu : Smooth u) (z : Z 1) :
    connection (k+2) 0 (raised u) z = -formalAdjoint k u z := by
  have sq : (fun z : Z 1 => fsDen z ^ 2) = fun z => fsDen z * fsDen z := by funext y; rw [pow_two]
  unfold connection formalAdjoint raised
  rw [w_prod ((fsDen_smooth.pow 2).differentiable (by simp) z) (hu.differentiable (by simp) z)]
  rw [sq,w_prod (fsDen_smooth.differentiable (by simp) z) (fsDen_smooth.differentiable (by simp) z),
    w_fsDen,potential_first]
  simp only [Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_ofNat,connection,potential_first,neg_neg]
  field_simp [denominator_ne z]
  ring

private theorem integral_probability (g : Scalar 1) :
    (∫ x, g (coords x) ∂projectiveVolume 1) =
      (normalization 1 : ℂ) * ∫ z, density z * g z := by
  rw [integral_coords,chartMeasure,integral_withDensity_eq_integral_toReal_smul
    ((continuous_weight 1).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (weight_pos z).le,Complex.real_smul,weight_eq,mul_assoc]

/-- The degree-zero and degree-one integrands use the line and cotangent metrics. -/
def zeroPair (k : ℕ) (f g : Scalar 1) : ℂ :=
  ∫ x, conj (f (coords x)) * (lineMetric k (coords x) * g (coords x)) ∂projectiveVolume 1

def onePair (k : ℕ) (f g : Scalar 1) : ℂ :=
  ∫ x, conj (f (coords x)) * (lineMetric k (coords x) *
      (ProjectiveOneForms.cotangent (coords x) 0 0 * g (coords x))) ∂projectiveVolume 1

theorem affine_zeroPair (k : ℕ) (f g : Scalar 1) :
    zeroPair k f g = (normalization 1 : ℂ) * pairing (k+2) f g := by
  unfold zeroPair
  rw [integral_probability (fun z => conj (f z) * (lineMetric k z * g z))]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [density,lineMetric,pow_add,mul_inv_rev]
  ring

theorem affine_onePair (k : ℕ) (f g : Scalar 1) :
    onePair k f g = (normalization 1 : ℂ) * pairing k f g := by
  unfold onePair
  rw [integral_probability (fun z => conj (f z) * (lineMetric k z * (ProjectiveOneForms.cotangent z 0 0 * g z)))]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [line_cotangent]
  change (fsDen z ^ 2)⁻¹ * _ = _
  field_simp [denominator_ne z]
  ring

theorem green_line (k : ℕ) {f u : Scalar 1} (hf : Smooth f)
    (cf : HasCompactSupport f) (hu : Smooth u) :
    onePair k (wirtinger true 0 f) u = zeroPair k f (formalAdjoint k u) := by
  rw [affine_onePair,affine_zeroPair,green k 0 hf cf hu]
  congr 1
  unfold pairing
  rw [←integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  unfold formalAdjoint lineMetric
  rw [pow_add]
  field_simp [denominator_ne z]
  ring

theorem line_energy (k : ℕ) {u : Scalar 1} (hu : Smooth u) (cu : HasCompactSupport u) :
    zeroPair k (formalAdjoint k u) (formalAdjoint k u) =
      (normalization 1 : ℂ) * pairing (k+2) (wirtinger true 0 (raised u)) (wirtinger true 0 (raised u)) +
        (k+2:ℂ) * onePair k u u := by
  have hr : Smooth (raised u) := (fsDen_smooth.pow 2).mul hu
  have cr : HasCompactSupport (raised u) := cu.mul_left
  have h := polarized_bochner (k+2) 0 0 hr cr hr cr
  have eq : connection (k+2) 0 (raised u) = fun z => -formalAdjoint k u z :=
    funext (raised_derivative k hu)
  have pos (f : Scalar 1) : pairing (k+2) (fun z => -f z) (fun z => -f z) = pairing (k+2) f f := by
    unfold pairing
    simp only [map_neg,mul_neg,neg_mul,neg_neg]
  rw [eq,pos] at h
  have curv : pairing (k+2) (raised u) (fun z => ((k+2:ℕ):ℂ) * hessian z 0 0 * raised u z) =
      (k+2:ℂ) * pairing k u u := by
    unfold pairing
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [line_hessian]
    simp only [raised,map_mul,map_pow,fsDen_eq,Complex.conj_ofReal,lineMetric,fsDen_eq,
      pow_add,Nat.cast_add,Nat.cast_ofNat]
    have hn : (den 1 z : ℂ) ≠ 0 := by exact_mod_cast (den_pos 1 z).ne'
    field_simp [hn]
    ring
  rw [curv] at h
  rw [affine_zeroPair,affine_onePair,h]
  ring

/-- The unconditioned k+2 coercivity on compactly supported smooth chart one-forms. -/
theorem line_gap (k : ℕ) {u : Scalar 1} (hu : Smooth u) (cu : HasCompactSupport u) :
    ((k:ℝ)+2) * (onePair k u u).re ≤ (zeroPair k (formalAdjoint k u) (formalAdjoint k u)).re := by
  rw [line_energy k hu cu]
  have hn : 0 ≤ normalization 1 := by
    rw [normalization_eq]
    positivity
  have hp := mul_nonneg hn (pair_self_nonneg (k+2) (wirtinger true 0 (raised u)))
  have cast : ((k:ℂ)+2) = (((k:ℝ)+2 : ℝ):ℂ) := by norm_cast
  rw [cast, Complex.add_re]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith

end ProjectiveLine
#print axioms line_gap
#print axioms polarized_bochner
end ADMath.ProjectiveLineBochner
