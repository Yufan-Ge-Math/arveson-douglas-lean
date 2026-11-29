import ADMath.ProjectiveChartCapacity

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Weighted L² graph approximation for projective-line one-forms. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology ComplexConjugate
namespace ADMath.ProjectiveLineGraph
open ProjectiveCurvature ChartGreen ProjectiveLineBochner ProjectiveChartCapacity ProjectiveChartVolume

def weight (k : ℕ) (z : Plane) : ℝ := ((den 1 z)^k)⁻¹
def mass (k : ℕ) (f : Scalar 1) (z : Plane) : ℝ := weight k z * ‖f z‖^2
def squared (k : ℕ) (f : Scalar 1) : ℝ := ∫ z, mass k f z
def intrinsic (k : ℕ) (u : Scalar 1) (z : Plane) : ℝ := (den 1 z)^2 * mass k u z
def localized (N : ℕ) (u : Scalar 1) (z : Plane) : ℂ := cutoff N z * u z

theorem weight_positive (k : ℕ) (z : Plane) : 0 < weight k z :=
  inv_pos.mpr (pow_pos (den_pos 1 z) k)

theorem continuous_den : Continuous (fun z : Plane => den 1 z) := by
  simpa only [Function.comp_def,fsDen_eq,Complex.ofReal_re] using Complex.continuous_re.comp (@fsDen_smooth 1).continuous

theorem continuous_weight (k : ℕ) : Continuous (weight k) :=
  (continuous_den.pow k).inv₀ (fun z => pow_ne_zero k (den_pos 1 z).ne')

theorem mass_nonneg (k : ℕ) (f : Scalar 1) (z : Plane) : 0 ≤ mass k f z :=
  mul_nonneg (weight_positive k z).le (sq_nonneg _)

theorem mass_cont {f : Scalar 1} (hf : Continuous f) (k : ℕ) : Continuous (mass k f) :=
  (continuous_weight k).mul (hf.norm.pow 2)

theorem squared_eq_pair (k : ℕ) (f : Scalar 1) : (pairing k f f).re = squared k f := by
  have eq : pairing k f f = (squared k f : ℂ) := by
    unfold squared pairing
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with z
    rw [lineMetric,fsDen_eq,mass,weight,Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    simp only [Complex.ofReal_inv,Complex.ofReal_pow]
    ring
  rw [eq,Complex.ofReal_re]

theorem squared_affine (k : ℕ) (f : Scalar 1) :
    (onePair k f f).re = normalization 1 * squared k f ∧
    (zeroPair k f f).re = normalization 1 * squared (k+2) f := by
  simp only [affine_onePair,affine_zeroPair,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,squared_eq_pair,and_self]

theorem localized_smooth (N : ℕ) {u : Scalar 1} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (localized N u) := (cutoff_smooth N).mul hu

theorem localized_compact (N : ℕ) (u : Scalar 1) : HasCompactSupport (localized N u) :=
  (cutoff_compact N).mul_right

theorem localized_error (k : ℕ) {f : Scalar 1} (hf : Continuous f) (hi : Integrable (mass k f)) :
    Tendsto (fun N => squared k (localized N f - f)) atTop (𝓝 0) := by
  have d (N : ℕ) (z : Plane) :
      mass k (localized N f - f) z ≤ 4 * mass k f z := by
    have fac : (localized N f - f) z = (cutoff N z - 1)*f z := by simp [localized,sub_mul]
    have hn : ‖cutoff N z - 1‖ ≤ 2 := by
      calc _ ≤ ‖cutoff N z‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
           _ ≤ 2 := by rw [norm_one]; linarith [cutoff_bound N z]
    rw [mass,fac,norm_mul,mul_pow]
    unfold mass
    nlinarith [mul_nonneg (mul_nonneg (weight_positive k z).le (sq_nonneg ‖f z‖))
      (sub_nonneg.mpr (sq_le_sq₀ (norm_nonneg _) (by norm_num) |>.mpr hn))]
  have h := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun N => mass k (localized N f-f)) (f := fun _ => (0:ℝ)) (fun z => 4 * mass k f z)
    (fun N => (mass_cont ((((cutoff_smooth N).continuous.mul hf).sub hf)) k).aestronglyMeasurable)
    (hi.const_mul 4)
    (fun N => Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mass_nonneg ..)]; exact d N z)
    (Filter.Eventually.of_forall fun z => by
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_cutoff z] with N hn
      simp [mass,localized,hn])
  simpa [squared] using h

theorem adjoint_localized (k N : ℕ) {u : Scalar 1} (hu : ContDiff ℝ ∞ u) (z : Plane) :
    formalAdjoint k (localized N u) z = cutoff N z * formalAdjoint k u z -
      fsDen z ^ 2 * (wirtinger false 0 (cutoff N) z) * u z := by
  unfold formalAdjoint connection localized
  rw [w_prod ((cutoff_smooth N).differentiable (by simp) z) (hu.differentiable (by simp) z)]
  ring

theorem adjoint_smooth (k : ℕ) {u : Scalar 1} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (formalAdjoint k u) :=
  ((fsDen_smooth.pow 2).mul (connection_smooth k 0 hu)).neg

theorem adjoint_compact (k : ℕ) {u : Scalar 1} (cu : HasCompactSupport u) :
    HasCompactSupport (formalAdjoint k u) :=
  ((connection_compact k 0 cu).mul_left (f := fun z : Plane => fsDen z^2)).comp_left
    (g := fun w : ℂ => -w) neg_zero

def commError (N : ℕ) (u : Scalar 1) (z : Plane) : ℂ :=
  fsDen z ^ 2 * (wirtinger false 0 (cutoff N) z) * u z

theorem commutator_mass (k N : ℕ) (u : Scalar 1) (z : Plane) :
    mass (k+2) (commError N u) z = intrinsic k u z * ‖wirtinger false 0 (cutoff N) z‖^2 := by
  simp only [mass,intrinsic,weight,commError,norm_mul,norm_pow,fsDen_eq,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (den_pos 1 z),mul_pow,pow_add]
  field_simp [(den_pos 1 z).ne']
  ring

theorem commutator_error (k : ℕ) (u : Scalar 1) {M : ℝ} (_hM : 0 ≤ M)
    (bound : ∀ z, intrinsic k u z ≤ M) :
    Tendsto (fun N => squared (k+2) (commError N u)) atTop (𝓝 0) := by
  have up (N : ℕ) : squared (k+2) (commError N u) ≤ M * energy false (cutoff N) := by
    rw [energy,← integral_const_mul]
    apply integral_mono_of_nonneg (ae_of_all _ (fun z => mass_nonneg (k+2) (commError N u) z))
      ((energy_integrable (cutoff_smooth N) (cutoff_compact N) false).const_mul M)
    filter_upwards with z
    rw [commutator_mass]
    exact mul_le_mul_of_nonneg_right (bound z) (sq_nonneg _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (energy_tends_zero false).const_mul M)
    (fun N => integral_nonneg (fun z => mass_nonneg (k+2) (commError N u) z)) up

theorem integrable_compact (k : ℕ) {f : Scalar 1} (hf : Continuous f) (cf : HasCompactSupport f) :
    Integrable (mass k f) :=
  (mass_cont hf k).integrable_of_hasCompactSupport
    ((cf.comp_left (g := fun v : ℂ => ‖v‖^2) (by simp)).mul_left)

theorem mass_sub (k : ℕ) (f g : Scalar 1) (z : Plane) :
    mass k (f-g) z ≤ 2 * mass k f z + 2 * mass k g z := by
  have h := sq_le_sq₀ (norm_nonneg (f z-g z)) (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr
    (norm_sub_le (f z) (g z))
  have hs : ‖f z-g z‖^2 ≤ 2*‖f z‖^2+2*‖g z‖^2 := by nlinarith [sq_nonneg (‖f z‖-‖g z‖)]
  simpa only [mass,Pi.sub_apply,mul_add,mul_left_comm (weight k z) 2] using
    mul_le_mul_of_nonneg_left hs (weight_positive k z).le

theorem integrable_sub (k : ℕ) {f g : Scalar 1} (hf : Continuous f) (hg : Continuous g)
    (iF : Integrable (mass k f)) (iG : Integrable (mass k g)) : Integrable (mass k (f-g)) := by
  apply ((iF.const_mul 2).add (iG.const_mul 2)).mono' (mass_cont (hf.sub hg) k).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (mass_nonneg ..)]
  exact mass_sub k f g z

theorem integral_sub_bound (k : ℕ) {f g : Scalar 1} (iF : Integrable (mass k f)) (iG : Integrable (mass k g)) :
    squared k (f-g) ≤ 2 * squared k f + 2 * squared k g := by
  unfold squared
  rw [← integral_const_mul,← integral_const_mul,←integral_add (iF.const_mul 2) (iG.const_mul 2)]
  exact integral_mono_of_nonneg (ae_of_all _ (fun z => mass_nonneg k (f-g) z))
    ((iF.const_mul 2).add (iG.const_mul 2)) (ae_of_all _ (mass_sub k f g))

private theorem comm_cont (N : ℕ) {u : Scalar 1} (hu : Continuous u) : Continuous (commError N u) :=
  (((fsDen_smooth.continuous.pow 2).mul (w_smooth (cutoff_smooth N) false 0).continuous)).mul hu

private theorem comm_compact (N : ℕ) (u : Scalar 1) : HasCompactSupport (commError N u) :=
  ((compact_w (cutoff_compact N) false 0).mul_left (f := fun z : Plane => fsDen z ^ 2)).mul_right

/-- The same actual cutoff approximates the one-form and its formal adjoint
in their respective weighted L² graph components. -/
theorem graph_approximation (k : ℕ) {u : Scalar 1} (hu : ContDiff ℝ ∞ u)
    (iu : Integrable (mass k u)) (iA : Integrable (mass (k+2) (formalAdjoint k u)))
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ z, intrinsic k u z ≤ M) :
    Tendsto (fun N => squared k (localized N u-u)) atTop (𝓝 0) ∧
    Tendsto (fun N => squared (k+2) (formalAdjoint k (localized N u)-formalAdjoint k u)) atTop (𝓝 0) := by
  refine ⟨localized_error k hu.continuous iu,?_⟩
  let a := formalAdjoint k u
  have ha : Continuous a := (adjoint_smooth k hu).continuous
  have ep := localized_error (k+2) ha iA
  have ec := commutator_error k u hM bound
  have up (N : ℕ) : squared (k+2) (formalAdjoint k (localized N u)-formalAdjoint k u) ≤
      2*squared (k+2) (localized N a-a) + 2*squared (k+2) (commError N u) := by
    have eq : formalAdjoint k (localized N u)-formalAdjoint k u = (localized N a-a) - commError N u := by
      funext z
      simp only [Pi.sub_apply,adjoint_localized k N hu,localized,a,commError]
      ring
    rw [eq]
    exact integral_sub_bound _
      (integrable_sub _ ((cutoff_smooth N).continuous.mul ha) ha
        (integrable_compact _ ((cutoff_smooth N).continuous.mul ha) (localized_compact N a)) iA)
      (integrable_compact _ (comm_cont N hu.continuous) (comm_compact N u))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (ep.const_mul 2).add (ec.const_mul 2))
    (fun N => integral_nonneg (fun z => mass_nonneg _ _ z)) up

private theorem young (k : ℕ) {f g : Scalar 1} (iG : Integrable (mass k g))
    (iE : Integrable (mass k (f-g))) {e : ℝ} (he : 0 < e) :
    squared k f ≤ (1+e)*squared k g + (1+e⁻¹)*squared k (f-g) := by
  have hs (z : Plane) : ‖f z‖ ≤ ‖g z‖ + ‖f z - g z‖ := by
    simpa only [add_sub_cancel] using norm_add_le (g z) (f z-g z)
  have hh (z : Plane) : ‖f z‖^2 ≤ (1+e)*‖g z‖^2+(1+e⁻¹)*‖f z-g z‖^2 := by
    have s := sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr (hs z)
    have t : 0 ≤ e⁻¹ * (e*‖g z‖-‖f z-g z‖)^2 := mul_nonneg (inv_nonneg.mpr he.le) (sq_nonneg _)
    have id : (1+e)*‖g z‖^2+(1+e⁻¹)*‖f z-g z‖^2 - (‖g z‖+‖f z-g z‖)^2 =
        e⁻¹ * (e*‖g z‖-‖f z-g z‖)^2 := by field_simp [he.ne']; ring
    linarith
  unfold squared
  rw [←integral_const_mul,←integral_const_mul,←integral_add (iG.const_mul _) (iE.const_mul _)]
  apply integral_mono_of_nonneg (ae_of_all _ (fun z => mass_nonneg k f z))
    ((iG.const_mul _).add (iE.const_mul _))
  filter_upwards with z
  simpa only [mass,Pi.sub_apply,mul_add,mul_left_comm (weight k z)] using
    mul_le_mul_of_nonneg_left (hh z) (weight_positive k z).le

private theorem localized_mass_tendsto (k : ℕ) {f : Scalar 1} (hf : Continuous f)
    (ii : Integrable (mass k f)) :
    Tendsto (fun N => squared k (localized N f)) atTop (𝓝 (squared k f)) := by
  apply tendsto_integral_of_dominated_convergence (mass k f)
    (fun N => (mass_cont ((cutoff_smooth N).continuous.mul hf) k).aestronglyMeasurable) ii
  · intro N
    filter_upwards with z
    simp only [localized,mass]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_positive k z).le (sq_nonneg _)),norm_mul,mul_pow]
    have hh : ‖cutoff N z‖^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (cutoff_bound N z) 2
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hh) (weight_positive k z).le
  · filter_upwards with z
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_cutoff z] with N hn
    simp only [localized,mass,hn,one_mul]

/-- Noncompact affine coefficients with finite graph norm and bounded intrinsic
one-form norm satisfy the exact projective k+2 inequality. -/
theorem graph_gap (k : ℕ) {u : Scalar 1} (hu : ContDiff ℝ ∞ u)
    (iu : Integrable (mass k u)) (iA : Integrable (mass (k+2) (formalAdjoint k u)))
    {M : ℝ} (hM : 0 ≤ M) (bound : ∀ z, intrinsic k u z ≤ M) :
    ((k:ℝ)+2)*(onePair k u u).re ≤ (zeroPair k (formalAdjoint k u) (formalAdjoint k u)).re := by
  have normPos : 0 < normalization 1 := by rw [normalization_eq]; positivity
  let a := formalAdjoint k u
  have hA : Continuous a := (adjoint_smooth k hu).continuous
  let aN N := formalAdjoint k (localized N u)
  have cN (N) : Continuous (aN N) := (adjoint_smooth k (localized_smooth _ hu)).continuous
  have iN (N) : Integrable (mass (k+2) (aN N)) :=
    integrable_compact _ (cN N) (adjoint_compact _ (localized_compact N u))
  have gap (N) : ((k:ℝ)+2)*squared k (localized N u) ≤ squared (k+2) (aN N) := by
    have h := line_gap k (localized_smooth N hu) (localized_compact N u)
    rw [(squared_affine k _).1,(squared_affine k _).2,mul_left_comm] at h
    exact (mul_le_mul_left normPos).mp h
  have lim := (graph_approximation k hu iu iA hM bound).2
  have ap := (localized_mass_tendsto k hu.continuous iu).const_mul ((k:ℝ)+2)
  have approx {e : ℝ} (he : 0<e) : ((k:ℝ)+2)*squared k u ≤ (1+e)*squared (k+2) a := by
    have eN (N) := young (f := aN N) (g := a) (k+2) iA (integrable_sub _ (cN N) hA (iN N) iA) he
    apply le_of_tendsto_of_tendsto' ap _ (fun N => (gap N).trans (eN N))
    simpa using (tendsto_const_nhds (x := (1+e)*squared (k+2) a)).add (lim.const_mul (1+e⁻¹))
  have finalBound : ((k:ℝ)+2)*squared k u ≤ squared (k+2) a := by
    let e (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
    have ep (n : ℕ) : 0 < e n := by unfold e; positivity
    apply ge_of_tendsto' (x := atTop) (f := fun n => (1 + e n)*squared (k+2) a) _ (fun n => approx (ep n))
    simpa only [add_zero,one_mul] using
      (tendsto_const_nhds (x := (1:ℝ)) |>.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const
        (squared (k+2) a)
  rw [(squared_affine k _).1,(squared_affine k _).2,mul_left_comm]
  exact mul_le_mul_of_nonneg_left finalBound normPos.le

#print axioms graph_gap
#print axioms graph_approximation
#print axioms commutator_error
end ADMath.ProjectiveLineGraph
