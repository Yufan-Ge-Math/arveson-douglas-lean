import ADMath.ProjectiveLineBochner
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Compactly supported smooth cutoffs with vanishing Dirichlet energy on
the standard affine chart of the projective line. -/
noncomputable section
open MeasureTheory Filter Metric Set
open scoped Topology ContDiff
namespace ADMath.ProjectiveChartCapacity
open ProjectiveCurvature ChartGreen
abbrev Plane := Z 1

def radius (j : ℕ) : ℝ := 4 ^ j

theorem radius_pos (j : ℕ) : 0 < radius j := by unfold radius; positivity

def bump (j : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨radius j,2 * radius j,radius_pos j,by linarith [radius_pos j]⟩

def shell (j : ℕ) (z : Plane) : ℂ := ((bump j z : ℝ) : ℂ)

theorem shell_smooth (j : ℕ) : ContDiff ℝ ∞ (shell j) :=
  Complex.ofRealCLM.contDiff.comp (bump j).contDiff

theorem shell_compact (j : ℕ) : HasCompactSupport (shell j) :=
  (bump j).hasCompactSupport.comp_left Complex.ofReal_zero

theorem shell_bound (j : ℕ) (z : Plane) : ‖shell j z‖ ≤ 1 := by
  rw [shell,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (bump j).nonneg]
  exact (bump j).le_one

theorem shell_one {j : ℕ} {z : Plane} (h : ‖z‖ ≤ radius j) : shell j z = 1 := by
  rw [shell,(bump j).one_of_mem_closedBall (by simpa only [mem_closedBall,dist_zero_right] using h),
    Complex.ofReal_one]

private theorem w_zero {f : Scalar 1} {z : Plane} {c : ℂ}
    (e : f =ᶠ[𝓝 z] fun _ => c) (b : Bool) :
    wirtinger b 0 f z = 0 := by
  change (2:ℂ)⁻¹ * (fderiv ℝ f z _ + _ * fderiv ℝ f z _) = 0
  rw [e.fderiv_eq]
  simp

theorem shell_annulus {j : ℕ} {z : Plane} {b : Bool} (h : wirtinger b 0 (shell j) z ≠ 0) :
    radius j ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * radius j := by
  constructor
  · by_contra! hn
    apply h
    apply w_zero (c := 1)
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hn] with y hy
    exact shell_one hy.le
  · by_contra! hn
    apply h
    apply w_zero (c := 0)
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hn] with y hy
    change ((bump j y : ℝ) : ℂ) = 0
    rw [(bump j).zero_of_le_dist (by simpa only [dist_zero_right] using hy.le),Complex.ofReal_zero]

theorem shell_disjoint {j l : ℕ} (h : j<l) (b : Bool) (z : Plane)
    (hj : wirtinger b 0 (shell j) z ≠ 0) : wirtinger b 0 (shell l) z = 0 := by
  by_contra hl
  have hm : 4 * radius j ≤ radius l := by
    rw [mul_comm,← show radius (j+1) = radius j * 4 from pow_succ ..]
    exact pow_le_pow_right₀ (by norm_num) h
  linarith [(shell_annulus hj).2,(shell_annulus hl).1,radius_pos j]

theorem shell_scale (j : ℕ) : shell j = fun z : Plane => shell 0 ((radius j)⁻¹ • z) := by
  funext z
  unfold shell
  rw [(bump j).apply,(bump 0).apply]
  change Complex.ofReal ((someContDiffBumpBase Plane).toFun ((2*radius j)/radius j) _) = _
  have h : (2 * radius j)/radius j = 2 := by field_simp [(radius_pos j).ne']
  simp [h,bump,radius,ContDiffBump.rIn]

private theorem w_scale {f : Scalar 1} (hf : ContDiff ℝ ∞ f) (a : ℝ) (b : Bool) (z : Plane) :
    wirtinger b 0 (fun y => f (a • y)) z = (a:ℂ) * wirtinger b 0 f (a • z) := by
  let T : Plane →L[ℝ] Plane := a • ContinuousLinearMap.id ℝ Plane
  have he : fderiv ℝ (fun y => f (a • y)) z = (fderiv ℝ f (a • z)).comp T :=
    ((hf.differentiable (by simp) (a • z)).hasFDerivAt.comp z T.hasFDerivAt).fderiv
  change (2:ℂ)⁻¹ * (fderiv ℝ (fun y => f (a • y)) z _ + _ * fderiv ℝ (fun y => f (a • y)) z _) =
    (a:ℂ) * ((2:ℂ)⁻¹ * (fderiv ℝ f (a • z) _ + _ * fderiv ℝ f (a • z) _))
  rw [he]
  simp only [T,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,map_smul,Complex.real_smul]
  ring

def energy (b : Bool) (f : Scalar 1) : ℝ := ∫ z, ‖wirtinger b 0 f z‖^2

theorem shell_energy (j : ℕ) (b : Bool) : energy b (shell j) = energy b (shell 0) := by
  simp only [energy,shell_scale j,w_scale (shell_smooth 0),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (radius_pos j)),mul_pow]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume
    (f := fun z : Plane => ‖wirtinger b 0 (shell 0) z‖^2) (radius_pos j).le]
  have dim : Module.finrank ℝ Plane = 2 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,Module.finrank_pi]
    simp
  rw [dim,smul_eq_mul]
  field_simp [(radius_pos j).ne']

/-- An average of disjoint expanding annuli. The first inner radius is 4^N. -/
def cutoff (N : ℕ) (z : Plane) : ℂ :=
  (((N+1:ℕ):ℂ)⁻¹) * ∑ j : Fin (N+1), shell (N+j.val) z

theorem cutoff_smooth (N : ℕ) : ContDiff ℝ ∞ (cutoff N) :=
  contDiff_const.mul (ContDiff.sum fun j _ => shell_smooth (N+j.val))

theorem cutoff_compact (N : ℕ) : HasCompactSupport (cutoff N) := by
  have hs (S : Finset (Fin (N+1))) : HasCompactSupport (fun z => ∑ j ∈ S, shell (N+j.val) z) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact HasCompactSupport.zero
    | insert a T ha ih =>
      simp only [Finset.sum_insert ha]
      exact (shell_compact _).add ih
  exact (hs Finset.univ).mul_left

theorem cutoff_bound (N : ℕ) (z : Plane) : ‖cutoff N z‖ ≤ 1 := by
  have hs : ‖∑ j : Fin (N+1), shell (N+j.val) z‖ ≤ ((N+1:ℕ):ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => shell_bound (N+(j : Fin (N+1)).val) z)
  rw [cutoff,norm_mul,norm_inv,Complex.norm_natCast]
  calc _ ≤ ((N+1:ℕ):ℝ)⁻¹ * ((N+1:ℕ):ℝ) := by gcongr
       _ = 1 := inv_mul_cancel₀ (by positivity)

theorem cutoff_one {N : ℕ} {z : Plane} (hz : ‖z‖ ≤ radius N) : cutoff N z = 1 := by
  have e (j : Fin (N+1)) : shell (N+j.val) z = 1 :=
    shell_one (hz.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right N j.val)))
  simp only [cutoff,e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (Nat.succ_ne_zero N))

theorem eventually_cutoff (z : Plane) : (fun N => cutoff N z) =ᶠ[atTop] fun _ => 1 := by
  have h : Tendsto radius atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [(tendsto_atTop.mp h ‖z‖)] with n hn
  exact cutoff_one hn

private theorem w_const {c : ℂ} (z : Plane) (b : Bool) :
    wirtinger b 0 (fun _ : Plane => c) z = 0 :=
  w_zero Filter.EventuallyEq.rfl b

private theorem diff_cutoff (N : ℕ) (b : Bool) (z : Plane) :
    wirtinger b 0 (cutoff N) z =
      (((N+1:ℕ):ℂ)⁻¹) * ∑ j : Fin (N+1), wirtinger b 0 (shell (N+j.val)) z := by
  unfold cutoff
  rw [w_prod (differentiableAt_const _) (DifferentiableAt.sum
      (fun j _ => (shell_smooth (N+j.val)).differentiable (by simp) z)),
    w_sum (fun j => (shell_smooth _).differentiable (by simp) z),w_const,mul_zero,add_zero]

private theorem disjoint_sq {n : ℕ} (a : Fin n → ℂ)
    (sep : ∀ i j, i≠j → a i≠0 → a j=0) : ‖∑ i, a i‖^2 = ∑ i, ‖a i‖^2 := by
  by_cases h : ∃ i, a i≠0
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hji => sep i j hji.symm hi) (by simp),
      Finset.sum_eq_single i (fun j _ hji => by rw [sep i j hji.symm hi]; simp) (by simp)]
  · push_neg at h
    simp [h]

private theorem continuous_w (b : Bool) {f : Scalar 1} (hf : ContDiff ℝ ∞ f) :
    Continuous (wirtinger b 0 f) := by
  change Continuous (fun z => (2:ℂ)⁻¹ * (fderiv ℝ f z (Pi.single 0 1) + _ * fderiv ℝ f z (Pi.single 0 Complex.I)))
  exact continuous_const.mul (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).add
    (continuous_const.mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)))

theorem energy_integrable {f : Scalar 1} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (b : Bool) :
    Integrable (fun z => ‖wirtinger b 0 f z‖^2) := by
  apply ((continuous_w b hf).norm.pow 2).integrable_of_hasCompactSupport
  exact (compact_w cf b 0).comp_left (g := fun z : ℂ => ‖z‖^2) (by simp)

theorem cutoff_energy (N : ℕ) (b : Bool) :
    energy b (cutoff N) = (((N+1:ℕ):ℝ)⁻¹) * energy b (shell 0) := by
  have p (z : Plane) : ‖wirtinger b 0 (cutoff N) z‖^2 =
      (((N+1:ℕ):ℝ)⁻¹)^2 * ∑ j : Fin (N+1), ‖wirtinger b 0 (shell (N+j.val)) z‖^2 := by
    rw [diff_cutoff,norm_mul,norm_inv,Complex.norm_natCast,mul_pow]
    congr 1
    apply disjoint_sq
    intro i j ne hh
    by_cases h : i<j
    · exact shell_disjoint (Nat.add_lt_add_left h N) b z hh
    · by_contra hh'
      apply hh
      have hj : j < i := lt_of_le_of_ne (le_of_not_gt h) ne.symm
      exact shell_disjoint (Nat.add_lt_add_left hj N) b z hh'
  change (∫ z, ‖wirtinger b 0 (cutoff N) z‖^2) = _
  simp_rw [p]
  rw [integral_const_mul,integral_finset_sum _ (fun j _ =>
      energy_integrable (shell_smooth (N+j.val)) (shell_compact _) b)]
  change _ * (∑ j : Fin (N+1),energy b (shell (N+j.val))) = _
  simp only [shell_energy,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have nz : ((N+1:ℕ):ℝ) ≠ 0 := by positivity
  field_simp [nz]
  ring

theorem energy_tends_zero (b : Bool) : Tendsto (fun N => energy b (cutoff N)) atTop (𝓝 0) := by
  simp_rw [cutoff_energy,Nat.cast_add,Nat.cast_one]
  simpa only [one_div,zero_mul] using
    tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (energy b (shell 0))

#print axioms energy_tends_zero
#print axioms shell_energy
end ADMath.ProjectiveChartCapacity
