import ADMath.WeakSymbolCutoff

/-! Compact smooth exhaustion of every finite-dimensional affine complex
space with uniformly bounded Wirtinger gradients tending to zero. The
scalar cutoffs act strongly in L² on arbitrary measurable coefficients. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace ADMath.AffineExhaustion
open ProjectiveCurvature ChartGreen AffineJointCore MollifierL2
variable {s : ℕ}

def radius (n : ℕ) : ℝ := (n:ℝ)+1

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

def bump (s n : ℕ) : ContDiffBump (0 : Z s) :=
  ⟨radius n,2 * radius n,radius_pos n,by linarith [radius_pos n]⟩
def cutoff (s n : ℕ) (z : Z s) : ℂ := ((bump s n z : ℝ) : ℂ)

theorem smooth (s n : ℕ) : Smooth (cutoff s n) :=
  Complex.ofRealCLM.contDiff.comp (bump s n).contDiff
theorem compact (s n : ℕ) : HasCompactSupport (cutoff s n) :=
  (bump s n).hasCompactSupport.comp_left Complex.ofReal_zero
theorem bound (n : ℕ) (z : Z s) : ‖cutoff s n z‖ ≤ 1 := by
  rw [cutoff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bump s n).nonneg]
  exact (bump s n).le_one
theorem one {n : ℕ} {z : Z s} (h : ‖z‖ ≤ radius n) : cutoff s n z = 1 := by
  rw [cutoff,(bump s n).one_of_mem_closedBall (by simpa only [mem_closedBall,dist_zero_right] using h),
    Complex.ofReal_one]

theorem scale (s n : ℕ) : cutoff s n = fun z : Z s => cutoff s 0 ((radius n)⁻¹ • z) := by
  funext z; unfold cutoff; rw [(bump s n).apply,(bump s 0).apply]
  change Complex.ofReal ((someContDiffBumpBase (Z s)).toFun ((2*radius n)/radius n) _) = _
  have h : (2*radius n)/radius n = 2 := by field_simp [(radius_pos n).ne']
  rw [h]
  simp [bump,radius,ContDiffBump.rIn]

private theorem w_scale {f : Scalar s} (hf : Smooth f) (a : ℝ) (b : Bool) (i : Fin s) (z : Z s) :
    wirtinger b i (fun y => f (a • y)) z = (a:ℂ) * wirtinger b i f (a • z) := by
  let T : Z s →L[ℝ] Z s := a • ContinuousLinearMap.id ℝ _
  have he : fderiv ℝ (fun y => f (a • y)) z = (fderiv ℝ f (a • z)).comp T :=
    ((hf.differentiable (by simp) (a • z)).hasFDerivAt.comp z T.hasFDerivAt).fderiv
  change (2:ℂ)⁻¹ * (fderiv ℝ (fun y => f (a • y)) z _ + _ * fderiv ℝ (fun y => f (a • y)) z _) =
    (a:ℂ) * ((2:ℂ)⁻¹ * (fderiv ℝ f (a • z) _ + _ * fderiv ℝ f (a • z) _))
  rw [he]
  simp only [T,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,map_smul,Complex.real_smul]
  ring

theorem gradient_bound (b : Bool) (i : Fin s) : ∃ C : ℝ, ∀ n z, ‖wirtinger b i (cutoff s n) z‖ ≤ C := by
  obtain ⟨C,hC⟩ := (compact_w (compact s 0) b i).exists_bound_of_continuous
    (w_smooth (smooth s 0) b i).continuous
  refine ⟨C,fun n z => ?_⟩
  rw [scale s n,w_scale (smooth s 0),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (radius_pos n))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by dsimp [radius]; linarith [Nat.cast_nonneg (α := ℝ) n]))).trans (hC _)

theorem eventually_one (z : Z s) : ∀ᶠ n : ℕ in atTop, cutoff s n z = 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖z‖
  filter_upwards [eventually_ge_atTop N] with n hn
  apply one
  have := Nat.cast_le (α := ℝ).mpr hn
  dsimp [radius]; linarith

theorem eventually_grad_zero (z : Z s) (b : Bool) (i : Fin s) :
    ∀ᶠ n : ℕ in atTop, wirtinger b i (cutoff s n) z = 0 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖z‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : ‖z‖ < radius n := by
    have := Nat.cast_le (α := ℝ).mpr hn
    dsimp [radius]; linarith
  have e : cutoff s n =ᶠ[𝓝 z] fun _ => (1:ℂ) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
    exact one hy.le
  change (2:ℂ)⁻¹ * (fderiv ℝ (cutoff s n) z _ + _ * fderiv ℝ (cutoff s n) z _) = 0
  rw [e.fderiv_eq]; simp

theorem small_multiplier {c : ℕ → Scalar s} (hc : ∀ n, Continuous (c n))
    {C : ℝ} (hC : 0 ≤ C) (bound : ∀ n z, ‖c n z‖ ≤ C)
    (lim : ∀ z, Tendsto (fun n => c n z) atTop (𝓝 0)) {u : Scalar s} (hu : MemLp u 2 volume) :
    Small (fun n z => c n z * u z) := by
  have pw (n z) : ‖c n z * u z‖ ≤ C*‖u z‖ := by rw [norm_mul]; gcongr; apply bound
  have mem (n) := hu.of_le_mul ((hc n).aestronglyMeasurable.mul hu.1) (ae_of_all _ (pw n))
  refine ⟨mem,?_⟩
  have hh := tendsto_integral_of_dominated_convergence (μ := (volume : Measure (Z s)))
    (fun z => C^2 * ‖u z‖^2) (F := fun n z => ‖c n z*u z‖^2) (f := fun _ => 0)
    (fun n => (mem n).norm.aestronglyMeasurable.pow 2) (hu.norm.integrable_sq.const_mul (C^2))
    (fun n => ae_of_all _ (fun z => by
      change ‖‖c n z * u z‖^2‖ ≤ C^2*‖u z‖^2
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (pw n z) 2))
    (ae_of_all _ (fun z => by simpa using ((lim z).mul_const (u z)).norm.pow 2))
  simpa only [energy,integral_zero] using hh

theorem small_cutoff {u : Scalar s} (hu : MemLp u 2 volume) :
    Small (fun n z => (cutoff s n z - 1)*u z) := by
  apply small_multiplier (C := 2) (fun n => (smooth s n).continuous.sub continuous_const) (by norm_num)
  · intro n z
    exact (norm_sub_le _ _).trans (by simp only [norm_one]; linarith [bound n z])
  · intro z
    apply tendsto_const_nhds.congr' ((eventually_one z).mono (fun n h => by simp [h]))
  · exact hu

theorem small_gradient (b : Bool) (i : Fin s) {u : Scalar s} (hu : MemLp u 2 volume) :
    Small (fun n z => wirtinger b i (cutoff s n) z * u z) := by
  obtain ⟨C,hC⟩ := gradient_bound b i
  exact small_multiplier (fun n => (w_smooth (smooth s n) b i).continuous)
    ((norm_nonneg _).trans (hC 0 0)) hC
    (fun z => tendsto_const_nhds.congr' ((eventually_grad_zero z b i).mono fun _ h => h.symm)) hu

end ADMath.AffineExhaustion
