import ADMath.WeakExteriorDolbeault
import ADMath.WeightedAffineDegree
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Cutoffs near a coordinate hyperplane. In a fixed cylinder, the squared
derivative cost is uniformly bounded because the normal slice has real
dimension two. -/
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology ENNReal
namespace ADMath.HyperplaneCutoff
open ProjectiveCurvature ChartGreen WeightedAffineDegree
variable {s : ℕ}

def bump : ContDiffBump (0 : ℂ) := ⟨1,2,by norm_num,by norm_num⟩
def model (w : ℂ) : ℂ := (bump w : ℝ)
theorem model_smooth : ContDiff ℝ ∞ model := Complex.ofRealCLM.contDiff.comp bump.contDiff
theorem model_compact : HasCompactSupport model := bump.hasCompactSupport.comp_left Complex.ofReal_zero

def normal (i : Fin s) (n : ℕ) : Z s →L[ℝ] ℂ :=
  (scale n) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℂ) i)

def small (i : Fin s) (n : ℕ) (z : Z s) := model (normal i n z)
def away (i : Fin s) (n : ℕ) (z : Z s) : ℂ := 1-small i n z

theorem smooth_small (i : Fin s) (n : ℕ) : Smooth (small i n) := model_smooth.comp (normal i n).contDiff
theorem smooth_away (i : Fin s) (n : ℕ) : Smooth (away i n) := contDiff_const.sub (smooth_small i n)
theorem normal_norm (i : Fin s) (n : ℕ) (z : Z s) : ‖normal i n z‖ = scale n * ‖z i‖ := by
  change ‖scale n • z i‖ = _; rw [norm_smul,Real.norm_of_nonneg (scale_pos _).le]

theorem bound (i : Fin s) (n : ℕ) (z : Z s) : ‖small i n z‖ ≤ 1 := by
  rw [small,model,Complex.norm_real,Real.norm_of_nonneg bump.nonneg]; exact bump.le_one
theorem point_small_zero (i : Fin s) (n : ℕ) (z : Z s) (h : 2/(scale n) ≤ ‖z i‖) :
    small i n z = 0 := by
  have hn : bump.rOut ≤ dist (normal i n z) 0 := by
    change 2 ≤ _; rw [dist_zero_right,normal_norm,mul_comm]; exact (div_le_iff₀ (scale_pos _)).mp h
  simp only [small,model,bump.zero_of_le_dist hn,Complex.ofReal_zero]
theorem support_away (i : Fin s) (n : ℕ) : tsupport (away i n) ⊆ {z | z i ≠ 0} := by
  intro z hz zero
  have near : {w : Z s | ‖normal i n w‖ < 1} ∈ 𝓝 z :=
    (isOpen_lt (normal i n).continuous.norm continuous_const).mem_nhds
      (by simp [normal_norm,zero])
  apply (not_mem_tsupport_iff_eventuallyEq.mpr ?_) hz
  filter_upwards [near] with w hw
  have hw' : normal i n w ∈ closedBall (0:ℂ) bump.rIn := by
    rw [mem_closedBall,dist_zero_right]; exact (show ‖normal i n w‖ < 1 from hw).le
  simp only [away,small,model,bump.one_of_mem_closedBall hw',Complex.ofReal_one,sub_self]; rfl

theorem eventually_small_zero (i : Fin s) {z : Z s} (hz : z i ≠ 0) :
    ∀ᶠ n in atTop, small i n z = 0 := by
  have lim : Tendsto (fun n => 2/scale n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using inverse_scale.const_mul 2
  filter_upwards [lim.eventually_le_const (norm_pos_iff.mpr hz)] with n h
  exact point_small_zero i n z h

theorem derivative_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : Fin s) n z,
    ‖wirtinger true j (small i n) z‖ ≤ C * scale n := by
  obtain ⟨C,hC⟩ := (model_smooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (model_compact.fderiv (𝕜 := ℝ))
  refine ⟨C,(norm_nonneg _).trans (hC 0),?_⟩
  intro i j n z
  have calcD (v : Z s) : fderiv ℝ (small i n) z v =
      fderiv ℝ model (normal i n z) (normal i n v) := by
    change fderiv ℝ (model ∘ normal i n) z v = _
    rw [fderiv_comp z (model_smooth.differentiable (by simp) _) (normal i n).differentiableAt,
      (normal i n).fderiv]; rfl
  have est (a : ℂ) (ha : ‖a‖=1) :
      ‖fderiv ℝ (small i n) z (Pi.single j a)‖ ≤ C * scale n := by
    rw [calcD]
    apply ((fderiv ℝ model (normal i n z)).le_opNorm _).trans
    rw [normal_norm]
    apply mul_le_mul (hC _) _ (mul_nonneg (scale_pos n).le (norm_nonneg _)) ((norm_nonneg _).trans (hC 0))
    have hh : ‖(Pi.single j a : Z s) i‖ ≤ 1 := by
      by_cases eq : i=j
      · subst i; simp [ha]
      · simp [Pi.single_apply,Ne.symm eq]
    simpa using mul_le_mul_of_nonneg_left hh (scale_pos n).le
  change ‖(2:ℂ)⁻¹*(fderiv ℝ (small i n) z _ + Complex.I * fderiv ℝ (small i n) z _)‖ ≤ _
  rw [norm_mul,norm_inv]
  have e := norm_add_le (fderiv ℝ (small i n) z (Pi.single j 1))
    (Complex.I*fderiv ℝ (small i n) z (Pi.single j Complex.I))
  rw [norm_mul,Complex.norm_I,one_mul] at e
  norm_num
  linarith [est 1 norm_one,est Complex.I Complex.norm_I]

theorem derivative_zero (i j : Fin s) (n : ℕ) {z : Z s} (hz : 2/scale n < ‖z i‖) :
    wirtinger true j (small i n) z = 0 := by
  apply WeakExteriorDolbeault.w_off
  apply not_mem_tsupport_iff_eventuallyEq.mpr
  have near : {w : Z s | 2/scale n < ‖w i‖} ∈ 𝓝 z :=
    (isOpen_lt continuous_const ((continuous_apply i : Continuous (fun w : Z s => w i)).norm)).mem_nhds hz
  filter_upwards [near] with w hw
  exact point_small_zero i n w (show 2/scale n < ‖w i‖ from hw).le

def cylinder (i : Fin (s+1)) (n : ℕ) (R : ℝ) : Set (Z (s+1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s+1) => ℂ) i) ⁻¹'
    ((closedBall (0:ℂ) (2/scale n)) ×ˢ (closedBall (0:Z s) R))

theorem measure_cylinder (i : Fin (s+1)) (n : ℕ) (R : ℝ) :
    volume.real (cylinder i n R) = (2/scale n)^2 * Real.pi * volume.real (closedBall (0:Z s) R) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s+1) => ℂ) i
  have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (s+1) => ℂ) i
  rw [Measure.real,cylinder,mp.measure_preimage ((isClosed_closedBall.measurableSet.prod
    isClosed_closedBall.measurableSet).nullMeasurableSet)]
  change (volume.prod volume ((closedBall (0:ℂ) _) ×ˢ (closedBall (0:Z s) _))).toReal = _
  rw [Measure.prod_prod,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (div_nonneg (by norm_num) (scale_pos n).le),ENNReal.coe_toReal]
  rfl

#print axioms derivative_bound
#print axioms measure_cylinder
end ADMath.HyperplaneCutoff
