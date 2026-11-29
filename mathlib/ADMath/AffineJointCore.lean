import ADMath.AffineMollifierCore
import ADMath.MollifierL2

/-! Joint strong graph approximation for constant matrix principal symbols
on affine space. Continuous zeroth-order coefficients may grow at infinity.
The mollification of a compactly supported input stays in a fixed compact
set, on which every coefficient acts boundedly. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology Pointwise Convolution
namespace ADMath.AffineJointCore
open ProjectiveCurvature ChartGreen ChartFormsGreen WeakDolbeault WeakPolynomial MollifierL2 AffineMollifierCore
variable {s a c : ℕ}

structure Small (f : ℕ → Scalar s) : Prop where
  mem : ∀ n, MemLp (f n) 2 volume
  lim : Tendsto (fun n => energy (f n)) atTop (𝓝 0)

theorem energy_le {f g : Scalar s} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    {C : ℝ} (h : ∀ z, ‖f z‖ ≤ C*‖g z‖) : energy f ≤ C^2 * energy g := by
  have hle := integral_mono hf.norm.integrable_sq (hg.norm.integrable_sq.const_mul (C^2)) (fun z =>
    show ‖f z‖^2 ≤ C^2*‖g z‖^2 by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h z) 2)
  simpa only [energy,integral_const_mul] using hle

theorem Small.add {f g : ℕ → Scalar s} (hf : Small f) (hg : Small g) :
    Small (fun n z => f n z + g n z) := by
  refine ⟨fun n => (hf.mem n).add (hg.mem n),?_⟩
  have le (n) : energy (fun z => f n z+g n z) ≤ 2*energy (f n)+2*energy (g n) := by
    have h₁ := (hf.mem n).norm.integrable_sq
    have h₂ := (hg.mem n).norm.integrable_sq
    have h := integral_mono (((hf.mem n).add (hg.mem n)).norm.integrable_sq)
      ((h₁.const_mul 2).add (h₂.const_mul 2)) (fun z =>
        show ‖f n z + g n z‖^2 ≤ 2*‖f n z‖^2+2*‖g n z‖^2 by
          have a := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f n z) (g n z)) 2
          nlinarith only [a,sq_nonneg (‖f n z‖-‖g n z‖)])
    simp only [Pi.add_apply,integral_add (h₁.const_mul 2) (h₂.const_mul 2),integral_const_mul] at h
    exact h
  apply squeeze_zero (fun n => integral_nonneg (fun z => sq_nonneg _)) le
  simpa using (hf.lim.const_mul 2).add (hg.lim.const_mul 2)

theorem Small.neg {f : ℕ → Scalar s} (hf : Small f) : Small (fun n z => -f n z) := by
  exact ⟨fun n => (hf.mem n).neg,by simpa only [energy,norm_neg] using hf.lim⟩

theorem Small.sum {ι : Type*} (S : Finset ι) {f : ι → ℕ → Scalar s}
    (h : ∀ i ∈ S, Small (f i)) : Small (fun n z => ∑ i ∈ S, f i n z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (show Small (fun n : ℕ => (0 : Scalar s)) from ⟨fun _ => MemLp.zero,by simp [energy]⟩)
  | insert b S hb ih =>
    simpa only [Finset.sum_insert hb] using
      (h b (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem Small.mulOn {f : ℕ → Scalar s} (hf : Small f) {B : Scalar s} (hB : Continuous B)
    {K : Set (Z s)} (hc : IsCompact K) (supp : ∀ n, Function.support (f n) ⊆ K) :
    Small (fun n z => B z * f n z) := by
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn hB.continuousOn
  let C := max b 0
  have pw (n z) : ‖B z*f n z‖ ≤ C*‖f n z‖ := by
    by_cases hz : f n z = 0
    · simp [hz]
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hb z (supp n hz)).trans (le_max_left _ _)) (norm_nonneg _)
  have mem (n) := (hf.mem n).of_le_mul (hB.aestronglyMeasurable.mul (hf.mem n).1) (ae_of_all _ (pw n))
  refine ⟨mem,?_⟩
  apply squeeze_zero (fun n => integral_nonneg (fun z => sq_nonneg _))
    (fun n => energy_le (mem n) (hf.mem n) (pw n))
  simpa using hf.lim.const_mul (C^2)

theorem moll_small {u : Scalar s} (hu : MemLp u 2 volume) : Small (fun n z => moll n u z - u z) :=
  ⟨fun n => ((mem_contraction n hu).1).sub hu,strong hu⟩

def enlarged (u : Scalar s) := tsupport u + closedBall (0 : Z s) 1

theorem enlarged_compact {u : Scalar s} (hc : HasCompactSupport u) : IsCompact (enlarged u) :=
  hc.isCompact.add (isCompact_closedBall _ _)

theorem original_support (u : Scalar s) : Function.support u ⊆ enlarged u := by
  intro z hz
  exact ⟨z,subset_closure hz,0,by simp,add_zero _⟩

theorem moll_support (n : ℕ) (u : Scalar s) : Function.support (moll n u) ⊆ enlarged u := by
  apply (support_convolution_subset (ContinuousLinearMap.mul ℝ ℂ)).trans
  apply add_subset_add subset_closure
  intro z hz
  simpa only [mem_closedBall,dist_zero_right] using kernel_support hz

theorem difference_support (n : ℕ) (u : Scalar s) :
    Function.support (fun z => moll n u z - u z) ⊆ enlarged u := by
  intro z hz
  by_contra h
  have hm : moll n u z = 0 := Classical.byContradiction (fun h' => h (moll_support n u h'))
  have hu : u z = 0 := Classical.byContradiction (fun h' => h (original_support u h'))
  exact hz (by simp [hm,hu])

theorem mul_mem {B u : Scalar s} (hB : Continuous B) (hu : MemLp u 2 volume)
    (hc : HasCompactSupport u) : MemLp (fun z => B z*u z) 2 volume := by
  obtain ⟨b,hb⟩ := hc.isCompact.exists_bound_of_continuousOn hB.continuousOn
  apply hu.of_le_mul (c := b) (hB.aestronglyMeasurable.mul hu.1) (ae_of_all _ (fun z => ?_))
  by_cases hz : u z = 0
  · simp [hz]
  · change ‖B z * u z‖ ≤ b * ‖u z‖
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb z (subset_closure hz)) (norm_nonneg _)

/-- The compactly supported maximal distribution graph admits approximation
by the true normalized smooth convolution in the strong joint graph norm.
The zeroth-order coefficients need only be bounded on compact sets. -/
theorem graph_small {b : Bool} {L : Symbol s a c} {B : Fin c → Fin a → Scalar s}
    {u : Section s a} {v : Section s c} (h : Weak b L B u v)
    (hB : ∀ j m, Continuous (B j m)) (hu : ∀ m, MemLp (u m) 2 volume)
    (cu : ∀ m, HasCompactSupport (u m)) (hv : ∀ j, MemLp (v j) 2 volume) (j : Fin c) :
    Small (fun n z => differential b L B (fun m => moll n (u m)) j z - v j z) := by
  have hBu : MemLp (zeroOrder B u j) 2 volume :=
    memLp_finset_sum _ (fun m _ => mul_mem (hB j m) (hu m) (cu m))
  have hmid : Small (fun n z => ∑ m, B j m z * (moll n (u m) z - u m z)) :=
    Small.sum _ (fun m _ => (moll_small (hu m)).mulOn (hB j m) (enlarged_compact (cu m))
       (fun n => difference_support n (u m)))
  have hsum := ((moll_small (hv j)).add hmid).add (moll_small hBu).neg
  convert hsum using 1
  ext n z
  change differential b L B (fun m => regularize (u m) (kernel s n)) j z - v j z = _
  rw [commutator h (kernel_smooth s n) (kernel_compact s n)]
  simp only [zeroOrder,moll,mul_sub,Finset.sum_sub_distrib]
  ring

theorem joint_graph_core {d : ℕ} {Lp : Symbol s a c} {Lm : Symbol s a d}
    {Bp : Fin c → Fin a → Scalar s} {Bm : Fin d → Fin a → Scalar s}
    {u : Section s a} {v : Section s c} {w : Section s d}
    (hp : Weak true Lp Bp u v) (hm : Weak false Lm Bm u w)
    (hBp : ∀ j i, Continuous (Bp j i)) (hBm : ∀ j i, Continuous (Bm j i))
    (hu : ∀ m, MemLp (u m) 2 volume) (cu : ∀ m, HasCompactSupport (u m))
    (hv : ∀ j, MemLp (v j) 2 volume) (hw : ∀ j, MemLp (w j) 2 volume) :
    ∃ f : ℕ → Section s a, (∀ n m, Smooth (f n m) ∧ HasCompactSupport (f n m)) ∧
      (∀ m, Small (fun n z => f n m z-u m z)) ∧
      (∀ j, Small (fun n z => differential true Lp Bp (f n) j z-v j z)) ∧
      (∀ j, Small (fun n z => differential false Lm Bm (f n) j z-w j z)) := by
  refine ⟨fun n m => moll n (u m),fun n m => ⟨?_,?_⟩,fun m => moll_small (hu m),
    graph_small hp hBp hu cu hv,graph_small hm hBm hu cu hw⟩
  · exact diff_regularize (hp.1 m) (kernel_smooth s n) (kernel_compact s n)
  · exact (cu m).convolution (ContinuousLinearMap.mul ℝ ℂ) (kernel_compact s n)

#print axioms joint_graph_core
end ADMath.AffineJointCore
