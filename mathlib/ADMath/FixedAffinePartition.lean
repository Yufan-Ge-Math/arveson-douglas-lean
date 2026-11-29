import ADMath.ProjectiveGluingEstimate
import ADMath.CenteredFrames
import ADMath.ChartPhysicalTensor
import ADMath.PenalizedGauge

/-! A single finite affine cover and partition of unity, independent of
the high twist degree. In its own chart each cutoff and its derivatives
are supported inside the region where the added penalty is identically zero. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ADMath.ProjectiveMeasure ADMath.ProjectiveChordal ContDiff Topology
namespace ADMath.FixedAffinePartition
open ProjectiveMeasure ProjectiveChordal ProjectiveInvariance MovingTensorNorm ProjectiveCutoffs
open ProjectiveGluingEstimate ProjectiveCurvature ChartGreen CenteredFrames
variable {s : ℕ}

def radius : ℝ := 1/8
theorem radius_pos : 0<radius := by norm_num [radius]

def cutAt (F : Finset (Base s)) (p : Base s) : ChartGreen.Scalar s :=
  chartCut F radius (centered p) p

theorem inner {F : Finset (Base s)} {p : Base s} {z : Z s} (hz : z ∈ tsupport (cutAt F p)) : den 1 z ≤ 2 := by
  let U := centered p
  have hd : dist (chart U z) p ≤ 3/2*radius := by
    by_contra! hh
    exact chartCut_off radius_pos p U hh hz
  have he := chart_dist_sq U z
  rw [show center U = p from centered_at p,dist_comm p _] at he
  have hdx : dist (chart U z) p ≤ 1 := hd.trans (by norm_num [radius])
  have d2 := (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ)≤1)).mpr hdx
  have e := (eq_div_iff (by positivity : 1+‖TensorMetric.hilb z‖^2≠0)).mp he
  rw [ChartPhysicalTensor.den_norm,norm_affine_sq]
  nlinarith [mul_le_mul_of_nonneg_right d2 (sq_nonneg ‖TensorMetric.hilb z‖)]

theorem compact_cut (F : Finset (Base s)) (p : Base s) : HasCompactSupport (cutAt F p) := by
  apply (isCompact_closedBall (0:Z s) 1).of_isClosed_subset (isClosed_tsupport _) 
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  have e := inner hz
  rw [ChartPhysicalTensor.den_norm,norm_affine_sq,PiLp.norm_sq_eq_of_L2] at e
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have h := Finset.single_le_sum (f:=fun i => ‖z i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  change 1+(∑ i, ‖z i‖^2) ≤ 2 at e
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  exact h.trans (by linarith)

theorem chart_support (F : Finset (Base s)) (p x : Base s) (hx : x ∈ tsupport (partition F radius p)) :
    ∃ z : Z s, chart (centered p) z = x ∧ den 1 z ≤ 2 := by
  have hd := partition_tsupport F radius_pos p hx
  change dist x p ≤ 3/2*radius at hd
  have hc : dist (center (centered p)) x < 1 := by rw [centered_at,dist_comm]; exact hd.trans_lt (by norm_num [radius])
  obtain ⟨z,hz⟩ := chart_of_near (centered p) hc
  refine ⟨z,hz,?_⟩
  have hs := chart_dist_sq (centered p) z
  rw [centered_at,hz,dist_comm] at hs
  have e := (eq_div_iff (by positivity : 1+‖TensorMetric.hilb z‖^2≠0)).mp hs
  have hdx : dist x p ≤ 1 := hd.trans (by norm_num [radius])
  have h2 := (sq_le_sq₀ dist_nonneg (by norm_num : (0:ℝ)≤1)).mpr hdx
  rw [ChartPhysicalTensor.den_norm,norm_affine_sq]
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖TensorMetric.hilb z‖)]

theorem fixed (s : ℕ) :
    ∃ F : Finset (Base s), (∀ x : Base s, ∃ p∈F, dist x p<radius) ∧
      (∀ x, ∑ p∈F, partition F radius p x = 1) ∧
      (∀ p x, 0 ≤ partition F radius p x ∧ partition F radius p x ≤ 1) ∧
      (∀ p : F, Smooth (cutAt F p) ∧ HasCompactSupport (cutAt F p)) ∧
      ∃ G : ℝ, 0 ≤ G ∧ ∀ (p : F) (i : Fin s) (z : Z s),
        ‖wirtinger true i (cutAt F p) z‖ ≤ G := by
  obtain ⟨_,net⟩ := ProjectivePacking.projective_net s radius_pos 1
  obtain ⟨F,_,cv,_⟩ := net (show (0:ℝ)<1 by norm_num)
  have cov : ∀ x : Base s, ∃ p∈F, dist x p<radius := by simpa only [mul_one] using cv
  have sm (p : F) : Smooth (cutAt F p) := chartCut_smooth radius_pos cov _ _
  have bd (p : F) (i : Fin s) : ∃ b : ℝ, ∀ z, ‖wirtinger true i (cutAt F p) z‖ ≤ b :=
    (compact_w (compact_cut F p) true i).exists_bound_of_continuous ((w_smooth (sm p) true i).continuous)
  choose b bound using bd
  refine ⟨F,cov,partition_sum radius_pos cov,?_,fun p => ⟨sm p,compact_cut F p⟩,
    ∑ p, ∑ i, |b p i|,Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _),?_⟩
  · intro p x
    have pos := total_one radius_pos cov x
    refine ⟨div_nonneg (cut_nonneg _ _ _) (by linarith),?_⟩
    exact (div_le_one (by linarith)).mpr ((cut_le_one ..).trans pos)
  · intro p i z
    exact (bound p i z).trans ((le_abs_self _).trans ((Finset.single_le_sum (f:=fun i => |b p i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (Finset.single_le_sum
        (f:=fun p => ∑ i, |b p i|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p))))

#print axioms fixed
#print axioms chart_support
end ADMath.FixedAffinePartition
