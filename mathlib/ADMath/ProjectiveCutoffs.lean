import ADMath.ProjectivePacking
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Smooth cutoff functions on the projective base at its chordal scale.
Smoothness refers to all real derivative orders in every complex affine
chart. Estimates refer to the real differential in centered unitary charts. -/
noncomputable section
open Filter Set Metric
open scoped ADMath.ProjectiveMeasure ADMath.ProjectiveChordal ContDiff Topology NNReal
namespace ADMath.ProjectiveCutoffs
open ProjectiveMeasure ProjectiveChordal ProjectiveInvariance MovingTensorNorm SphereMoments SphereLift
variable {s : ℕ}

def model (s : ℕ) : ContDiffBump (0 : HS s) := ⟨1,3/2,by norm_num,by norm_num⟩

theorem model_lipschitz (s : ℕ) : ∃ L : ℝ≥0, LipschitzWith L (model s) := by
  let f : HS s → ℝ := model s
  have smooth : ContDiff ℝ ∞ f := (model s).contDiff
  have c := smooth.continuous_fderiv (by simp)
  obtain ⟨A,hA⟩ := c.bounded_above_of_compact_support ((model s).hasCompactSupport.fderiv (𝕜:=ℝ))
  let L : ℝ≥0 := ⟨A,(norm_nonneg _).trans (hA 0)⟩
  exact ⟨L,lipschitzWith_of_nnnorm_fderiv_le (smooth.differentiable (by simp)) (fun z => hA z)⟩

theorem smooth_projector_chart (U : Unitary s) : ContDiff ℝ ∞ (fun z => projector (chart U z)) := by
  have av : ContDiff ℝ ∞ (@affineVec s) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (s+1) => ℂ)).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => exact contDiff_const
    | succ i => exact contDiff_apply _ _ i
  have au : ContDiff ℝ ∞ (fun z : Fin s → ℂ => (affineUnit z : Space s)) :=
    ((av.norm ℂ affine_ne).inv (fun z => norm_ne_zero_iff.mpr (affine_ne z))).smul av
  have smoothU := (realUnitary U).toContinuousLinearEquiv.contDiff.comp au
  have hr : ContDiff ℝ ∞ (@rankOne s) := by
    apply (contDiff_piLp 2).mpr
    intro k
    let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (s+1) => ℂ)
    exact ((contDiff_apply ℝ ℂ k.1).comp E.contDiff).mul
      (Complex.conjCLE.contDiff.comp ((contDiff_apply ℝ ℂ k.2).comp E.contDiff))
  simp only [chart,rotate_hopf,projector_hopf]
  exact hr.comp smoothU

def cut (p : Base s) (t : ℝ) (x : Base s) : ℝ :=
  model s (t⁻¹ • (projector x-projector p))

theorem cut_smooth (p : Base s) (t : ℝ) (U : Unitary s) :
    ContDiff ℝ ∞ (fun z => cut p t (chart U z)) :=
  (model s).contDiff.comp (contDiff_const.smul ((smooth_projector_chart U).sub contDiff_const))

theorem cut_nonneg (p : Base s) (t : ℝ) (x : Base s) : 0≤cut p t x := (model s).nonneg
theorem cut_le_one (p : Base s) (t : ℝ) (x : Base s) : cut p t x≤1 := (model s).le_one

private theorem scaled_norm (p x : Base s) {t : ℝ} (ht : 0<t) :
    ‖t⁻¹ • (projector x-projector p)‖ = dist x p/t := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  change t⁻¹ * ‖projector x-projector p‖ = ‖projector x-projector p‖/t
  ring

theorem cut_one {p x : Base s} {t : ℝ} (ht : 0<t) (h : dist x p≤t) : cut p t x=1 := by
  apply (model s).one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right,scaled_norm p x ht]
  exact (div_le_one ht).mpr h

theorem cut_zero {p x : Base s} {t : ℝ} (ht : 0<t) (h : 3/2*t ≤ dist x p) : cut p t x=0 := by
  apply (model s).zero_of_le_dist
  rw [dist_zero_right,scaled_norm p x ht]
  exact (le_div_iff₀ ht).mpr h

theorem cut_lip {L : ℝ≥0} (hL : LipschitzWith L (model s)) (p : Base s) {t : ℝ} (ht : 0<t)
    (x y : Base s) : |cut p t x-cut p t y| ≤ (L:ℝ)/t*dist x y := by
  have h := hL.dist_le_mul (t⁻¹ • (projector x-projector p)) (t⁻¹ • (projector y-projector p))
  rw [Real.dist_eq,dist_eq_norm,←smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)] at h
  change _ ≤ (L:ℝ)/t*‖projector x-projector y‖
  unfold cut
  exact h.trans_eq (by ring)

def total (F : Finset (Base s)) (t : ℝ) (x : Base s) := ∑ p∈F, cut p t x
def partition (F : Finset (Base s)) (t : ℝ) (p x : Base s) := cut p t x / total F t x

theorem total_one {F : Finset (Base s)} {t : ℝ} (ht : 0<t)
    (cov : ∀ x : Base s, ∃ p∈F, dist x p<t) (x : Base s) : 1≤total F t x := by
  obtain ⟨p,hp,hx⟩ := cov x
  exact (cut_one ht hx.le).symm.trans_le (Finset.single_le_sum (fun i _ => cut_nonneg i t x) hp)

theorem partition_sum {F : Finset (Base s)} {t : ℝ} (ht : 0<t)
    (cov : ∀ x : Base s, ∃ p∈F, dist x p<t) (x : Base s) : ∑ p∈F, partition F t p x = 1 := by
  simp only [partition,←Finset.sum_div]
  exact div_self (zero_lt_one.trans_le (total_one ht cov x)).ne'

theorem partition_smooth {F : Finset (Base s)} {t : ℝ} (ht : 0<t)
    (cov : ∀ x : Base s, ∃ p∈F, dist x p<t) (p : Base s) (U : Unitary s) :
    ContDiff ℝ ∞ (fun z => partition F t p (chart U z)) :=
  (cut_smooth p t U).div (ContDiff.sum fun i _ => cut_smooth i t U)
    (fun z => (zero_lt_one.trans_le (total_one ht cov (chart U z))).ne')

theorem partition_tsupport (F : Finset (Base s)) {t : ℝ} (ht : 0<t) (p : Base s) :
    tsupport (partition F t p) ⊆ closedBall p (3/2*t) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hx'
  have eq := cut_zero ht (not_le.mp (show ¬dist x p ≤ 3/2*t from hx')).le
  exact hx (by simp [partition,eq])

def active (F : Finset (Base s)) (t : ℝ) (x : Base s) := F.filter fun p => dist x p < 2*t

theorem total_lip {L : ℝ≥0} (hL : LipschitzWith L (model s)) (F : Finset (Base s)) {N : ℕ} {t : ℝ}
    (ht : 0<t) (ov : ∀ x, (active F t x).card ≤ N) (x y : Base s) :
    |total F t x-total F t y| ≤ (2*(N:ℝ))*((L:ℝ)/t*dist x y) := by
  classical
  let B := active F t x ∪ active F t y
  have sub : B ⊆ F := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have nn := mul_nonneg (div_nonneg L.coe_nonneg ht.le) (dist_nonneg (x:=x) (y:=y))
  have outside (p) (hp : p∈F) (ho : p ∉ B) : cut p t x - cut p t y = 0 := by
    have o : p ∉ active F t x ∧ p ∉ active F t y := by simpa [B,not_or] using ho
    have oo (z : Base s) (h : p ∉ active F t z) : cut p t z = 0 := by
      apply cut_zero ht
      have hn : ¬dist z p < 2*t := fun e => h (Finset.mem_filter.mpr ⟨hp,e⟩)
      linarith
    rw [oo x o.1,oo y o.2,sub_self]
  have count : (B.card:ℝ) ≤ 2*(N:ℝ) := by
    have c := (Finset.card_union_le (active F t x) (active F t y)).trans (add_le_add (ov x) (ov y))
    exact_mod_cast (show B.card ≤ 2*N by simpa only [B,two_mul] using c)
  rw [total,total,←Finset.sum_sub_distrib,←Finset.sum_subset sub outside]
  calc
    _ ≤ ∑ p∈B, |cut p t x-cut p t y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p∈B, ((L:ℝ)/t*dist x y) := Finset.sum_le_sum fun p _ => cut_lip hL p ht x y
    _ = (B.card:ℝ)*((L:ℝ)/t*dist x y) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right count nn

private theorem quot_difference (a b c d : ℝ) (hb : 1≤b) (hd : 1≤d) (hc : |c|≤1) :
    |a/b-c/d| ≤ |a-c| + |b-d| := by
  have pb := zero_lt_one.trans_le hb
  have pd := zero_lt_one.trans_le hd
  have pbd := mul_pos pb pd
  have bd : 1≤b*d := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd)]
  have e : a/b-c/d = (a-c)/b + c*(d-b)/(b*d) := by field_simp; ring
  rw [e]
  apply (abs_add_le ..).trans
  rw [abs_div,abs_div,abs_of_pos pb,abs_of_pos pbd,abs_mul,abs_sub_comm d b]
  exact add_le_add (div_le_self (abs_nonneg _) hb)
    ((div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) bd).trans
      ((mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans_eq (one_mul _)))

theorem partition_lip {L : ℝ≥0} (hL : LipschitzWith L (model s)) (F : Finset (Base s)) {N : ℕ} {t : ℝ}
    (ht : 0<t) (cov : ∀ x : Base s, ∃ p∈F, dist x p<t) (ov : ∀ x, (active F t x).card ≤ N)
    (p x y : Base s) :
    |partition F t p x-partition F t p y| ≤ ((1+2*(N:ℝ))*(L:ℝ))/t*dist x y := by
  have c := (abs_of_nonneg (cut_nonneg p t y)).trans_le (cut_le_one p t y)
  refine (quot_difference _ _ _ _ (total_one ht cov x) (total_one ht cov y) c).trans ?_
  exact (add_le_add (cut_lip hL p ht x y) (total_lip hL F ht ov x y)).trans_eq (by ring)

theorem chart_center_lip (U : Unitary s) (z : Fin s → ℂ) :
    dist (chart U z) (center U) ≤ 2*‖TensorMetric.hilb z‖ := by
  rw [dist_comm]
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))).mp
  rw [chart_dist_sq]
  apply (div_le_self (by positivity) (by nlinarith [sq_nonneg ‖TensorMetric.hilb z‖])).trans
  nlinarith [sq_nonneg ‖TensorMetric.hilb z‖]

def echart (U : Unitary s) (z : EuclideanSpace ℂ (Fin s)) : Base s := chart U ((WithLp.equiv 2 _) z)

theorem partition_center_derivative {L : ℝ≥0} (hL : LipschitzWith L (model s))
    (F : Finset (Base s)) {N : ℕ} {t : ℝ} (ht : 0<t)
    (cov : ∀ x : Base s, ∃ p∈F, dist x p<t) (ov : ∀ x, (active F t x).card ≤ N)
    (p : Base s) (U : Unitary s) :
    ‖fderiv ℝ (fun z => partition F t p (echart U z)) 0‖ ≤ (2*(1+2*(N:ℝ))*(L:ℝ))/t := by
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  apply Filter.Eventually.of_forall
  intro z
  have h := partition_lip hL F ht cov ov p (echart U z) (echart U 0)
  have ez : echart U 0 = center U := center_chart_zero U
  have k := chart_center_lip U ((WithLp.equiv 2 _) z)
  change dist (echart U z) (center U) ≤ 2*‖z‖ at k
  rw [ez] at h
  simpa only [ez,sub_zero,Real.norm_eq_abs] using h.trans
    ((mul_le_mul_of_nonneg_left k (by positivity)).trans_eq (by ring))

/-- A single construction provides uniform packing, genuine smooth
partitions, strict subordination, and the (r^{-1}) derivative estimate
at every center. -/
theorem uniform_partition (s : ℕ) {η : ℝ} (hη : 0<η) :
    ∃ (N : ℕ) (C : ℝ), 0≤C ∧ ∀ {r : ℝ}, 0<r →
      ∃ F : Finset (Base s), ∃ ρ : Base s → Base s → ℝ,
        (F : Set (Base s)).Pairwise (fun x y => η*r ≤ dist x y) ∧
        (∀ x : Base s, ∃ p∈F, dist x p<η*r) ∧
        (∀ x, (active F (η*r) x).card ≤ N) ∧
        (∀ x, ∑ p∈F, ρ p x = 1) ∧ (∀ p x, 0≤ρ p x ∧ ρ p x≤1) ∧
        (∀ p, tsupport (ρ p) ⊆ closedBall p (3/2*(η*r))) ∧
        (∀ p (U : Unitary s), ContDiff ℝ ∞ (fun z => ρ p (chart U z))) ∧
        ∀ p (U : Unitary s), ‖fderiv ℝ (fun z => ρ p (echart U z)) 0‖ ≤ C/r := by
  obtain ⟨L,hL⟩ := model_lipschitz s
  obtain ⟨N,net⟩ := ProjectivePacking.projective_net s hη (2*η)
  refine ⟨N,2*(1+2*(N:ℝ))*(L:ℝ)/η,by positivity,?_⟩
  intro r hr
  obtain ⟨F,sep,cov,hN⟩ := net hr
  have ov (x : Base s) : (active F (η*r) x).card ≤ N := by simpa only [active,mul_assoc] using hN x
  have ht := mul_pos hη hr
  refine ⟨F,partition F (η*r),sep,cov,ov,partition_sum ht cov,?_,partition_tsupport F ht,
    partition_smooth ht cov,?_⟩
  · intro p x
    refine ⟨div_nonneg (cut_nonneg _ _ _) (zero_le_one.trans (total_one ht cov _)),?_⟩
    exact (div_le_one (zero_lt_one.trans_le (total_one ht cov _))).mpr ((cut_le_one ..).trans (total_one ht cov _))
  · intro p U
    exact (partition_center_derivative hL F ht cov ov p U).trans_eq (by ring)

#print axioms uniform_partition
#print axioms partition_smooth
#print axioms partition_center_derivative
end ADMath.ProjectiveCutoffs
