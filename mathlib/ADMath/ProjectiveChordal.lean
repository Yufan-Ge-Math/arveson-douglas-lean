import ADMath.ProjectiveNeighborhoodVolume
import ADMath.ProjectiveSubmean
import ADMath.FixedResolutionLift

/-! Chordal geometry of the actual projective base, with the distance
induced by the Hilbert-Schmidt embedding into rank-one projections. -/
noncomputable section
open MeasureTheory Metric Set
open scoped ADMath.ProjectiveMeasure InnerProductSpace ComplexConjugate
namespace ADMath.ProjectiveChordal
open SphereMoments SphereLift ProjectiveMeasure ProjectiveInvariance MovingTensorNorm
open ProjectiveAtlas
variable {s : ℕ}

abbrev HS (s : ℕ) := EuclideanSpace ℂ (Fin (s+1) × Fin (s+1))

def rankOne (v : Space s) : HS s := (WithLp.equiv 2 _).symm fun p => v p.1 * conj (v p.2)

theorem inner_rank (u v : Space s) :
    inner (𝕜:=ℂ) (rankOne u) (rankOne v) = (‖inner (𝕜:=ℂ) u v‖^2 : ℝ) := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  simp only [PiLp.inner_apply,RCLike.inner_apply,rankOne,WithLp.equiv_symm_pi_apply,Fintype.sum_prod_type,
    map_sum,map_mul,starRingEnd_self_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

theorem rank_norm (u : Surface s) : ‖rankOne (u:Space s)‖=1 := by
  have h := inner_rank (u:Space s) u
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,norm_unit] at h
  have eq : ‖rankOne (u:Space s)‖^2=1 := by exact_mod_cast (show ((‖rankOne (u:Space s)‖:ℂ)^2)=1 by simpa using h)
  nlinarith [norm_nonneg (rankOne (u:Space s))]

theorem rank_phase (c : ℂ) (hc : ‖c‖=1) (v : Space s) : rankOne (c • v) = rankOne v := by
  have he : c * conj c = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]; norm_num
  ext k
  change (c * v k.1) * conj (c * v k.2) = _
  rw [map_mul]
  change _ = v k.1 * conj (v k.2)
  calc
    _ = (c*conj c)*(v k.1 * conj (v k.2)) := by ring
    _ = _ := by rw [he,one_mul]

def projector (p : Base s) := rankOne (((hopf_surjective s p).choose : Surface s) : Space s)

theorem projector_hopf (v : Surface s) : projector (hopf v) = rankOne (v:Space s) := by
  obtain ⟨c,hc,eq⟩ := (hopf_eq_iff _ _).mp ((hopf_surjective s (hopf v)).choose_spec)
  unfold projector
  rw [eq,rank_phase _ hc]

theorem continuous_rank : Continuous (@rankOne s) := by
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (s+1) × Fin (s+1) => ℂ)).symm.continuous.comp
  apply continuous_pi
  intro k
  let E := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (s+1) => ℂ)
  exact ((continuous_apply k.1).comp E.continuous).mul
    (Complex.continuous_conj.comp ((continuous_apply k.2).comp E.continuous))

theorem continuous_projector : Continuous (@projector s) := by
  apply continuous_coinduced_dom.2
  simpa only [Function.comp_def,projector_hopf] using continuous_rank.comp (continuous_subtype_val (p := fun v : Space s => v ∈ sphere 0 1))

theorem projector_injective : Function.Injective (@projector s) := by
  intro x y he
  obtain ⟨u,rfl⟩ := hopf_surjective s x
  obtain ⟨v,rfl⟩ := hopf_surjective s y
  rw [projector_hopf,projector_hopf] at he
  let c := inner (𝕜:=ℂ) (u:Space s) v
  have eq : (v:Space s) = c • (u:Space s) := by
    ext i
    have hv (a : Space s) : ∑ j, rankOne a (i,j)*(v:Space s) j = a i * inner (𝕜:=ℂ) a v := by
      simp only [rankOne,WithLp.equiv_symm_pi_apply,PiLp.inner_apply,RCLike.inner_apply,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e := congrArg (fun A : HS s => ∑ j, A (i,j)*(v:Space s) j) he
    dsimp only at e
    rw [hv,hv,inner_self_eq_norm_sq_to_K,norm_unit] at e
    simpa [c,mul_comm] using e.symm
  symm
  exact (Projectivization.mk_eq_mk_iff' ..).mpr ⟨c,eq.symm⟩

theorem isEmbedding : Topology.IsEmbedding (@projector s) :=
  continuous_projector.isClosedEmbedding projector_injective |>.isEmbedding

scoped instance (s : ℕ) : MetricSpace (Base s) := isEmbedding.comapMetricSpace projector

open scoped ADMath.ProjectiveChordal

theorem dist_hopf (u v : Surface s) :
    dist (hopf u) (hopf v)^2 = 2*(1-‖inner (𝕜:=ℂ) (u:Space s) v‖^2) := by
  change dist (projector (hopf u)) (projector (hopf v))^2 = _
  rw [projector_hopf,projector_hopf,dist_eq_norm,norm_sub_sq (𝕜:=ℂ),inner_rank,
    rank_norm,rank_norm]
  change 1^2-2*(‖inner (𝕜:=ℂ) (u:Space s) v‖^2)+1^2=_
  ring

theorem isometry_rotate (U : Unitary s) : Isometry (rotateBase U) := by
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨u,rfl⟩ := hopf_surjective s x
  obtain ⟨v,rfl⟩ := hopf_surjective s y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [rotate_hopf,rotate_hopf,dist_hopf,dist_hopf]
  change 2*(1-‖inner (𝕜:=ℂ) (U (u:Space s)) (U (v:Space s))‖^2)=_
  rw [U.inner_map_map]

def center (U : Unitary s) : Base s := rotateBase U (hopf (north s))

theorem inverse_rotate (U : Unitary s) (x : Base s) :
    rotateBase U (rotateBase U.symm x) = x := by
  obtain ⟨v,rfl⟩ := hopf_surjective s x
  rw [rotate_hopf,rotate_hopf]
  exact congrArg hopf (Subtype.ext (U.apply_symm_apply _))

theorem center_chart_zero (U : Unitary s) : chart U 0 = center U := by
  unfold chart center
  congr 2
  apply Subtype.ext
  have eq : affineVec (0 : Fin s → ℂ) = pole s := by
    ext i
    cases i using Fin.cases <;> simp [affineVec,pole,EuclideanSpace.single_apply,TensorMetric.hilb]
  change ‖affineVec (0 : Fin s → ℂ)‖⁻¹ • affineVec 0 = pole s
  rw [eq]
  simp [pole]

theorem norm_affine_sq (z : Fin s → ℂ) : ‖affineVec z‖^2 = 1 + ‖TensorMetric.hilb z‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
  change ‖(1 : ℂ)‖^2 + (∑ i : Fin s, ‖z i‖^2) = _
  simp

theorem north_inner (v : Space s) : inner (𝕜:=ℂ) (pole s) v = v 0 := by
  simp [pole,PiLp.inner_apply,RCLike.inner_apply,EuclideanSpace.single_apply,mul_ite]

theorem chart_dist_sq (U : Unitary s) (z : Fin s → ℂ) :
    dist (center U) (chart U z)^2 = 2*‖TensorMetric.hilb z‖^2/(1+‖TensorMetric.hilb z‖^2) := by
  rw [center,chart,(isometry_rotate U).dist_eq,dist_hopf]
  change 2*(1-‖inner (𝕜:=ℂ) (pole s) (affineUnit z : Space s)‖^2) = _
  rw [north_inner]
  change 2*(1-‖(‖affineVec z‖⁻¹:ℝ) • (1:ℂ)‖^2) = _
  rw [norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_pow,norm_affine_sq]
  have h : 1+‖TensorMetric.hilb z‖^2 ≠ 0 := by positivity
  field_simp [h]

theorem chart_of_near (U : Unitary s) {x : Base s} (h : dist (center U) x < 1) :
    ∃ z, chart U z = x := by
  let y := rotateBase U.symm x
  have ey : rotateBase U y = x := inverse_rotate U x
  have near : dist (hopf (north s)) y < 1 := by simpa only [← ey,center,(isometry_rotate U).dist_eq] using h
  have dom : y ∈ HopfCoordinates.domain s := by
    obtain ⟨v,hv⟩ := hopf_surjective s y
    rw [←hv,HopfCoordinates.domain_hopf]
    intro hz
    rw [←hv] at near
    have hs := dist_hopf (north s) v
    change dist (hopf (north s)) (hopf v)^2 = 2*(1-‖inner (𝕜:=ℂ) (pole s) (v:Space s)‖^2) at hs
    rw [north_inner,hz,norm_zero] at hs
    nlinarith [dist_nonneg (x:=hopf (north s)) (y:=hopf v)]
  exact ⟨HopfCoordinates.coords y, (congrArg (rotateBase U) (affine_coords dom)).trans ey⟩

theorem chart_to_ball (U : Unitary s) {t : ℝ} {z : Fin s → ℂ} (hz : ‖TensorMetric.hilb z‖<t) :
    chart U z ∈ ball (center U) (2*t) := by
  rw [mem_ball,dist_comm]
  have e := chart_dist_sq U z
  have hp : 0<1+‖TensorMetric.hilb z‖^2 := by positivity
  have d := dist_nonneg (x:=center U) (y:=chart U z)
  have hd : dist (center U) (chart U z)^2 ≤ 2*‖TensorMetric.hilb z‖^2 := by
    rw [e]; exact div_le_self (by positivity) (by nlinarith [sq_nonneg ‖TensorMetric.hilb z‖])
  nlinarith [norm_nonneg (TensorMetric.hilb z),sq_nonneg (dist (center U) (chart U z) + 2*‖TensorMetric.hilb z‖),
    sq_nonneg ‖TensorMetric.hilb z‖,mul_self_lt_mul_self (norm_nonneg _) hz]

theorem ball_to_chart (U : Unitary s) {t : ℝ} (ht : t≤1) {x : Base s} (hx : x ∈ ball (center U) t) :
    ∃ z : Fin s → ℂ, ‖TensorMetric.hilb z‖ < t ∧ chart U z = x := by
  have near : dist (center U) x < t := by simpa only [mem_ball,dist_comm] using hx
  obtain ⟨z,rfl⟩ := chart_of_near U (near.trans_le ht)
  refine ⟨z,?_,rfl⟩
  let q := ‖TensorMetric.hilb z‖
  let a := dist (center U) (chart U z)
  have e : a^2*(1+q^2) = 2*q^2 := (eq_div_iff (by positivity)).mp (chart_dist_sq U z)
  have ha : a^2<1 := by nlinarith [mul_self_lt_mul_self dist_nonneg (near.trans_le ht)]
  have cmp : q^2≤a^2 := by nlinarith [mul_le_mul_of_nonneg_right ha.le (sq_nonneg q)]
  exact ((sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp cmp).trans_lt near

#print axioms chart_dist_sq
#print axioms ball_to_chart
end ADMath.ProjectiveChordal
