import ADMath.ResolutionTensors
import ADMath.ProjectiveInvariance

/-! Quantitative comparison of the actual transverse tensor metrics of
nearby projective centers. Only the normalized radius and the number of
tensor slots occur in the comparison constant. -/
noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace
namespace ADMath.MovingTensorNorm
open TensorMetric
variable {d D : ℕ}

def energy {ι : Type*} [Fintype ι] (u : ι → ℂ) := ∑ i, ‖u i‖^2

private theorem head_tail (M N : VMatrix d) (u : Tensor d (D+1)) (i : Fin d) (a : Word d D) :
    (∑ j, M i j * power N (fun b => u (Fin.cons j b)) a) =
      power N (fun b => act M (fun j => u (Fin.cons j b)) i) a := by
  simp only [power,act,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A one-slot bound relative to a second quadratic form tensorizes,
including singular forms and tensors outside the symmetric subspace. -/
theorem tensorize (M N : VMatrix d) {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ x, energy (act M x) ≤ C * energy (act N x)) (u : Tensor d D) :
    energy (power M u) ≤ C^D * energy (power N u) := by
  classical
  induction D with
  | zero =>
    simp [power,energy]
  | succ D ih =>
    let v (a : Word d D) (j : Fin d) := power M (fun b => u (Fin.cons j b)) a
    have first (i : Fin d) (a : Word d D) : power M u (Fin.cons i a) = act M (v a) i :=
      ResolutionTensors.power_cons (Matrix.of M) u i a
    let g (i : Fin d) (b : Word d D) := act N (fun j => u (Fin.cons j b)) i
    have mixed (i : Fin d) (a : Word d D) : act N (v a) i = power M (g i) a :=
      head_tail N M u i a
    have last (i : Fin d) (a : Word d D) : power N (g i) a = power N u (Fin.cons i a) :=
      (head_tail N N u i a).symm.trans (ResolutionTensors.power_cons (Matrix.of N) u i a).symm
    calc
      energy (power M u) = ∑ a, energy (act M (v a)) := by
        unfold energy
        rw [sum_cons]
        simp_rw [first]
        rw [Finset.sum_comm]
      _ ≤ C * ∑ a, energy (act N (v a)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => bound _
      _ = C * ∑ i, energy (power M (g i)) := by
        unfold energy
        simp_rw [mixed]
        rw [Finset.sum_comm]
      _ ≤ C * (C^D * ∑ i, energy (power N (g i))) := by
        apply mul_le_mul_of_nonneg_left _ hC
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => ih (g i)
      _ = C^(D+1)*energy (power N u) := by
        rw [pow_succ,←mul_assoc,mul_comm C (C^D)]
        congr 1
        unfold energy
        simp_rw [last]
        exact (sum_cons (fun w : Word d (D+1) => ‖power N u w‖^2)).symm

private theorem projection_rank_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a x : E) (ha : ‖a‖=1) : Scaling.proj (ℂ ∙ a) x = inner (𝕜 := ℂ) a x • a := by
  rw [Scaling.proj,Submodule.orthogonalProjection_singleton,ha]
  simp

theorem projection_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b x : E) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    ‖Scaling.proj (ℂ ∙ a) x - Scaling.proj (ℂ ∙ b) x‖ ≤ (2*‖a-b‖)*‖x‖ := by
  rw [projection_rank_one a x ha,projection_rank_one b x hb]
  have h :
      inner (𝕜 := ℂ) a x • a - inner (𝕜 := ℂ) b x • b =
      inner (𝕜 := ℂ) a x • (a-b) + inner (𝕜 := ℂ) (a-b) x • b := by
    rw [inner_sub_left,sub_smul,smul_sub]
    abel
  rw [h]
  apply (norm_add_le _ _).trans
  simp only [norm_smul,hb,mul_one]
  have t := norm_inner_le_norm (𝕜 := ℂ) a x
  rw [ha,one_mul] at t
  have d := norm_inner_le_norm (𝕜 := ℂ) (a-b) x
  nlinarith only [mul_le_mul_of_nonneg_right t (norm_nonneg (a-b)),d]

def riesz (a : Vector d) := hilb (fun i => conj (a i))

theorem riesz_unit (a : Vector d) (h : energy a = 1) : ‖riesz a‖ = 1 := by
  have hs : ‖riesz a‖^2 = 1 := by simpa [riesz,energy,PiLp.norm_sq_eq_of_L2] using h
  nlinarith only [hs,norm_nonneg (riesz a)]

theorem riesz_dist (a b : Vector d) : ‖riesz a-riesz b‖ = ‖hilb a-hilb b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  change ‖conj (a i)-conj (b i)‖^2 = ‖a i-b i‖^2
  rw [←map_sub,RCLike.norm_conj]

theorem slot_bound (a b : Vector d) (ha : energy a=1) (hb : energy b=1) {r L : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hL : 0 ≤ L) (near : ‖hilb a-hilb b‖ ≤ L*r) (x : Vector d) :
    energy (act (transverse a r) x) ≤ (1+2*L)^2 * energy (act (transverse b r) x) := by
  have hp (v : EuclideanSpace ℂ (Fin d)) :
      ‖Scaling.proj (ℂ ∙ riesz a) v - Scaling.proj (ℂ ∙ riesz b) v‖ ≤ (2*L*r)*‖v‖ := by
    apply (projection_diff _ _ v (riesz_unit a ha) (riesz_unit b hb)).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [riesz_dist]
    linarith
  have H := Scaling.nearby_center (ℂ ∙ riesz b) (ℂ ∙ riesz a)
    hr hr1 (mul_nonneg zero_le_two hL) hp (hilb x)
  unfold riesz at H
  rw [←transverse_hilbert a x ha r,←transverse_hilbert b x hb r] at H
  have hs := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans H)).mpr H
  simpa only [mul_pow,PiLp.norm_sq_eq_of_L2,energy] using hs

/-- For unit covector representatives at chordal distance at most Lr,
all order-D tensors have comparable squared norms at the two centers. -/
theorem compare (a b : Vector d) (ha : energy a=1) (hb : energy b=1) {r L : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hL : 0 ≤ L) (near : ‖hilb a-hilb b‖ ≤ L*r) (u : Tensor d D) :
    let K := ((1+2*L)^2)^D
    let atA := energy (power (transverse a r) u)
    let atB := energy (power (transverse b r) u)
    atA ≤ K*atB ∧ atB ≤ K*atA :=
  ⟨tensorize _ _ (sq_nonneg _) (slot_bound a b ha hb hr hr1 hL near) u,
   tensorize _ _ (sq_nonneg _) (slot_bound b a hb ha hr hr1 hL (by rw [norm_sub_rev]; exact near)) u⟩

open ProjectiveMeasure ProjectiveInvariance SphereMoments SphereLift
open Set Metric

/-- Choose centered coordinates for each of the actual projective points. -/
def pole (s : ℕ) : Space s := EuclideanSpace.single 0 1

def north (s : ℕ) : Surface s := ⟨pole s,by simp [Metric.mem_sphere,pole]⟩

theorem choose_unitary {s : ℕ} (x : Surface s) : ∃ U : Unitary s, U (pole s) = x := by
  classical
  let J : Set (Fin (s+1)) := {0}
  let v : Fin (s+1) → Space s := fun _ => x
  have orth : Orthonormal ℂ (J.restrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have eq : i=j := by
      apply Subtype.ext
      exact (Set.mem_singleton_iff.mp i.property).trans (Set.mem_singleton_iff.mp j.property).symm
    subst j
    simp [Set.restrict,v,inner_self_eq_norm_sq_to_K,norm_unit]
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [Space] : Module.finrank ℂ (Space s) = Fintype.card (Fin (s+1))) orth
  refine ⟨b.repr.symm,?_⟩
  rw [pole,b.repr_symm_single]
  exact hb _ (Set.mem_singleton _)

def affineVec {s : ℕ} (z : Vector s) : Space s := hilb (Fin.cons 1 z)

theorem affine_ne {s : ℕ} (z : Vector s) : affineVec z ≠ 0 := by
  intro he
  have h := congrArg (fun w : Space s => w 0) he
  change (1:ℂ) = 0 at h
  exact one_ne_zero h

def affineUnit {s : ℕ} (z : Vector s) : Surface s := by
  let w := affineVec z
  refine ⟨(‖w‖⁻¹ : ℝ) • w,?_⟩
  rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (affine_ne z))]

theorem affine_tail_norm {s : ℕ} (z : Vector s) :
    ‖affineVec z-pole s‖ = ‖hilb z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [Fin.sum_univ_succ]
  simp only [PiLp.sub_apply,pole,EuclideanSpace.single_apply,if_pos rfl,Fin.succ_ne_zero,if_false,
    affineVec,hilb,WithLp.equiv_symm_pi_apply,Fin.cons_zero,Fin.cons_succ,sub_self,norm_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,sub_zero,ite_true]

theorem affine_near {s : ℕ} (z : Vector s) :
    ‖(affineUnit z : Space s)-pole s‖ ≤ 2*‖hilb z‖ := by
  let w := affineVec z
  have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (affine_ne z)
  have distance : ‖(affineUnit z : Space s)-w‖ = |‖w‖-1| := by
    change ‖(‖w‖⁻¹ : ℝ) • w - w‖ = _
    have he : (‖w‖⁻¹ : ℝ) • w - w = (‖w‖⁻¹-1) • w := by rw [sub_smul,one_smul]
    rw [he,norm_smul,Real.norm_eq_abs]
    calc
      _ = |(‖w‖⁻¹-1)*‖w‖| := by rw [abs_mul,abs_of_nonneg (norm_nonneg _)]
      _ = |1-‖w‖| := by rw [sub_mul,inv_mul_cancel₀ hn,one_mul]
      _ = _ := abs_sub_comm ..
  have diff : |‖w‖-1| ≤ ‖w-pole s‖ := by
    have h := abs_norm_sub_norm_le w (pole s)
    simpa [pole] using h
  have T := dist_triangle (affineUnit z : Space s) w (pole s)
  simp only [dist_eq_norm] at T
  rw [distance] at T
  calc
    _ ≤ ‖w-pole s‖+‖w-pole s‖ := T.trans (add_le_add_right diff _)
    _ = _ := by rw [show ‖w-pole s‖ = ‖hilb z‖ from affine_tail_norm z]; ring

variable {s : ℕ}

def atUnit (r : ℝ) (u : Tensor (s+1) D) (x : Surface s) : ℝ :=
  energy (power (transverse (fun i => (x:Space s) i) r) u)

theorem phase_invariant (r : ℝ) (u : Tensor (s+1) D) : PhaseInvariant (atUnit r u) := by
  intro x y c hc he
  have eq (i : Fin (s+1)) : (x : Space s) i = c * (y : Space s) i := by rw [he]; rfl
  have hcc : conj c * c = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]
    norm_num
  have mat : transverse (fun i => (x:Space s) i) r = transverse (fun i => (y:Space s) i) r := by
    funext i j
    unfold transverse
    dsimp only
    rw [eq i,eq j,map_mul]
    linear_combination (1-(r:ℂ))*conj ((y:Space s) i)*(y:Space s) j * hcc
  exact congrArg (fun T => energy (power T u)) mat

def tensorEnergy (r : ℝ) (u : Tensor (s+1) D) (p : Base s) := descend (atUnit r u) p

theorem tensorEnergy_hopf (r : ℝ) (u : Tensor (s+1) D) (x : Surface s) :
    tensorEnergy r u (hopf x) = atUnit r u x := descend_hopf (phase_invariant r u) x

theorem affine_is_chart (z : Vector s) :
    hopf (affineUnit z) = Projectivization.mk ℂ (affineVec z) (affine_ne z) := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨(‖affineVec z‖⁻¹ : ℝ),by
    change ((↑(‖affineVec z‖⁻¹) : ℂ) • affineVec z) = (‖affineVec z‖⁻¹ : ℝ) • affineVec z
    exact Complex.coe_smul ..⟩

def chart (U : Unitary s) (z : Vector s) := rotateBase U (hopf (affineUnit z))

/-- A unitary chart at any projective center, with the same upper and lower
tensor-metric bounds on the entire scaled Euclidean ball. The chosen unitary
depends only on the center, not on the radius, the degree or the tensor. -/
theorem scaled_chart_comparison (p : Base s) :
    ∃ U : Unitary s, hopf (rotate U (north s)) = p ∧
      ∀ {r L : ℝ}, 0 < r → r ≤ 1 → 0 ≤ L → ∀ z : Vector s, ‖hilb z‖ ≤ L →
      ∀ (D : ℕ) (u : Tensor (s+1) D),
        let K := ((1+2*(2*L))^2)^D
        let M := tensorEnergy r u (chart U (r • z))
        let M₀ := tensorEnergy r u p
        M ≤ K*M₀ ∧ M₀ ≤ K*M := by
  obtain ⟨x,rfl⟩ := hopf_surjective s p
  obtain ⟨U,hU⟩ := choose_unitary x
  have hcenter : rotate U (north s) = x := Subtype.ext hU
  refine ⟨U,congrArg hopf hcenter,?_⟩
  intro r L hr h1 hL z hz D u
  let v := rotate U (affineUnit (r • z))
  have near : ‖(v:Space s)-(x:Space s)‖ ≤ (2*L)*r := by
    change ‖U (affineUnit (r • z) : Space s)-(x:Space s)‖ ≤ _
    rw [←hU,←map_sub,U.norm_map]
    have H := affine_near (r • z)
    have hsmul : hilb (r • z) = r • hilb z := rfl
    rw [hsmul,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at H
    nlinarith only [H,mul_le_mul_of_nonneg_left hz hr.le]
  have unit (w : Surface s) : energy (fun i => (w:Space s) i) = 1 := by
    have h := congrArg (fun a : ℝ => a^2) (norm_unit w)
    simpa only [PiLp.norm_sq_eq_of_L2,energy,one_pow] using h
  change tensorEnergy r u (hopf v) ≤ _ ∧ _ ≤ _*tensorEnergy r u (hopf v)
  simp only [tensorEnergy_hopf]
  exact compare _ _ (unit v) (unit x) hr h1 (mul_nonneg zero_le_two hL) near u

#print axioms choose_unitary
#print axioms scaled_chart_comparison
#print axioms compare
end ADMath.MovingTensorNorm
