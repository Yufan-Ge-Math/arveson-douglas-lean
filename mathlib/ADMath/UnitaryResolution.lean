import ADMath.SyzygyMetric

/-! Unitary transport of the polynomial matrices, syzygy tensors and
transverse energies between centered affine frames. -/
noncomputable section
open MvPolynomial
open scoped InnerProductSpace ComplexConjugate
namespace ADMath.UnitaryResolution
open TensorMetric MovingTensorNorm ResolutionScaling ResolutionEmbedding
open SphereMoments SphereLift ProjectiveMeasure ProjectiveInvariance
variable {s D : ℕ} {H : ℕ → ℕ}

def coeffMatrix (U : Unitary s) : Matrix (Fin (s+1)) (Fin (s+1)) ℂ :=
  Matrix.of fun i j => U (EuclideanSpace.single i 1) j

theorem sum_apply {q : ℕ} (f : Fin q → Space s) (j : Fin (s+1)) :
    (∑ i, f i) j = ∑ i, f i j := map_sum (PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Fin (s+1) => ℂ) j) f Finset.univ

theorem expansion (x : Space s) : x = ∑ i, x i • EuclideanSpace.single i 1 := by
  ext j
  simp [sum_apply,EuclideanSpace.single_apply,PiLp.smul_apply,smul_eq_mul,mul_ite]

theorem position (U : Unitary s) (x : Space s) (j : Fin (s+1)) :
    ∑ i, coeffMatrix U i j * x i = U x j := by
  conv_rhs => rw [expansion x,map_sum]
  simp only [coeffMatrix,Matrix.of_apply,map_smul,sum_apply,PiLp.smul_apply,smul_eq_mul,mul_comm]

theorem covector (U : Unitary s) (x : Space s) (i : Fin (s+1)) :
    ∑ j, coeffMatrix U i j * conj (U x j) = conj (x i) := by
  have q := U.inner_map_map x (EuclideanSpace.single i 1)
  simpa only [PiLp.inner_apply, RCLike.inner_apply,coeffMatrix,Matrix.of_apply,
    EuclideanSpace.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] using q

theorem eval_pull (U : Unitary s) (x : Space s) (f : Poly (s+1)) :
    eval (fun i => x i) (substitute (coeffMatrix U) f) = eval (fun i => U x i) f := by
  rw [ResolutionTensors.eval_substitute]
  simp only [position]

def pull (U : Unitary s) : Poly (s+1) ≃ₐ[ℂ] Poly (s+1) := by
  apply AlgEquiv.ofAlgHom (substitute (coeffMatrix U)) (substitute (coeffMatrix U.symm))
  · apply DFunLike.ext
    intro f
    apply MvPolynomial.funext
    intro x
    exact (eval_pull U (hilb x) _).trans ((eval_pull U.symm (U (hilb x)) f).trans (by rw [U.symm_apply_apply]; rfl))
  · apply DFunLike.ext
    intro f
    apply MvPolynomial.funext
    intro x
    exact (eval_pull U.symm (hilb x) _).trans ((eval_pull U (U.symm (hilb x)) f).trans (by rw [U.apply_symm_apply]; rfl))

theorem metric_intertwines (U : Unitary s) (x : Space s) (r : ℝ) :
    scaleMatrix (fun i => x i) r * coeffMatrix U =
      coeffMatrix U * scaleMatrix (fun i => U x i) r := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  calc
    _ = (r:ℂ)*coeffMatrix U i j + (1-(r:ℂ))*conj (x i)*(U x j) := by
      rw [←position U x j]
      simp only [scaleMatrix,Matrix.of_apply,transverse,add_mul,ite_mul,zero_mul,
        Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [←covector U x i]
      simp only [scaleMatrix,Matrix.of_apply,transverse,mul_add,mul_ite,mul_zero,
        Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.mul_sum,Finset.sum_mul]
      rw [mul_comm (r:ℂ)]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem energy_matrix (U : Unitary s) (v : Vector (s+1)) :
    energy (act (coeffMatrix U) v) = energy v := by
  let x := U.symm (riesz v)
  have H (i) := covector U x i
  have eq (i) : act (coeffMatrix U) v i = conj (x i) := by
    simpa only [x,U.apply_symm_apply,riesz,hilb,WithLp.equiv_symm_pi_apply,starRingEnd_self_apply,act] using H i
  have sq := congrArg (fun t : ℝ => t^2) (U.symm.norm_map (riesz v))
  simpa only [energy,eq,RCLike.norm_conj,PiLp.norm_sq_eq_of_L2,riesz,hilb,
    WithLp.equiv_symm_pi_apply,x] using sq

theorem power_mul {d t : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (u : Tensor d t) :
    power A (power B u) = power (A*B) u := by
  funext w
  simp only [power,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  simp only [Matrix.mul_apply,Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Finset.prod_mul_distrib]
  ring

theorem power_id {d t : ℕ} (u : Tensor d t) :
    power (1 : Matrix (Fin d) (Fin d) ℂ) u = u := by
  induction t with
  | zero => funext w; simp [power,Subsingleton.elim (default : Word d 0) w]
  | succ t ih =>
    funext w
    rw [←Fin.cons_self_tail w,ResolutionTensors.power_cons]
    simp only [ih,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem tensor_isometry (U : Unitary s) (u : Tensor (s+1) D) :
    energy (power (coeffMatrix U) u) = energy u := by
  let N : Matrix (Fin (s+1)) (Fin (s+1)) ℂ := 1
  have idM (v : Vector (s+1)) : act N v = v := by funext i; simp [N,act,Matrix.one_apply,ite_mul]
  have fwd := tensorize (coeffMatrix U) N zero_le_one (fun v => by rw [idM,energy_matrix,one_mul]) u
  have rev := tensorize N (coeffMatrix U) zero_le_one (fun v => by rw [idM,energy_matrix,one_mul]) u
  simp only [N,power_id,one_pow,one_mul] at fwd rev
  exact le_antisymm fwd rev

theorem rotate_energy (U : Unitary s) (x : Surface s) (r : ℝ) (u : Tensor (s+1) D) :
    atUnit r (power (coeffMatrix U) u) x = atUnit r u (rotate U x) := by
  change energy (power (scaleMatrix (fun i => (x:Space s) i) r) (power (coeffMatrix U) u)) =
    energy (power (scaleMatrix (fun i => U x i) r) u)
  rw [power_mul,metric_intertwines,←power_mul,tensor_isometry]

def physical (U : Unitary s) (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r) :
    Matrices (s+1) D H :=
  fun j k => row (pull U).symm (ScaledFamily.pulled p r hr j k)

def chartMatrix (U : Unitary s) (r : ℝ) (B : Matrices (s+1) D H) :=
  ScaledFamily.chartMatrix r (fun j k => row (pull U) (B j k))

theorem chartMatrix_eval (U : Unitary s) (r : ℝ) (B : Matrices (s+1) D H) (j i k) (z : Vector s) :
    eval z (chartMatrix U r B j i k) =
      eval (fun l => U (affineVec (r • z)) l) (B j k i) := by
  rw [chartMatrix,ScaledFamily.chartMatrix,ScaledFamily.eval_dilate,ResolutionTensors.chart_eval]
  exact eval_pull U (affineVec (r • z)) _

theorem pulled_chart (U : Unitary s) (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r) :
    chartMatrix U r (physical U p r hr) = ScaledFamily.chartMatrix r (ScaledFamily.pulled p r hr) := by
  simp only [chartMatrix,physical,row_cancel]

theorem rotate_embed (U : Unitary s) (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r) (j k) :
    power (coeffMatrix U) (embed (physical U p r hr) j k) = embed (ScaledFamily.pulled p r hr) j k := by
  apply SyzygyMetric.embed_substitute
  · intro j k l
    exact (pull U).apply_symm_apply _
  · intro j k l
    exact substitute_degree _ (substitute_degree _ (ResolutionCompact.data_degree p.val.2 j k l))

theorem rotate_fiber (U : Unitary s) (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r)
    (j) (c : Fin (ResolutionFamily.sizes (s+1) D H (j+1)) → ℂ) (z : Vector s) :
    tensorEnergy r (assemble (embed (physical U p r hr) j) c) (chart U (r • z)) =
      SyzygyMetric.fiber p r hr (j+1) c z := by
  change tensorEnergy _ _ (hopf (rotate U (affineUnit (r • z)))) = tensorEnergy _ _ (hopf _)
  rw [tensorEnergy_hopf,tensorEnergy_hopf,←rotate_energy,SyzygyMetric.power_assemble]
  simp only [rotate_embed]

/-- Pointwise squared bundle norm of the physical complex, in the chart
z ↦ U[1:rz]. The line metric is the norm of the chart's unitary frame.
The tensor metric itself is computed at the physical projective point. -/
def valueSq (U : Unitary s) (B : Matrices (s+1) D H) (r : ℝ) (n : ℕ) :
    (j : ℕ) → (Fin (ResolutionFamily.sizes (s+1) D H j) → ℂ) → Vector s → ℝ
  | 0,c,z => ‖ProjectiveCurvature.lineMetric n (r • z)‖ * energy c
  | j+1,c,z => ‖ProjectiveCurvature.lineMetric (n-(D+j)) (r • z)‖ *
      tensorEnergy r (assemble (embed B j) c) (chart U (r • z))

theorem valueSq_eq (U : Unitary s) (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r)
    (n j) (c : Fin (ResolutionFamily.sizes (s+1) D H j) → ℂ) (z : Vector s) :
    valueSq U (physical U p r hr) r n j c z = SyzygyMetric.sectionSq p r hr n j c z := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [valueSq,rotate_fiber,SyzygyMetric.sectionSq,SyzygyMetric.slots]

open EuclideanDivision WienerBallDivision WienerHolomorphic ResolutionFamily

set_option maxHeartbeats 1400000 in
/-- Uniform local lifting, on the Euclidean coordinate balls in a unitary
chart about every projective center, through all syzygy stages. All norms
and matrix equations refer to a resolution of the original physical ideal. -/
theorem all_centers (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ {b R : ℝ}, 0<b → 0<R →
      ∃ a K : ℝ, 0<a ∧ a<b ∧ 0≤K ∧
        ∀ x : Base s, ∃ U : Unitary s, hopf (rotate U (north s)) = x ∧
        ∀ I : Ideal (Poly (s+1)), GradedIdeal I → (∀ k, IdealLimits.hilbertValue I k = H k) →
        ∀ n : ℕ, D+s+1≤n → 0<n → R/Real.sqrt n≤1 →
        let r := R/Real.sqrt n
        ∃ B : Matrices (s+1) D H, Resolves I D _ B ∧ ∀ j ≤ s+1,
          ∀ (g : Chart s → Vec (sizes (s+1) D H j)) (M : ℝ), 0≤M →
            DifferentiableOn ℂ g (eball s b) → EuclideanDivision.Compatible (chartMatrix U r B) b j g →
            (∀ z ∈ eball s b, valueSq U B r n j (g z) z ≤ M^2) →
            ∃ u : Chart s → Vec (sizes (s+1) D H (j+1)), DifferentiableOn ℂ u (eball s a) ∧
              (∀ z ∈ eball s a, action (chartMatrix U r B j) z (u z) = g z) ∧
              ∀ z ∈ eball s a, valueSq U B r n (j+1) (u z) z ≤ K*M^2 := by
  obtain ⟨D,hD,all⟩ := SyzygyMetric.uniform_local m H bound
  refine ⟨D,hD,?_⟩
  intro b R hb hR
  obtain ⟨a,K,ha,hab,hK,localLift⟩ := all hb hR
  refine ⟨a,K,ha,hab,hK,?_⟩
  intro x
  obtain ⟨v,rfl⟩ := hopf_surjective s x
  obtain ⟨U,hU⟩ := choose_unitary v
  refine ⟨U,congrArg hopf (show rotate U (north s)=v from Subtype.ext hU),?_⟩
  intro I hI hilbI n hlarge hn hs
  let r := R/Real.sqrt n
  have hr : 0<r := div_pos hR (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  let e := pull U
  have de : PreservesDegree e := fun h => substitute_degree _ h
  have di : PreservesDegree e.symm := fun h => substitute_degree _ h
  obtain ⟨p,res,loc⟩ := localLift (imageIdeal e I) (image_graded e di hI)
    (fun k => (image_hilbert e de di I k).trans (hilbI k)) n hlarge hn hs
  refine ⟨physical U p r hr,?_,?_⟩
  · simpa only [image_inverse] using transport e.symm di de res
  · intro j hj g M hM hd hc hg
    rw [pulled_chart] at hc
    obtain ⟨u,hu,he,hou⟩ := loc j hj g M hM hd hc (fun z hz =>
      (valueSq_eq U p r hr n j (g z) z).symm.trans_le (hg z hz))
    refine ⟨u,hu,?_,fun z hz => (valueSq_eq U p r hr n (j+1) (u z) z).trans_le (hou z hz)⟩
    rw [pulled_chart]
    exact he

#print axioms all_centers
#print axioms rotate_energy
end ADMath.UnitaryResolution
