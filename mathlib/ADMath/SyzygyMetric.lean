import ADMath.ResolutionEmbedding

/-! Naturality of the iterated syzygy-tensor embedding verifies that the
scaled resolution frames carry the claimed transverse norm at every stage. -/
noncomputable section
open MvPolynomial
namespace ADMath.SyzygyMetric
open TensorMetric ResolutionFamily ResolutionStep ResolutionEmbedding MovingTensorNorm
variable {d s D j : ℕ} {H : ℕ → ℕ}

theorem power_assemble {m : ℕ} (M : VMatrix d) (F : Fin m → Tensor d D) (c : Fin m → ℂ) :
    power M (assemble F c) = assemble (fun i => power M (F i)) c := by
  funext a
  simp only [power,assemble,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

private theorem linear_substitute (M : Matrix (Fin d) (Fin d) ℂ) {p : Poly d} (hp : p.IsHomogeneous 1) :
    linear (ResolutionScaling.substitute M p) = act M (linear p) := by
  funext i
  have h := congrFun (ResolutionTensors.tensor_substitute M hp) (fun _ => i)
  change linear _ i = _ at h
  apply h.trans
  simp only [power,TensorMetric.act]
  rw [sum_cons (D := 0)]
  simp only [Fin.prod_univ_one,Fin.cons_zero,Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro k _
  have eq : Fin.cons k (default : Word d 0) = fun _ : Fin 1 => k := by
    funext j
    have h0 : j = 0 := Fin.ext (by omega)
    subst j
    rfl
  rw [eq,mul_comm]
  rfl

private theorem substitute_cols (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r)
    (j k l) :
    ResolutionScaling.substitute (ResolutionScaling.scaleMatrix (ResolutionTensors.pole s) r)
       (ScaledFamily.pulled p r hr j k l) = ResolutionParameter.matrices p j k l :=
  (ScaledFamily.scaledChange s r hr).apply_symm_apply _

private theorem degree_cols (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r)
    (j k l) : (ScaledFamily.pulled p r hr j k l).IsHomogeneous (ResolutionCompact.deg D j) :=
  ResolutionScaling.substitute_degree _ (ResolutionCompact.data_degree p.val.2 j k l)

/-- Naturality of every syzygy stage under a polynomial linear substitution. -/
theorem embed_substitute (M : Matrix (Fin d) (Fin d) ℂ) (P B : Matrices d D H)
    (sub : ∀ j k l, ResolutionScaling.substitute M (P j k l) = B j k l)
    (deg : ∀ j k l, (P j k l).IsHomogeneous (ResolutionCompact.deg D j)) (j k) :
    power M (embed P j k) = embed B j k := by
  induction j with
  | zero =>
    change power M (TensorDerivative.tensor D (P 0 k (0:Fin 1))) = TensorDerivative.tensor D (B 0 k (0:Fin 1))
    have h := ResolutionTensors.tensor_substitute M (show (P 0 k (0:Fin 1)).IsHomogeneous D from deg ..)
    exact h.symm.trans (congrArg (TensorDerivative.tensor D) (sub ..))
  | succ j ih =>
    funext w
    rw [← Fin.cons_self_tail w]
    let i := w 0
    let a := Fin.tail w
    change power M (embed P (j+1) k) (Fin.cons i a) = embed B (j+1) k (Fin.cons i a)
    rw [ResolutionTensors.power_cons,embed_cons]
    have one (q : Fin d) :
        power M (fun b => embed P (j+1) k (Fin.cons q b)) =
          assemble (embed B j) (fun l => linear (P (j+1) k l) q) := by
      have eq : (fun b => embed P (j+1) k (Fin.cons q b)) = assemble (embed P j) (fun l => linear (P (j+1) k l) q) :=
        funext (fun b => embed_cons P j k q b)
      rw [eq,power_assemble]
      simp only [ih]
    have cf (l) : linear (B (j+1) k l) i = ∑ q, M i q * linear (P (j+1) k l) q := by
      rw [show B (j+1) k l = ResolutionScaling.substitute M (P (j+1) k l) from (sub ..).symm]
      exact congrFun (linear_substitute M (show (P (j+1) k l).IsHomogeneous 1 from deg (j+1) k l)) i
    simp_rw [one,cf]
    simp only [assemble,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]

/-- The transverse scaling carries the physical columns to the compact
orthonormal parameter at every stage. -/
theorem power_embed (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r) (j k) :
    power (transverse (ResolutionTensors.pole s) r) (embed (ScaledFamily.pulled p r hr) j k) =
      embed (ResolutionParameter.matrices p) j k :=
  embed_substitute (ResolutionScaling.scaleMatrix (ResolutionTensors.pole s) r) _ _
    (substitute_cols p r hr) (degree_cols p r hr) j k

theorem center (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r) (j : ℕ)
    (c : Fin (sizes (s+1) D H (j+1)) → ℂ) :
    energy (power (transverse (ResolutionTensors.pole s) r)
      (assemble (embed (ScaledFamily.pulled p r hr) j) c)) = energy c := by
  rw [power_assemble]
  simp only [power_embed]
  exact compact_isometry p j c

open SphereMoments SphereLift ProjectiveMeasure EuclideanDivision WienerBallDivision WienerHolomorphic

def slots (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => D+j

/-- The coefficient fiber of the actual j-th term. The augmented scalar
target is in fiber zero. Fiber j+1 is the entire degree-(D+j) tensor. -/
def fiber (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r) :
    (j : ℕ) → (Fin (sizes (s+1) D H j) → ℂ) → Vector s → ℝ
  | 0,c,_ => energy c
  | j+1,c,z => tensorEnergy r (assemble (embed (ScaledFamily.pulled p r hr) j) c)
      (hopf (affineUnit (r • z)))

def sectionSq (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r) (n j : ℕ)
    (c : Fin (sizes (s+1) D H j) → ℂ) (z : Vector s) :=
  ‖ProjectiveCurvature.lineMetric (n-slots D j) (r • z)‖ * fiber p r hr j c z

def factor (b : ℝ) (m : ℕ) := ((1+2*(2*b))^2)^m

theorem factor_one {b : ℝ} (hb : 0≤b) (m : ℕ) : 1≤factor b m := by
  apply one_le_pow₀
  nlinarith [sq_nonneg b]

theorem factor_mono {b : ℝ} (hb : 0≤b) {m n : ℕ} (h : m≤n) : factor b m ≤ factor b n :=
  pow_le_pow_right₀ (by nlinarith [sq_nonneg b]) h

theorem fibers_comparable (p : ResolutionParameter.Param (s+1) D H) {r L : ℝ}
    (hr : 0<r) (h1 : r≤1) (hL : 0≤L) (z : Vector s) (hz : ‖hilb z‖≤L)
    (j : ℕ) (c : Fin (sizes (s+1) D H j) → ℂ) :
    fiber p r hr j c z ≤ factor L (slots D j)*energy c ∧
    energy c ≤ factor L (slots D j)*fiber p r hr j c z := by
  cases j with
  | zero => simp [fiber,factor,slots]
  | succ j =>
    let v := affineUnit (r • z)
    have near : ‖(v:Space s)-MovingTensorNorm.pole s‖ ≤ (2*L)*r := by
      have H := affine_near (r • z)
      have hs : hilb (r • z) = r • hilb z := rfl
      rw [hs,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at H
      nlinarith only [H,mul_le_mul_of_nonneg_left hz hr.le]
    have unit : energy (fun i => (v:Space s) i) = 1 := by
      have h := congrArg (fun a : ℝ => a^2) (norm_unit v)
      simpa only [PiLp.norm_sq_eq_of_L2,energy,one_pow] using h
    have h := compare _ (ResolutionTensors.pole s) unit (ResolutionTensors.pole_unit s)
      hr h1 (mul_nonneg zero_le_two hL) near (assemble (embed (ScaledFamily.pulled p r hr) j) c)
    dsimp only at h
    rw [center] at h
    simpa only [fiber,tensorEnergy_hopf,atUnit,v,factor,slots] using h

theorem fiber_nonnegative (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r)
    (j : ℕ) (c : Fin (sizes (s+1) D H j) → ℂ) (z : Vector s) :
    0≤fiber p r hr j c z := by
  cases j with
  | zero =>
    change 0 ≤ ∑ i, ‖c i‖^2
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  | succ j =>
    rw [fiber,tensorEnergy_hopf]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem twisted_comparable (p : ResolutionParameter.Param (s+1) D H) {R b : ℝ}
    (hR : 0<R) (hb : 0≤b) {n : ℕ} (hn : 0<n) (hscale : R/Real.sqrt n≤1)
    {j : ℕ} (hj : j≤s+2) (z : Vector s) (hz : ‖hilb z‖≤b)
    (c : Fin (sizes (s+1) D H j) → ℂ) :
    let r := R/Real.sqrt n
    let hr : 0<r := div_pos hR (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    let F := factor b (D+s+1)
    sectionSq p r hr n j c z ≤ F*energy c ∧
      energy c ≤ F*Real.exp (R^2*b^2)*sectionSq p r hr n j c z := by
  let r := R/Real.sqrt n
  have hr : 0<r := div_pos hR (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have le : slots D j ≤ D+s+1 := by cases j <;> simp only [slots] <;> omega
  have f := factor_mono hb le
  have h := fibers_comparable p hr hscale hb z hz j c
  have L := MovingFrame.critical_line (R := R) hn (Nat.sub_le n (slots D j)) z hz
  have pos := fiber_nonnegative p r hr j c z
  have epos : 0≤energy c := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have Fpos := zero_le_one.trans (factor_one hb (D+s+1))
  refine ⟨?_,?_⟩
  · exact ((mul_le_mul_of_nonneg_right L.2 pos).trans_eq (one_mul _)).trans
      (h.1.trans (mul_le_mul_of_nonneg_right f epos))
  · have h1 : 1≤Real.exp (R^2*b^2)*‖ProjectiveCurvature.lineMetric (n-slots D j) (r • z)‖ := by
      have low := L.1
      rw [Real.exp_neg,inv_eq_one_div] at low
      have m := (div_le_iff₀ (Real.exp_pos _)).mp low
      rwa [mul_comm] at m
    calc
      _ ≤ factor b (D+s+1)*fiber p r hr j c z := h.2.trans (mul_le_mul_of_nonneg_right f pos)
      _ ≤ factor b (D+s+1)*(Real.exp (R^2*b^2)*‖ProjectiveCurvature.lineMetric (n-slots D j) (r • z)‖*fiber p r hr j c z) :=
        mul_le_mul_of_nonneg_left ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h1 pos)) Fpos
      _ = _ := by unfold sectionSq; ring

/-- Local weighted division through every stage of the actual original
resolution in centered coordinates, with both bundle metrics and one common
radius and constant for all ideals, high degrees and syzygy stages. -/
theorem uniform_local (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ {b R : ℝ}, 0<b → ∀ hR : 0<R,
      ∃ a K : ℝ, 0<a ∧ a<b ∧ 0≤K ∧
        ∀ I : Ideal (Poly (s+1)), GradedIdeal I → (∀ k, IdealLimits.hilbertValue I k = H k) →
        ∀ n : ℕ, D+s+1 ≤ n → ∀ hn : 0<n, R/Real.sqrt n ≤ 1 →
        let r := R/Real.sqrt n
        let hr : 0<r := div_pos hR (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
        ∃ p : ResolutionParameter.Param (s+1) D H, Resolves I D _ (ScaledFamily.pulled p r hr) ∧
          ∀ j ≤ s+1, ∀ (g : Chart s → Vec (sizes (s+1) D H j)) (M : ℝ), 0≤M →
            DifferentiableOn ℂ g (eball s b) →
            EuclideanDivision.Compatible (ScaledFamily.chartMatrix r (ScaledFamily.pulled p r hr)) b j g →
            (∀ z ∈ eball s b, sectionSq p r hr n j (g z) z ≤ M^2) →
            ∃ u : Chart s → Vec (sizes (s+1) D H (j+1)), DifferentiableOn ℂ u (eball s a) ∧
              (∀ z ∈ eball s a, action (ScaledFamily.chartMatrix r (ScaledFamily.pulled p r hr) j) z (u z) = g z) ∧
              ∀ z ∈ eball s a, sectionSq p r hr n (j+1) (u z) z ≤ K*M^2 := by
  obtain ⟨D,hD,all⟩ := ScaledFamily.uniform_scaled_resolution m H bound
  refine ⟨D,hD,?_⟩
  intro b R bpos Rpos
  obtain ⟨a,C,ha,hab,hC,per⟩ := all b bpos
  let F := factor b (D+s+1)
  let A := F*Real.exp (R^2*b^2)
  have fp : 0 ≤ F := zero_le_one.trans (factor_one bpos.le _)
  have ap : 0 ≤ A := mul_nonneg fp (Real.exp_pos _).le
  refine ⟨a,F*C^2*A,ha,hab,by positivity,?_⟩
  intro I hI hi n _ hn hs
  let r := R/Real.sqrt n
  have hr : 0<r := div_pos Rpos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  obtain ⟨p,_,_,res,_,_,uni⟩ := per I hI hi r hr
  refine ⟨p,res,?_⟩
  intro j hj g M hm hd compat hg
  have sM : 0≤Real.sqrt A*M := mul_nonneg (Real.sqrt_nonneg _) hm
  have inBound (z) (hz : z ∈ eball s b) : euclidean (g z) ≤ Real.sqrt A*M := by
    have hzb : ‖hilb z‖≤b := by rw [MovingFrame.hilb_norm]; exact le_of_lt hz
    have bnd := (twisted_comparable p Rpos bpos.le hn hs (by omega : j≤s+2) z hzb (g z)).2
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) sM).mp
    change (Real.sqrt (energy (g z)))^2 ≤ _
    rw [Real.sq_sqrt (show 0≤energy (g z) from Finset.sum_nonneg fun _ _ => sq_nonneg _),
      mul_pow,Real.sq_sqrt ap]
    exact bnd.trans (mul_le_mul_of_nonneg_left (hg z hz) ap)
  obtain ⟨u,hu,he,hb⟩ := uni j hj g (Real.sqrt A*M) sM hd inBound compat
  refine ⟨u,hu,he,?_⟩
  intro z hz
  have hzb : ‖hilb z‖≤b := by rw [MovingFrame.hilb_norm]; exact (show euclidean z < a from hz).le.trans hab.le
  have bnd := (twisted_comparable p Rpos bpos.le hn hs (by omega : j+1≤s+2) z hzb (u z)).1
  have us := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC sM)).mpr (hb z hz)
  change (Real.sqrt (energy (u z)))^2 ≤ _ at us
  rw [Real.sq_sqrt (show 0≤energy (u z) from Finset.sum_nonneg fun _ _ => sq_nonneg _)] at us
  calc
    _ ≤ F*(C*(Real.sqrt A*M))^2 := bnd.trans (mul_le_mul_of_nonneg_left us fp)
    _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt ap]; ring

#print axioms uniform_local
#print axioms power_embed
#print axioms center
end ADMath.SyzygyMetric
