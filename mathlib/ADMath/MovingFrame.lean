import ADMath.MovingTensorNorm
import ADMath.ScaledFamily
import ADMath.ProjectiveCurvature
import ADMath.BallLocalisation

/-! Norms in the orthonormal compact resolution parameters, the symmetric
tensor of the corresponding polynomial, and the transverse scaling. -/
noncomputable section
open MvPolynomial
open scoped InnerProductSpace ComplexConjugate ADMath.CompletedQuotient
namespace ADMath.MovingFrame
open MovingTensorNorm TensorMetric ResolutionCompact ResolutionFamily
variable {s d D j : ℕ} {H : ℕ → ℕ}

theorem orthogonal_energy {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {k : ℕ} (v : Fin k → F) (hv : Orthonormal ℂ v) (c : Fin k → ℂ) :
    ‖∑ i, c i • v i‖^2 = energy c := by
  have h := hv.inner_sum c c Finset.univ
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ]
  have hr := congrArg Complex.re h
  simpa only [Complex.re_sum,mul_comm (conj _) _,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,energy] using hr

def combination (B : Fin d → Poly s) (c : Fin d → ℂ) : Poly s := ∑ i, C (c i)*B i

theorem energy_tensor (p : IdealLimits.degreeSpace d D) :
    energy (TensorDerivative.tensor D p.val) = ‖p‖^2 := by
  rw [energy,TensorDerivative.tensor_energy p.property,PolynomialBlocks.fischerSq_eq p.property,
    mul_div_cancel_right₀ _ (by positivity : (D.factorial:ℝ) ≠ 0)]
  rw [← CompletedQuotient.norm_poly]
  rfl

/-- Evaluation of an arbitrary coefficient vector in the columns of one
resolution matrix, in the DA norm on each homogeneous row-polynomial. -/
theorem rows_energy (p : ResolutionParameter.Param d D H) (j : ℕ)
    (c : Fin (sizes d D H (j+1)) → ℂ) :
    (∑ l, energy (TensorDerivative.tensor (deg D j)
      (combination (fun k => ResolutionParameter.matrices p j k l) c))) = energy c := by
  let w := ∑ k, c k • CompactFrames.col p.val.2 j k
  have eqn (l) : (w l).val = combination (fun k => ResolutionParameter.matrices p j k l) c := by
    have h := congrFun (map_sum toRows (fun k => c k • CompactFrames.col p.val.2 j k) Finset.univ) l
    change toRows (∑ k, c k • CompactFrames.col p.val.2 j k) l = _
    simpa only [ResolutionParameter.matrices,data,combination,map_smul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_C_mul] using h
  simp_rw [←eqn,energy_tensor]
  rw [←PiLp.norm_sq_eq_of_L2]
  exact orthogonal_energy _ (ResolutionParameter.orthonormal_columns p j) c

/-- The homogeneous polynomial represented by the bottom column frame
of the actual, pulled-back resolution. -/
def original (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r)
    (c : Fin (sizes (s+1) D H 1) → ℂ) : Poly (s+1) :=
  combination (fun k => ScaledFamily.pulled p r hr 0 k (0 : Fin 1)) c

theorem original_homogeneous (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r)
    (c : Fin (sizes (s+1) D H 1) → ℂ) : (original p r hr c).IsHomogeneous D := by
  apply IsHomogeneous.sum
  intro i _
  rw [←smul_eq_C_mul]
  apply (homogeneousSubmodule _ _ D).smul_mem
  exact ResolutionScaling.substitute_degree _ (data_degree p.val.2 0 i (0 : Fin 1))

theorem original_substitute (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r)
    (c : Fin (sizes (s+1) D H 1) → ℂ) :
    ScaledFamily.scaledChange s r hr (original p r hr c) =
      combination (fun k => ResolutionParameter.matrices p 0 k (0 : Fin 1)) c := by
  simp only [original,combination,map_sum,map_mul,ScaledFamily.pulled,ResolutionScaling.row,
    AlgEquiv.apply_symm_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [show ScaledFamily.scaledChange s r hr (C (c i)) = C (c i) from
    (ScaledFamily.scaledChange s r hr).commutes (c i)]

/-- At the center, the norm of the actual pulled-back bottom polynomial
tensor, in its transverse metric, is exactly the Euclidean coefficient norm. -/
theorem center_energy (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r)
    (c : Fin (sizes (s+1) D H 1) → ℂ) :
    energy (power (transverse (ResolutionTensors.pole s) r)
      (TensorDerivative.tensor D (original p r hr c))) = energy c := by
  have h := ResolutionTensors.tensor_substitute (ResolutionScaling.scaleMatrix (ResolutionTensors.pole s) r)
    (original_homogeneous p r hr c)
  change TensorDerivative.tensor D (ScaledFamily.scaledChange s r hr (original p r hr c)) = _ at h
  rw [original_substitute] at h
  change energy (power (ResolutionScaling.scaleMatrix (ResolutionTensors.pole s) r) _) = _
  rw [←h]
  have hh := rows_energy p 0 c
  change (∑ x : Fin 1, energy (TensorDerivative.tensor D (combination (fun k => ResolutionParameter.matrices p 0 k x) c))) = _ at hh
  simpa using hh

open SphereMoments SphereLift ProjectiveMeasure

def chart_energy (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r)
    (c : Fin (sizes (s+1) D H 1) → ℂ) (z : Vector s) :=
  tensorEnergy r (TensorDerivative.tensor D (original p r hr c)) (hopf (affineUnit (r • z)))

theorem normalized_chart (p : ResolutionParameter.Param (s+1) D H) {r L : ℝ}
    (hr : 0<r) (h1 : r≤1) (hL : 0≤L) (z : Vector s) (hz : ‖hilb z‖≤L)
    (c : Fin (sizes (s+1) D H 1) → ℂ) :
    let K := ((1+2*(2*L))^2)^D
    chart_energy p r hr c z ≤ K*energy c ∧ energy c ≤ K*chart_energy p r hr c z := by
  let v := affineUnit (r • z)
  have near : ‖(v:Space s)-MovingTensorNorm.pole s‖ ≤ (2*L)*r := by
    have H := affine_near (r • z)
    have hs : hilb (r • z) = r • hilb z := rfl
    rw [hs,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at H
    nlinarith only [H,mul_le_mul_of_nonneg_left hz hr.le]
  have unit : energy (fun i => (v:Space s) i) = 1 := by
    have h := congrArg (fun a : ℝ => a^2) (norm_unit v)
    simpa only [PiLp.norm_sq_eq_of_L2,energy,one_pow] using h
  let t := TensorDerivative.tensor D (original p r hr c)
  have he := compare _ (ResolutionTensors.pole s) unit (ResolutionTensors.pole_unit s)
    hr h1 (mul_nonneg zero_le_two hL) near t
  dsimp only at he ⊢
  rw [show energy (power (transverse (ResolutionTensors.pole s) r) t) = energy c from center_energy p r hr c] at he
  simpa only [chart_energy,tensorEnergy_hopf,atUnit,v,t] using he

theorem line_norm (r : ℝ) (k : ℕ) (z : Vector s) :
    ‖ProjectiveCurvature.lineMetric k (r • z)‖ = ((1+r^2*‖hilb z‖^2)^k)⁻¹ := by
  have h (i : Fin s) : (r • z) i * conj ((r • z) i) = ((r^2*‖z i‖^2 : ℝ) : ℂ) := by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs]
  have den : ProjectiveCurvature.fsDen (r • z) = ((1+r^2*‖hilb z‖^2:ℝ):ℂ) := by
    simp only [ProjectiveCurvature.fsDen,h,PiLp.norm_sq_eq_of_L2,Finset.mul_sum,Complex.ofReal_add,
      Complex.ofReal_one,Complex.ofReal_sum]
    rfl
  simp only [ProjectiveCurvature.lineMetric,den,norm_inv,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (1+r^2*‖hilb z‖^2))]

/-- Bounds for the actual squared Hermitian metric on O(k) in the scaled frame. -/
theorem critical_line {R L : ℝ} {n k : ℕ} (hn : 0 < n) (hk : k≤n)
    (z : Vector s) (hz : ‖hilb z‖≤L) :
    let r := R/Real.sqrt n
    Real.exp (-(R^2*L^2)) ≤ ‖ProjectiveCurvature.lineMetric k (r • z)‖ ∧
      ‖ProjectiveCurvature.lineMetric k (r • z)‖ ≤ 1 := by
  dsimp only
  rw [line_norm]
  let r := R/Real.sqrt n
  let t := r^2*‖hilb z‖^2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have cancel : (n:ℝ)*r^2 = R^2 := by
    dsimp [r]; rw [div_pow,Real.sq_sqrt hpos.le]; field_simp
  have logbound : (1+t)^k ≤ Real.exp (R^2*L^2) := by
    calc
      _ ≤ (Real.exp t)^k := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp t]) _
      _ = Real.exp (k*t) := (Real.exp_nat_mul ..).symm
      _ ≤ Real.exp (n*t) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) ht)
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [show (n:ℝ)*t=R^2*‖hilb z‖^2 by dsimp [t]; rw [←mul_assoc,cancel]]
        exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hz)).mpr hz)
          (sq_nonneg R)
  rw [Real.exp_neg]
  exact ⟨(inv_le_inv₀ (Real.exp_pos _) (pow_pos (by linarith : 0<1+t) _)).mpr logbound,
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : 1≤1+t))⟩

open EuclideanDivision WienerBallDivision WienerHolomorphic

theorem hilb_norm (z : Vector s) : ‖hilb z‖ = euclidean z := by
  have h : ‖hilb z‖^2 = ∑ i, ‖z i‖^2 := PiLp.norm_sq_eq_of_L2 _ _
  rw [euclidean,←h,Real.sqrt_sq (norm_nonneg _)]

/-- The norm includes the O(k) line factor of the bottom coefficients. -/
def sectionSq (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r) (k : ℕ)
    (c : Fin (sizes (s+1) D H 1) → ℂ) (z : Vector s) : ℝ :=
  ‖ProjectiveCurvature.lineMetric k (r • z)‖ * chart_energy p r hr c z

/-- On the standard scaled chart, a compatible bottom input admits a
holomorphic lift in the actual pulled-back generator frame. Both sides
of the estimate carry the prescribed line-bundle and transverse norms. -/
theorem bottom_local_lift (p : ResolutionParameter.Param (s+1) D H)
    {R a b C M : ℝ} (hR : 0<R) (ha : 0<a) (hab : a<b) (hC : 0≤C) (hM : 0≤M)
    {n : ℕ} (hn : 0<n) (hscale : R/Real.sqrt n≤1)
    (uniform : EuclideanDivision.Uniform (fun j => AffineFamily.matrix j p) (s+1) b a C)
    (g : Chart s → WienerBallDivision.Vec (sizes (s+1) D H 0))
    (hd : DifferentiableOn ℂ g (eball s b))
    (compatible : EuclideanDivision.Compatible (fun j => AffineFamily.matrix j p) b 0 g)
    (bounded : ∀ z ∈ eball s b,
      ‖ProjectiveCurvature.lineMetric n ((R/Real.sqrt n) • z)‖ * (euclidean (g z))^2 ≤ M^2) :
    let r := R/Real.sqrt n
    let hr : 0<r := div_pos hR (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    ∃ u : Chart s → WienerBallDivision.Vec (sizes (s+1) D H 1), DifferentiableOn ℂ u (eball s a) ∧
      (∀ z ∈ eball s a, action (ScaledFamily.chartMatrix r (ScaledFamily.pulled p r hr) 0) z (u z) = g z) ∧
      ∀ z ∈ eball s a, sectionSq p r hr (n-D) (u z) z ≤
        ((1+2*(2*b))^2)^D * C^2 * Real.exp (R^2*b^2) * M^2 := by
  let r := R/Real.sqrt n
  have hr : 0<r := div_pos hR (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  let A := Real.exp (R^2*b^2)
  have hA : 0<A := Real.exp_pos _
  have hS : 0≤Real.sqrt A*M := mul_nonneg (Real.sqrt_nonneg _) hM
  have bound (z : Chart s) (hz : z ∈ eball s b) : euclidean (g z) ≤ Real.sqrt A*M := by
    have hz' : ‖hilb z‖ ≤ b := by rw [hilb_norm]; exact le_of_lt hz
    have hl := (critical_line (R := R) hn le_rfl z hz').1
    rw [Real.exp_neg] at hl
    have bnd := (mul_le_mul_of_nonneg_right hl (sq_nonneg (euclidean (g z)))).trans (bounded z hz)
    have eq : A⁻¹ * (euclidean (g z))^2 ≤ M^2 := bnd
    have e := (div_le_iff₀ hA).mp (by rwa [div_eq_inv_mul] : euclidean (g z)^2/A ≤ M^2)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) hS).mp
    rw [mul_pow,Real.sq_sqrt hA.le,mul_comm]
    exact e
  obtain ⟨u,hu,hEq,hB⟩ := uniform 0 (by omega) g (Real.sqrt A*M) hS hd bound compatible
  refine ⟨u,hu,?_,?_⟩
  · intro z hz
    rw [ScaledFamily.chartMatrix_eq]
    exact hEq z hz
  · intro z hz
    have hzb : ‖hilb z‖ ≤ b := by rw [hilb_norm]; exact (show euclidean z < a from hz).le.trans hab.le
    have hh := (normalized_chart p hr hscale (ha.trans hab).le z hzb (u z)).1
    
    have L := (critical_line (R := R) hn (Nat.sub_le n D) z hzb).2
    have pos : 0≤chart_energy p r hr (u z) z := by
      rw [chart_energy,tensorEnergy_hopf]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    have Q := (mul_le_mul_of_nonneg_right L pos).trans_eq (one_mul _)
    have ub := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hC hS)).mpr (hB z hz)
    change (Real.sqrt (energy (u z)))^2 ≤ _ at ub
    rw [Real.sq_sqrt (show 0 ≤ energy (u z) from Finset.sum_nonneg fun i _ => sq_nonneg _)] at ub
    calc
      _ ≤ _ := Q.trans hh
      _ ≤ ((1+2*(2*b))^2)^D * (C*(Real.sqrt A*M))^2 :=
        mul_le_mul_of_nonneg_left ub (pow_nonneg (sq_nonneg _) _)
      _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt hA.le]; dsimp [A]; ring

/-- Uniform weighted bottom division in the actual scaled resolution of
every ideal with the specified Hilbert function, on the standard centered
affine chart. The radius and squared norm constant are independent of the
ideal, homogeneous degree, compatible input and choice of a prior lift. -/
theorem uniform_bottom (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ {b R : ℝ}, 0<b → ∀ hR : 0<R,
      ∃ a K : ℝ, 0<a ∧ a<b ∧ 0≤K ∧
        ∀ I : Ideal (Poly (s+1)), GradedIdeal I → (∀ j, IdealLimits.hilbertValue I j = H j) →
        ∀ n : ℕ, ∀ hn : 0<n, R/Real.sqrt n ≤ 1 →
        let r := R/Real.sqrt n
        let hr : 0<r := div_pos hR (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
        ∃ p : ResolutionParameter.Param (s+1) D H, Resolves I D _ (ScaledFamily.pulled p r hr) ∧
          ∀ (g : Chart s → Vec (sizes (s+1) D H 0)) (M : ℝ), 0≤M →
            DifferentiableOn ℂ g (eball s b) →
            EuclideanDivision.Compatible (ScaledFamily.chartMatrix r (ScaledFamily.pulled p r hr)) b 0 g →
            (∀ z ∈ eball s b, ‖ProjectiveCurvature.lineMetric n (r • z)‖*(euclidean (g z))^2 ≤ M^2) →
            ∃ u : Chart s → Vec (sizes (s+1) D H 1), DifferentiableOn ℂ u (eball s a) ∧
              (∀ z ∈ eball s a, action (ScaledFamily.chartMatrix r (ScaledFamily.pulled p r hr) 0) z (u z) = g z) ∧
              ∀ z ∈ eball s a, sectionSq p r hr (n-D) (u z) z ≤ K*M^2 := by
  obtain ⟨D,hD,all⟩ := ScaledFamily.uniform_scaled_resolution m H bound
  refine ⟨D,hD,?_⟩
  intro b R bpos Rpos
  obtain ⟨a,C,ha,hab,hC,per⟩ := all b bpos
  refine ⟨a,((1+2*(2*b))^2)^D*C^2*Real.exp (R^2*b^2),ha,hab,by positivity,?_⟩
  intro I hI hi n hn hs
  let r := R/Real.sqrt n
  have hr : 0<r := div_pos Rpos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  obtain ⟨p,_,_,res,_,_,uni⟩ := per I hI hi r hr
  refine ⟨p,res,?_⟩
  intro g M hm hd compat hg
  rw [ScaledFamily.chartMatrix_eq] at uni compat
  exact bottom_local_lift p Rpos ha hab hC hm hn hs uni g hd compat hg

#print axioms uniform_bottom
#print axioms bottom_local_lift
#print axioms center_energy
#print axioms normalized_chart
#print axioms critical_line
end ADMath.MovingFrame
