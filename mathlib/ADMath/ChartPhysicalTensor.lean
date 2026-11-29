import ADMath.RayPrecorrection
import ADMath.ProjectiveHilbertGauge

/-! The rectangular coefficient matrix used by the projective Hilbert gauge
in an arbitrary fixed unitary chart is computed from the original resolution
columns, with the inverse center normalization cancelled exactly. -/
noncomputable section
open Matrix Set
open scoped ComplexConjugate ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.ChartPhysicalTensor
open ProjectiveCurvature ProjectiveHilbertGauge ChartMetricGreen ProjectiveMeasure ProjectiveInvariance
open SphereMoments SphereLift MovingTensorNorm TensorMetric ProjectiveChordal
open ProjectiveCochainSections ResolutionEmbedding RayResolution
variable {s t q : ℕ}

def word (s t : ℕ) : Index s t ≃ Word (s+1) t :=
  (Equiv.refl (Fin t)).arrowCongr (_root_.finSuccEquiv s).symm

def scale (r : ℝ) : Slot s → ℂ
  | none => 1
  | some _ => r

def preframe (r : ℝ) (E : Fin q → Tensor (s+1) t) : Frame s t q :=
  fun a i => (∏ j, scale r (a j)) * E i (word s t a)

def physicalFrame (M : Model s) (U : Unitary s) (j : ℕ) : Frame s (M.D+j) (M.rank (j+1)) :=
  preframe M.r (fun i => power (UnitaryResolution.coeffMatrix U) (embed M.B j i))

theorem aff_eq (z : Z s) (a : Slot s) :
    aff z a = conj (affineVec z ((_root_.finSuccEquiv s).symm a)) := by
  cases a with
  | none => simp [aff,affineVec,hilb]
  | some i => simp [aff,affineVec,hilb]

theorem den_norm (z : Z s) : den 1 z=‖affineVec z‖^2 := by
  rw [norm_affine_sq,PiLp.norm_sq_eq_of_L2,den]
  simp only [one_pow,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (z i).re^2+(z i).im^2=‖z i‖^2
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring

theorem transverse_eq (r : ℝ) (z : Z s) (a b : Slot s) :
    ProjectiveCurvature.transverse r z a b =
      TensorMetric.transverse (fun i => (affineUnit z : Space s) i) r
        ((_root_.finSuccEquiv s).symm a) ((_root_.finSuccEquiv s).symm b) := by
  have en : (‖affineVec z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (affine_ne z))
  have value (i : Fin (s+1)) : (affineUnit z : Space s) i =
      (‖affineVec z‖:ℂ)⁻¹ * affineVec z i := by
    change (‖affineVec z‖⁻¹ : ℝ) • affineVec z i = _
    simp [Complex.real_smul]
  simp only [ProjectiveCurvature.transverse,ProjectiveCurvature.projector,TensorMetric.transverse,
    Equiv.apply_eq_iff_eq,den_norm,aff_eq,value,map_mul,map_inv₀,Complex.conj_ofReal,starRingEnd_self_apply,
    Complex.ofReal_pow]
  split_ifs <;> field_simp <;> ring

theorem columns {r : ℝ} (hr : 0<r) (E : Fin q → Tensor (s+1) t) (z : Z s) (a : Index s t) (i : Fin q) :
    physicalColumns r (preframe r E) z a i =
      power (TensorMetric.transverse (fun h => (affineUnit z : Space s) h) r) (E i) (word s t a) := by
  rw [physicalColumns_apply,TensorMetric.power,←(word s t).sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  have cancel (k : Fin t) : (match b k with | none => (1:ℂ) | some _ => (r:ℂ)⁻¹)*scale r (b k) = 1 := by
    cases h : b k with
    | none => simp [scale]
    | some u => simp [scale,hr.ne']
  simp only [preframe,Finset.prod_mul_distrib]
  rw [←mul_assoc,mul_assoc (∏ k, ProjectiveCurvature.transverse r z (a k) (b k)),←Finset.prod_mul_distrib]
  simp only [cancel,Finset.prod_const_one,mul_one,transverse_eq]
  have one : (∏ x, ((match b x with | none => (1:ℂ) | some _ => (r:ℂ)⁻¹) * scale r (b x)))=1 :=
    Finset.prod_eq_one (fun x _ => cancel x)
  convert_to ((∏ k, TensorMetric.transverse (fun h => (affineUnit z : Space s) h) r
    ((word s t) a k) ((word s t) b k)) *
    (∏ x, ((match b x with | none => (1:ℂ) | some _ => (r:ℂ)⁻¹) * scale r (b x)))) *
      E i (word s t b) = E i (word s t b) * _
  rw [one,mul_one,mul_comm]

theorem physical_norm (M : Model s) (U : Unitary s) (j : ℕ) (z : Z s) (c : Fin (M.rank (j+1)) → ℂ) :
    ∑ a, ‖(physicalColumns M.r (physicalFrame M U j) z).mulVec c a‖^2 =
      tensorEnergy M.r (assemble (embed M.B j) c) (point U z) := by
  change _ = tensorEnergy M.r _ (hopf (rotate U (affineUnit z)))
  rw [tensorEnergy_hopf,←UnitaryResolution.rotate_energy,SyzygyMetric.power_assemble]
  change _ = ∑ w, ‖power _ (assemble _ c) w‖^2
  rw [SyzygyMetric.power_assemble,←(word s (M.D+j)).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  change (∑ i, physicalColumns M.r (physicalFrame M U j) z a i*c i) = _
  simp only [physicalFrame,columns M.positive,assemble]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm .. 

theorem mix_columns (r : ℝ) (F : Frame s t q) (z : Z s) (v : Fin q → ℂ) (a : Index s t) :
    (physicalColumns r F z).mulVec v a = ∑ b, (∏ l, (ProjectiveCurvature.transverse r z (a l) (b l) *
      (match b l with | none => (1:ℂ) | some _ => (r:ℂ)⁻¹))) * (Matrix.of F).mulVec v b := by
  simp only [Matrix.mulVec,dotProduct,physicalColumns_apply,Finset.sum_mul,Finset.mul_sum,Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_congr rfl (fun i _ => mul_assoc ..)

theorem frame_injective (M : Model s) (U : Unitary s) (j : ℕ) (hj : j≤s+1) :
    Function.Injective ((Matrix.of (physicalFrame M U j)).mulVec) := by
  intro c d eq
  apply sub_eq_zero.mp
  apply M.physical_injective j hj (point U 0)
  rw [map_zero,←norm_eq_zero]
  apply (sq_eq_zero_iff).mp
  rw [ProjectiveGluingEstimate.physicalMap_sq,←physical_norm M U j]
  have h : (Matrix.of (physicalFrame M U j)).mulVec (c-d)=0 := by rw [Matrix.mulVec_sub,eq,sub_self]
  apply Finset.sum_eq_zero
  intro a _
  rw [mix_columns,h]; simp

theorem orthonormal_coordinates (F : Frame s t q) (hi : Function.Injective ((Matrix.of F).mulVec)) :
    ∃ (P : Frame s t q) (A : (Fin q → ℂ) ≃ₗ[ℂ] (Fin q → ℂ)), IsOrthonormalFrame P ∧
      ∀ v, (Matrix.of F).mulVec v=(Matrix.of P).mulVec (A v) := by
  let R := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Index s t => ℂ)
  let S := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin q => ℂ)
  let T := R.symm.toLinearEquiv.toLinearMap.comp (Matrix.mulVecLin (Matrix.of F))
  have hinj : Function.Injective T := R.symm.injective.comp hi
  let e := LinearEquiv.ofInjective T hinj
  have rk : Module.finrank ℂ (LinearMap.range T) = q := by
    rw [←e.finrank_eq]; simp
  let b := (stdOrthonormalBasis ℂ (LinearMap.range T)).reindex (finCongr rk)
  let P := fun (a : Index s t) (i : Fin q) => ((b i).val) a
  let A := e.trans (b.repr.toLinearEquiv.trans S.toLinearEquiv)
  refine ⟨P,A,?_,?_⟩
  · intro i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    change (∑ a, (b j).val a * (starRingEnd ℂ) ((b i).val a)) = _ at h
    simpa only [P,mul_comm] using h
  · intro v; funext a
    let pr := PiLp.proj (p:=2) (𝕜:=ℂ) (β:=fun _ : Index s t => ℂ) a
    have h := congrArg (fun y : LinearMap.range T => pr y.val) (b.sum_repr (e v))
    simp only [Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul,smul_eq_mul] at h
    change (∑ i, b.repr (e v) i * (b i).val a) = (Matrix.of F).mulVec v a at h
    change (Matrix.of F).mulVec v a = ∑ i, (b i).val a * b.repr (e v) i
    simpa only [mul_comm] using h.symm

/-- In each fixed affine chart the physical metric is precisely the
orthonormal Gram used by the Hilbert realization after one constant change
of coefficient basis, independent of the chart variable. -/
theorem presentation (M : Model s) (U : Unitary s) (j : ℕ) (hj : j≤s+1) :
    ∃ (P : Frame s (M.D+j) (M.rank (j+1)))
      (A : (Fin (M.rank (j+1)) → ℂ) ≃ₗ[ℂ] (Fin (M.rank (j+1)) → ℂ)),
      IsOrthonormalFrame P ∧ ∀ (z : Z s) (c : Fin (M.rank (j+1)) → ℂ),
      ∑ a, ‖(physicalColumns M.r P z).mulVec (A c) a‖^2 =
        tensorEnergy M.r (assemble (embed M.B j) c) (point U z) := by
  obtain ⟨P,A,orth,eq⟩ := orthonormal_coordinates _ (frame_injective M U j hj)
  refine ⟨P,A,orth,?_⟩
  intro z c
  rw [←physical_norm M U j z c]
  apply Finset.sum_congr rfl
  intro a _
  rw [mix_columns,mix_columns,eq]

#print axioms presentation
#print axioms columns
#print axioms physical_norm
end ADMath.ChartPhysicalTensor
