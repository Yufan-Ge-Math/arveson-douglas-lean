import ADMath.ExteriorCoordinates

/-! Actual component transformation of the glued form as the exterior
minor matrix of the complex differential, including the line transition. -/
noncomputable section
open Matrix Set
open scoped ComplexConjugate
namespace ADMath.ExteriorFrameChange
open ProjectiveCurvature ExteriorDolbeault DirectionalCochains GluedDolbeault AlternatingGram ExteriorCoordinates
open ProjectiveCochainSections ProjectiveCochainTower ProjectiveInvariance CompoundJacobian ProjectiveJacobianGram
variable {s q p : ℕ} {ι : Type*} [Fintype ι]

def antiAdd (f : Scalar s) (z : Z s) : Z s →+ ℂ where
  toFun := antiDir f z
  map_zero' := by simp [antiDir]
  map_add' v w := by simp [antiDir,smul_add,mul_add]; ring

theorem anti_real (f : Scalar s) (z v : Z s) (t : ℝ) :
    antiDir f z (t • v) = (t : ℂ)*antiDir f z v := by
  rw [antiDir,antiDir,smul_comm Complex.I t v]
  simp only [map_smul,Complex.real_smul,smul_eq_mul]
  ring

theorem anti_I (f : Scalar s) (z v : Z s) :
    antiDir f z (Complex.I • v) = -Complex.I*antiDir f z v := by
  simp only [antiDir,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]
  ring_nf; rw [Complex.I_sq]; ring

theorem anti_smul (f : Scalar s) (z v : Z s) (c : ℂ) :
    antiDir f z (c • v) = conj c*antiDir f z v := by
  have e : c • v = c.re • v + c.im • (Complex.I • v) := by
    rw [←Complex.coe_smul,←Complex.coe_smul,smul_smul,←add_smul,Complex.re_add_im]
  change antiAdd f z (c • v)=_
  rw [e,map_add]
  change antiDir f z (c.re • v) + antiDir f z (c.im • (Complex.I • v)) = _
  rw [anti_real,anti_real,anti_I]
  have h : conj c = (c.re:ℂ) - (c.im:ℂ)*Complex.I := by
    apply Complex.ext <;> simp
  rw [h]; ring

theorem anti_coordinates (f : Scalar s) (z v : Z s) :
    antiDir f z v = ∑ i, gradient f z i * conj (v i) := by
  have e : v=∑ i, v i • (Pi.single i 1 : Z s) := by
    ext i; simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  change antiAdd f z v = _
  conv_lhs => rw [e,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change antiDir f z (v i • _) = _
  rw [anti_smul,antiDir_basis,mul_comm]

theorem tested_components (ρ : ι → Scalar s) (p : ℕ) (u : List ι → Z s → Fin q → ℂ)
    (z : Z s) (W : Fin s → Z s) (K : Face s p) (m : Fin q) :
    tested ρ p u z W K.val m=∑ J : Face s p, pull p (fun i k => W k i) K J * glued ρ p u z J.val m := by
  have l : tested ρ p u z W K.val m =
      ∑ i, ρ i z * sumRows (fun k b => antiDir (ρ k) z (W b)) p (fun w => u (i::w) z) K.val m := by
    simp [tested,Cech.evaluate,multiply,sumRows,Finset.sum_apply]
  have r (J : Face s p) : glued ρ p u z J.val m =
      ∑ i, ρ i z * sumRows (fun k => gradient (ρ k) z) p (fun w => u (i::w) z) J.val m := by
    simp [glued,Cech.evaluate,rhoOp,sumRows,Finset.sum_apply,etaOp]; rfl
  simp only [l,r,anti_coordinates,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [transform_sum (fun k => gradient (ρ k) z) p (fun i k => W k i),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _
  ring

/-- Every increasing-subset component of the actual projective section,
transformed from fixed to centered coordinates, with the ordinary compound
Jacobian and scalar transition of each direct-sum twist. -/
theorem centered_components (k : Fin q → ℕ) (ρ : ι → ProjectiveMeasure.Base s → ℂ) (p : ℕ)
    (u : List ι → ProjectiveMeasure.Base s → Fin q → ℂ) (U V : Unitary s)
    (h : (0 : Z s)∈overlapSet U V) (K : Face s p) (m : Fin q)
    (diff : ∀ i, DifferentiableAt ℝ (cutIn ρ V i) (transitionMap U V 0)) :
    glued (cutIn ρ U) p (fun l => localize k U (u l)) 0 K.val m =
      (ProjectiveAtlas.numerator (U.trans V.symm) 0 0)^(k m) *
      ∑ J : Face s p, pull p (tangent U V) K J *
        glued (cutIn ρ V) p (fun l => localize k V (u l)) (transitionMap U V 0) J.val m := by
  have e := inFrame_change k ρ p u U V 0 h (fun i : Fin s => Pi.single i 1) diff
  rw [inFrame_basis] at e
  have em := congrArg (fun φ : Form s q => φ K.val m) e
  change _*tested _ _ _ _ _ K.val m = _ at em
  rw [tested_components] at em
  exact em.symm

#print axioms centered_components
#print axioms tested_components
end ADMath.ExteriorFrameChange
