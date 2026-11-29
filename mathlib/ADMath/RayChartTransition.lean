import ADMath.RayHilbertHorizontal
import ADMath.ProjectiveTransitionGerm

/-! Composition of the actual projective chart Jacobians, their exterior
pullback matrices and homogeneous line factors on arbitrary overlaps. -/
noncomputable section
open Matrix Set Filter MeasureTheory
open scoped Topology ComplexConjugate ContDiff ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayChartTransition
open ProjectiveInvariance ProjectiveCochainSections ProjectiveCurvature AlternatingGram CompoundJacobian
open ProjectiveLineTransition SmoothExteriorPullback RayLocalFrames
variable {s : ℕ}

theorem pull_mul (p : ℕ) (A B : Matrix (Fin s) (Fin s) ℂ) :
    pull p (A*B)=pull p B*pull p A := by
  ext K J
  let X := A.submatrix (order J) id
  let Y := B.submatrix id (order K)
  have e := congrArg conj (sorted_binet X Y)
  have rhs : X*Y=(A*B).submatrix (order J) (order K) := by ext; rfl
  rw [rhs,map_sum] at e
  rw [Matrix.mul_apply]
  change conj ((A*B).submatrix (order J) (order K)).det=_
  rw [←e]
  apply Finset.sum_congr rfl
  intro L _
  rw [map_mul,mul_comm]
  rfl

theorem compose_point (W U V : Unitary s) {x : Z s} (hx : x∈overlapSet W U)
    (hy : transitionMap W U x ∈ overlapSet U V) :
    transitionMap W V x=transitionMap U V (transitionMap W U x) := by
  have e := (same_point U V hy).trans (same_point W U hx)
  have hv : x∈overlapSet W V := overlap_of_point ⟨_,e⟩
  have a := congrArg (inverseChart V) ((same_point W V hv).trans e.symm)
  simpa only [inverse_point] using a

theorem compose_jac (W U V : Unitary s) {x : Z s} (hx : x∈overlapSet W U)
    (hy : transitionMap W U x ∈ overlapSet U V) :
    jac (transitionMap W V) x = jac (transitionMap U V) (transitionMap W U x) * jac (transitionMap W U) x := by
  have T := transition_hol W U hx
  have S := transition_hol U V hy
  have near : transitionMap W V =ᶠ[𝓝 x] (transitionMap U V) ∘ (transitionMap W U) := by
    filter_upwards [(open_overlap W U).mem_nhds hx,T.continuousAt ((open_overlap U V).mem_nhds hy)] with y a b
    exact compose_point W U V a b
  ext i k
  simp only [jac,near.fderiv_eq,fderiv_comp x S T,ContinuousLinearMap.comp_apply,Matrix.mul_apply]
  let v := fderiv ℂ (transitionMap W U) x (Pi.single k 1)
  let L := fderiv ℂ (transitionMap U V) (transitionMap W U x)
  have ex : v=∑ j : Fin s, v j • Pi.single j (1:ℂ) := by
    ext j; simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  change L v i=∑ j,L (Pi.single j 1) i * v j
  conv_lhs => rw [ex,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem compose_factor (k : ℕ) (W U V : Unitary s) {x : Z s} (hx : x∈overlapSet W U) :
    factor k (W.trans V.symm) x =
      factor k (W.trans U.symm) x * factor k (U.trans V.symm) (transitionMap W U x) := by
  have eq : (W.trans U.symm).trans (U.trans V.symm) = W.trans V.symm := by
    ext v i
    change V.symm (U (U.symm (W v))) i=_
    rw [U.apply_symm_apply]
    rfl
  exact eq ▸ cocycle (k:=k) (W.trans U.symm) (U.trans V.symm) x hx

#print axioms compose_jac
#print axioms pull_mul
end ADMath.RayChartTransition
