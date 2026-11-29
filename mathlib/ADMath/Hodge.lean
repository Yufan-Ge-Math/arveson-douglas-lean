import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic.Linarith

/-!
# Lifting cycles of a bounded Hilbert complex

A lower energy estimate gives a sharp bounded right inverse on the
closed cycle space. This proof constructs the inverse from the orthogonal
projection onto the closed range of the restricted adjoint.
-/

noncomputable section
open scoped InnerProduct
namespace ADMath.Hodge

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- An adjoint bounded below has a bounded left inverse on its range,
which extends to the ambient space by orthogonal projection. Its adjoint
is a right inverse of the original map, with the same norm estimate. -/
theorem rightInverse_of_adjoint_bound (a : E →L[ℂ] V) {c : ℝ} (hc : 0 ≤ c)
    (lower : ∀ x, ‖x‖ ≤ c * ‖(a†) x‖) :
    ∃ S : V →L[ℂ] E, a.comp S = ContinuousLinearMap.id ℂ V ∧ ‖S‖ ≤ c := by
  let t := a†
  have anti : AntilipschitzWith ⟨c, hc⟩ t := t.antilipschitz_of_bound lower
  have closed := anti.isClosed_range t.uniformContinuous
  let Y := LinearMap.range t.toLinearMap
  letI : CompleteSpace Y := closed.completeSpace_coe
  let equiv : V ≃L[ℂ] Y := t.equivRange anti.injective closed
  let L : E →L[ℂ] V := (equiv.symm : Y →L[ℂ] V).comp Y.orthogonalProjection
  have left : L.comp t = ContinuousLinearMap.id ℂ V := by
    ext x
    change equiv.symm (Y.orthogonalProjection ((equiv x : Y) : E)) = x
    rw [Y.orthogonalProjection_mem_subspace_eq_self, equiv.symm_apply_apply]
  have boundY (y : Y) : ‖equiv.symm y‖ ≤ c * ‖y‖ := by
    have apply_symm : t (equiv.symm y) = (y : E) :=
      congrArg Subtype.val (equiv.apply_symm_apply y)
    simpa only [← apply_symm, Submodule.coe_norm] using lower (equiv.symm y)
  have bound : ‖L‖ ≤ c := by
    apply ContinuousLinearMap.opNorm_le_bound _ hc
    intro x
    apply (boundY (Y.orthogonalProjection x)).trans
    apply mul_le_mul_of_nonneg_left _ hc
    exact (Y.orthogonalProjection.le_opNorm x).trans
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right Y.orthogonalProjection_norm_le (norm_nonneg x))
  use L†
  constructor
  · have hadj := congrArg ContinuousLinearMap.adjoint left
    simpa only [t, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_id] using hadj
  · simpa only [ContinuousLinearMap.adjoint.norm_map] using bound

/-- In a bounded Hilbert complex, a degreewise Hodge spectral gap
provides a single continuous linear lifting operator on all cycles. -/
theorem cycle_right_inverse (A : E →L[ℂ] V) (B : V →L[ℂ] W)
    (complex : ∀ w, B (A w) = 0) {lambda : ℝ} (positive : 0 < lambda)
    (gap : ∀ x, lambda * ‖x‖^2 ≤ ‖(A†) x‖^2 + ‖B x‖^2) :
    ∃ S : LinearMap.ker B.toLinearMap →L[ℂ] E,
      (∀ v, A (S v) = (v : V)) ∧ ‖S‖ ≤ 1 / Real.sqrt lambda := by
  let Z := LinearMap.ker B.toLinearMap
  letI : CompleteSpace Z := (ContinuousLinearMap.isClosed_ker B).completeSpace_coe
  let a : E →L[ℂ] Z := A.codRestrict Z complex
  have ha : (A†).comp Z.subtypeL = a† := by
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    exact A.adjoint_inner_left y (x : V)
  have hs : 0 < Real.sqrt lambda := Real.sqrt_pos.2 positive
  have lower (x : Z) : ‖x‖ ≤ (1 / Real.sqrt lambda) * ‖(a†) x‖ := by
    have closed : B (x : V) = 0 := x.property
    have h := gap (x : V)
    rw [closed, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    have hsq : Real.sqrt lambda * ‖(x : V)‖ ≤ ‖(A†) (x : V)‖ := by
      apply (sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg _)) (norm_nonneg _)).mp
      simpa only [mul_pow, Real.sq_sqrt positive.le] using h
    rw [← ha]
    change ‖(x : V)‖ ≤ 1 / Real.sqrt lambda * ‖(A†) (x : V)‖
    rwa [div_mul_eq_mul_div₀, one_mul, le_div_iff₀ hs, mul_comm]
  obtain ⟨S, right, bound⟩ := rightInverse_of_adjoint_bound a (by positivity) lower
  refine ⟨S, ?_, bound⟩
  intro v
  exact congrArg (fun T : Z →L[ℂ] Z => (T v : V)) right

theorem lift_cycle (A : E →L[ℂ] V) (B : V →L[ℂ] W)
    (complex : ∀ w, B (A w) = 0) {lambda : ℝ} (positive : 0 < lambda)
    (gap : ∀ x, lambda * ‖x‖^2 ≤ ‖(A†) x‖^2 + ‖B x‖^2) (v : V) (cycle : B v = 0) :
    ∃ w, A w = v ∧ ‖w‖ ≤ (1 / Real.sqrt lambda) * ‖v‖ := by
  obtain ⟨S, right, bound⟩ := cycle_right_inverse A B complex positive gap
  let z : LinearMap.ker B.toLinearMap := ⟨v, cycle⟩
  exact ⟨S z, right z, (S.le_opNorm z).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))⟩

end ADMath.Hodge
