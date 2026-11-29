import ADMath.Perturbation
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace ADMath
open ArvesonDouglas.Perturbation

/-- Functional-analytic part of weighted series division. M is the space
satisfying formal membership, Z is the coordinate space of remainders
outside the initial monomial cones. The bounded linear maps act on one
fixed Banach space of coefficients. The conclusion constructs both a
lift and a continuous projection onto the closed range. -/
theorem split_remainder {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (M Z : Submodule ℂ X) (B : Y →L[ℂ] X) (L : X →L[ℂ] Y) (P E : X →L[ℂ] X)
    (small : ‖E‖ ≤ (1:ℝ)/2)
    (decomp : ∀ x : X, x + E x = B (L x) + P x)
    (range_in : ∀ y, B y ∈ M) (remainder_in : ∀ x, P x ∈ Z)
    (disj : Disjoint M Z) :
    ∃ S : X →L[ℂ] Y, (∀ f ∈ M, B (S f) = f) ∧
      (∀ f : X, ‖S f‖ ≤ (2 * ‖L‖) * ‖f‖) ∧
      (∀ f : X, B (S (B (S f))) = B (S f)) ∧ IsClosed (M : Set X) := by
  let idE := ContinuousLinearEquiv.refl ℂ X
  let D : X →L[ℂ] X := ContinuousLinearMap.id ℂ X + E
  have herr : error idE D = -E := by
    ext x
    change x - (x + E x) = -E x
    abel
  have hsmall : ‖error idE D‖ < 1 := by rw [herr, norm_neg]; linarith
  let e := nearbyEquiv idE D hsmall
  let g : X →L[ℂ] X := e.symm
  have inv (x : X) : D (g x) = x := by
    rw [← nearbyEquiv_apply idE D hsmall]
    exact e.apply_symm_apply x
  let S := L.comp g
  have right (f : X) (hf : f ∈ M) : B (S f) = f := by
    have h : f = B (L (g f)) + P (g f) := by
      calc
        f = D (g f) := (inv f).symm
        _ = B (L (g f)) + P (g f) := decomp _
    have hz : P (g f) = f - B (L (g f)) :=
      eq_sub_of_add_eq ((add_comm _ _).trans h.symm)
    have memM : P (g f) ∈ M := hz ▸ M.sub_mem hf (range_in _)
    have zero : P (g f) = 0 := (Submodule.disjoint_def.mp disj) _ memM (remainder_in _)
    simpa only [zero, add_zero] using h.symm
  refine ⟨S, right, ?_, fun f => right _ (range_in _), ?_⟩
  · intro f
    have h : g f + E (g f) = f := inv f
    have hsub : g f = f - E (g f) := eq_sub_of_add_eq h
    have htri : ‖g f‖ ≤ ‖f‖ + ‖E (g f)‖ := by
      calc
        ‖g f‖ = ‖f - E (g f)‖ := congrArg (fun x : X => ‖x‖) hsub
        _ ≤ _ := norm_sub_le _ _
    have hg : ‖g f‖ ≤ 2 * ‖f‖ := by
      linarith only [htri, E.le_opNorm (g f), mul_le_mul_of_nonneg_right small (norm_nonneg (g f))]
    calc
      ‖S f‖ ≤ ‖L‖ * ‖g f‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (2 * ‖f‖) := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
      _ = (2 * ‖L‖) * ‖f‖ := by ring
  · have hset : (M : Set X) = {x : X | B (S x) = x} := by
      ext x
      exact ⟨right x, fun h => h ▸ range_in (S x)⟩
    rw [hset]
    exact isClosed_eq (B.continuous.comp S.continuous) continuous_id

#print axioms split_remainder
end ADMath
