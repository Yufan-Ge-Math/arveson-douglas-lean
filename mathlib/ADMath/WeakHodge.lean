import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-!
# Weak right inverses for unbounded Hilbert-space operators

The test operator is a linear map defined on an arbitrary subspace; it
need not be continuous for the ambient Hilbert norm. A lower norm bound
makes the functional on its range bounded. Hahn–Banach and Riesz
representation then give a weak solution with the specified norm bound.
-/

noncomputable section
namespace ADMath.WeakHodge
variable {Z E : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- The weak identity on the test subspace is valid even before one
assumes density for identification with the Hilbert-space adjoint. -/
theorem weak_solution (D : Submodule ℂ Z) (T : D →ₗ[ℂ] E) {c : ℝ}
    (hc : 0 ≤ c) (lower : ∀ x : D, ‖x‖ ≤ c * ‖T x‖) (v : Z) :
    ∃ w : E, ‖w‖ ≤ c * ‖v‖ ∧ ∀ x : D, ⟪w, T x⟫ = ⟪v, (x : Z)⟫ := by
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply norm_le_zero_iff.mp
    simpa only [show T x = 0 from hx, norm_zero, mul_zero] using lower x
  let e := LinearEquiv.ofInjective T hinj
  let f : LinearMap.range T →ₗ[ℂ] ℂ :=
    ((innerSL ℂ v).toLinearMap.comp D.subtype).comp e.symm.toLinearMap
  have bound (y : LinearMap.range T) : ‖f y‖ ≤ (c * ‖v‖) * ‖y‖ := by
    have he : T (e.symm y) = (y : E) := congrArg Subtype.val (e.apply_symm_apply y)
    have hy := lower (e.symm y)
    rw [he] at hy
    calc
      ‖f y‖ ≤ ‖v‖ * ‖(e.symm y : Z)‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (c * ‖y‖) := mul_le_mul_of_nonneg_left hy (norm_nonneg v)
      _ = (c * ‖v‖) * ‖y‖ := by ring
  let F := f.mkContinuous (c * ‖v‖) bound
  obtain ⟨g, extension_eq, sameNorm⟩ := exists_extension_norm_eq (LinearMap.range T) F
  let w := (InnerProductSpace.toDual ℂ E).symm g
  refine ⟨w, ?_, ?_⟩
  · calc
      ‖w‖ = ‖g‖ := (InnerProductSpace.toDual ℂ E).symm.norm_map g
      _ = ‖F‖ := sameNorm
      _ ≤ c * ‖v‖ := f.mkContinuous_norm_le (mul_nonneg hc (norm_nonneg v)) bound
  · intro x
    change ⟪(InnerProductSpace.toDual ℂ E).symm g, T x⟫ = _
    rw [InnerProductSpace.toDual_symm_apply]
    calc
      g (T x) = F (e x) := extension_eq (e x)
      _ = ⟪v, (x : Z)⟫ := by
        change ⟪v, (e.symm (e x) : Z)⟫ = _
        rw [e.symm_apply_apply]

/-- If the operator has dense domain, the weak solution belongs to the
actual adjoint domain and its graph-adjoint image equals the datum. -/
theorem adjoint_surjective [CompleteSpace Z] (T : Z →ₗ.[ℂ] E)
    (dense : Dense (T.domain : Set Z)) {c : ℝ} (hc : 0 ≤ c)
    (lower : ∀ x : T.domain, ‖x‖ ≤ c * ‖T x‖) (v : Z) :
    ∃ w : T.adjoint.domain, T.adjoint w = v ∧ ‖(w : E)‖ ≤ c * ‖v‖ := by
  obtain ⟨w, bound, pairing⟩ := weak_solution T.domain T.toFun hc lower v
  have pairSymm (x : T.domain) : ⟪v, (x : Z)⟫ = ⟪w, T x⟫ := (pairing x).symm
  have mem := LinearPMap.mem_adjoint_domain_of_exists (T := T) w ⟨v, pairSymm⟩
  exact ⟨⟨w, mem⟩, LinearPMap.adjoint_apply_eq dense _ pairSymm, bound⟩

end ADMath.WeakHodge
