import ADMath.ConeSections
import ADMath.ChartGreen
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Distributional Wirtinger equations on affine coordinates. A weak
solution may be multiplied by smooth holomorphic matrix coefficients, and
convolution with a smooth compact kernel gives the classical equation. -/
noncomputable section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Convolution Topology
namespace ADMath.WeakDolbeault
open ProjectiveCurvature ChartGreen
variable {s : ℕ}

private theorem expand (i : Fin s) (f : Scalar s) (x : Z s) :
    wirtinger true i f x = (2:ℂ)⁻¹ * (fderiv ℝ f x (Pi.single i 1) +
      Complex.I * fderiv ℝ f x (Pi.single i Complex.I)) := rfl

/-- Complex bilinear distribution pairing in Lebesgue coordinates. -/
def HasWeak (i : Fin s) (u v : Scalar s) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable v volume ∧
  ∀ φ : Scalar s, Smooth φ → HasCompactSupport φ →
    (∫ z, u z * wirtinger true i φ z) = -(∫ z, v z * φ z)

def Closed (u : Scalar s) : Prop :=
  LocallyIntegrable u volume ∧ ∀ i (φ : Scalar s), Smooth φ → HasCompactSupport φ →
    (∫ z, u z * wirtinger true i φ z) = 0

theorem closed_iff {u : Scalar s} : Closed u ↔
    LocallyIntegrable u volume ∧ ∀ i, HasWeak i u 0 := by
  constructor
  · rintro ⟨hu,h⟩
    refine ⟨hu,fun i => ⟨hu,locallyIntegrable_zero,fun φ hφ hc => ?_⟩⟩
    simpa using h i φ hφ hc
  · rintro ⟨hu,h⟩
    exact ⟨hu,fun i φ hφ hc => by simpa using (h i).2.2 φ hφ hc⟩

def regularize (u κ : Scalar s) (z : Z s) : ℂ :=
  (u ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] κ) z

theorem diff_regularize {u κ : Scalar s} (hu : LocallyIntegrable u volume)
    (hκ : Smooth κ) (hc : HasCompactSupport κ) :
    Smooth (regularize u κ) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hu hκ

theorem derivative_regularize {u κ : Scalar s} (hu : LocallyIntegrable u volume)
    (hκ : Smooth κ) (hc : HasCompactSupport κ) (z v : Z s) :
    fderiv ℝ (regularize u κ) z v =
       ∫ y, u y * fderiv ℝ κ (z-y) v := by
  have h := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hu
    (hκ.of_le (by simp) : ContDiff ℝ 1 κ) z
  exact (congrArg (fun l : Z s →L[ℝ] ℂ => l v) h.fderiv).trans
    (convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℂ) hu (hc.fderiv ℝ)
      (hκ.continuous_fderiv (by simp)) z v)

theorem wirtinger_regularize {u κ : Scalar s} (hu : LocallyIntegrable u volume)
    (hκ : Smooth κ) (hc : HasCompactSupport κ) (i : Fin s) (z : Z s) :
    wirtinger true i (regularize u κ) z =
       ∫ y, u y * wirtinger true i κ (z-y) := by
  have it (v : Z s) : Integrable (fun y => u y * fderiv ℝ κ (z-y) v) :=
    (hc.fderiv_apply ℝ v).convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) hu
      ((hκ.continuous_fderiv (by simp)).clm_apply continuous_const) z
  simp only [expand,derivative_regularize hu hκ hc]
  have eq (y : Z s) : u y * ((2:ℂ)⁻¹ * (fderiv ℝ κ (z-y) (Pi.single i 1) +
      Complex.I * fderiv ℝ κ (z-y) (Pi.single i Complex.I))) =
      (2:ℂ)⁻¹ * (u y * fderiv ℝ κ (z-y) (Pi.single i 1) +
      Complex.I * (u y * fderiv ℝ κ (z-y) (Pi.single i Complex.I))) := by ring
  simp_rw [eq]
  rw [integral_const_mul, integral_add (it _) ((it _).const_mul _), integral_const_mul]

theorem reflected_wirtinger {κ : Scalar s} (hκ : Smooth κ) (i : Fin s) (z y : Z s) :
    wirtinger true i (fun a => κ (z-a)) y = -wirtinger true i κ (z-y) := by
  have h := (hκ.differentiable (by simp) (z-y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (x := y) z).sub (hasFDerivAt_id y))
  have eq : fderiv ℝ (fun a => κ (z-a)) y =
      (fderiv ℝ κ (z-y)).comp (0 - ContinuousLinearMap.id ℝ _) := h.fderiv
  simp only [expand,eq]
  simp
  ring

theorem regularize_holomorphic {u κ : Scalar s} (h : Closed u) (hκ : Smooth κ)
    (hc : HasCompactSupport κ) : Differentiable ℂ (regularize u κ) := by
  apply ConeSections.holomorphic_of_closed ((diff_regularize h.1 hκ hc).differentiable (by simp))
  intro z i
  have htest := h.2 i (fun y => κ (z-y)) (hκ.comp (contDiff_const.sub contDiff_id))
    (hc.comp_homeomorph (Homeomorph.subLeft z))
  simp_rw [reflected_wirtinger hκ,mul_neg,integral_neg,neg_eq_zero] at htest
  exact (wirtinger_regularize h.1 hκ hc i z).trans htest

#print axioms regularize_holomorphic
end ADMath.WeakDolbeault
