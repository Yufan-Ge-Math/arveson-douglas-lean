import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
import Mathlib.Analysis.NormedSpace.OperatorNorm.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# Estimates for a perturbed differential

In the split-complex argument one needs two estimates on complementary
spaces. A restriction that is bounded below stays bounded below under
an operator-norm perturbation. A perturbation of a linear isomorphism
has a uniformly bounded inverse if its error, measured in the
coordinates of the preceding isomorphism, has norm at most one half.
-/

namespace ArvesonDouglas.Perturbation

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The pointwise form applies to any subset of the domain, including
the kernel of a chosen coordinate projection. -/
theorem lowerBoundAt (a b : E →L[𝕜] F) {c : ℝ} (x : E)
    (ha : c * ‖x‖ ≤ ‖a x‖) :
    (c - ‖b - a‖) * ‖x‖ ≤ ‖b x‖ := by
  have h := norm_sub_norm_le (a x) (b x)
  rw [norm_sub_rev (a x) (b x)] at h
  have he := (b - a).le_opNorm x
  rw [ContinuousLinearMap.sub_apply] at he
  rw [sub_mul]
  linarith only [ha, h, he]

/-- The lower bound deteriorates by at most the norm of the perturbation. -/
theorem lowerBound (a b : E →L[𝕜] F) {c : ℝ}
    (ha : ∀ x, c * ‖x‖ ≤ ‖a x‖) (x : E) :
    (c - ‖b - a‖) * ‖x‖ ≤ ‖b x‖ :=
  lowerBoundAt a b x (ha x)

/-- Transport the error to an endomorphism of the reference domain. -/
noncomputable def error (a : E ≃L[𝕜] F) (b : E →L[𝕜] F) : E →L[𝕜] E :=
  (a.symm : F →L[𝕜] E).comp ((a : E →L[𝕜] F) - b)

theorem norm_error_le (a : E ≃L[𝕜] F) (b : E →L[𝕜] F) :
    ‖error a b‖ ≤ ‖(a.symm : F →L[𝕜] E)‖ * ‖(a : E →L[𝕜] F) - b‖ :=
  ContinuousLinearMap.opNorm_comp_le _ _

variable [CompleteSpace E]

/-- The Neumann-series unit of the normalized difference gives an isomorphism
whose forward map is the perturbed differential. -/
noncomputable def nearbyEquiv (a : E ≃L[𝕜] F) (b : E →L[𝕜] F)
    (small : ‖error a b‖ < 1) : E ≃L[𝕜] F :=
  (ContinuousLinearEquiv.ofUnit (Units.oneSub (error a b) small)).trans a

theorem nearbyEquiv_apply (a : E ≃L[𝕜] F) (b : E →L[𝕜] F)
    (small : ‖error a b‖ < 1) (x : E) : nearbyEquiv a b small x = b x := by
  change a (x - a.symm (a x - b x)) = b x
  rw [map_sub, a.apply_symm_apply, sub_sub_cancel]

omit [CompleteSpace E] in
theorem uniform_inverse_estimate (a : E ≃L[𝕜] F) (b : E →L[𝕜] F)
    (half : ‖error a b‖ ≤ (1 : ℝ) / 2) (x : E) :
    ‖x‖ ≤ 2 * (‖(a.symm : F →L[𝕜] E)‖ * ‖b x‖) := by
  have decomp : error a b x + a.symm (b x) = x := by
    change a.symm (a x - b x) + a.symm (b x) = x
    rw [map_sub, sub_add_cancel, a.symm_apply_apply]
  have ht := norm_add_le (error a b x) (a.symm (b x))
  rw [decomp] at ht
  have errBound := (error a b).le_opNorm x
  have halfBound := mul_le_mul_of_nonneg_right half (norm_nonneg x)
  have invBound : ‖a.symm (b x)‖ ≤ ‖(a.symm : F →L[𝕜] E)‖ * ‖b x‖ :=
    (a.symm : F →L[𝕜] E).le_opNorm (b x)
  linarith only [ht, errBound, halfBound, invBound]

/-- The same constant works for every b in this neighborhood of a. Its
inverse is a continuous linear map, including on a Banach space of
infinite dimension. -/
theorem uniform_inverse (a : E ≃L[𝕜] F) (b : E →L[𝕜] F)
    (small : ‖(a.symm : F →L[𝕜] E)‖ * ‖(a : E →L[𝕜] F) - b‖ ≤ (1 : ℝ) / 2) :
    ∃ g : F →L[𝕜] E, (∀ x, g (b x) = x) ∧ (∀ y, b (g y) = y) ∧
      ∀ y, ‖g y‖ ≤ 2 * (‖(a.symm : F →L[𝕜] E)‖ * ‖y‖) := by
  have half := (norm_error_le a b).trans small
  have one : ‖error a b‖ < 1 := by linarith only [half]
  let e := nearbyEquiv a b one
  have he (x : E) : e x = b x := nearbyEquiv_apply a b one x
  refine ⟨(e.symm : F →L[𝕜] E), ?_, ?_, ?_⟩
  · intro x
    change e.symm (b x) = x
    rw [← he, e.symm_apply_apply]
  · intro y
    change b (e.symm y) = y
    rw [← he, e.apply_symm_apply]
  · intro y
    have hy : b (e.symm y) = y := (he (e.symm y)).symm.trans (e.apply_symm_apply y)
    simpa only [hy] using uniform_inverse_estimate a b half (e.symm y)

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- One step of the split-complex perturbation. The bounded map π is the
projection onto the *old* cycle coordinates. The composite πb is close
to the old isomorphism a. The restriction of the new differential d to
ker π is bounded below in the form given by lower. The conclusions give
a bounded lift of every d-cycle under b, and a bounded lift on the image
of d. Neither conclusion presupposes that the perturbed complex is exact. -/
theorem split_complex_lifting (a : E ≃L[𝕜] F) (π : X →L[𝕜] F)
    (b : E →L[𝕜] X) (d : X →L[𝕜] W) (complex : ∀ u, d (b u) = 0)
    (small : ‖(a.symm : F →L[𝕜] E)‖ * ‖(a : E →L[𝕜] F) - π.comp b‖ ≤ (1 : ℝ) / 2)
    (C : ℝ) (lower : ∀ x : X, π x = 0 → ‖x‖ ≤ C * ‖d x‖) :
    (∀ x : X, d x = 0 → ∃ u, b u = x ∧
      ‖u‖ ≤ 2 * (‖(a.symm : F →L[𝕜] E)‖ * (‖π‖ * ‖x‖))) ∧
    (∀ x : X, ∃ y, d y = d x ∧ ‖y‖ ≤ C * ‖d x‖) := by
  obtain ⟨g, _, right, bounded⟩ := uniform_inverse a (π.comp b) small
  have proj (x : X) : π (x - b (g (π x))) = 0 := by
    rw [map_sub]
    change π x - (π.comp b) (g (π x)) = 0
    rw [right, sub_self]
  have residual_image (x : X) : d (x - b (g (π x))) = d x := by
    rw [map_sub, complex, sub_zero]
  constructor
  · intro x cycle
    have h := lower _ (proj x)
    rw [residual_image, cycle, norm_zero, mul_zero] at h
    have residual_zero : x - b (g (π x)) = 0 := norm_le_zero_iff.mp h
    refine ⟨g (π x), (sub_eq_zero.mp residual_zero).symm, ?_⟩
    exact (bounded (π x)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (π.le_opNorm x) (norm_nonneg _)) zero_le_two)
  · intro x
    refine ⟨x - b (g (π x)), residual_image x, ?_⟩
    simpa only [residual_image] using lower _ (proj x)

/-- Input version in terms of the old differential d₀. The old lower
bound c on ker π and an error at most c/2 give the uniform output
constant 2/c. -/
theorem split_complex_lifting_of_norm (a : E ≃L[𝕜] F) (π : X →L[𝕜] F)
    (b : E →L[𝕜] X) (d₀ d : X →L[𝕜] W) (complex : ∀ u, d (b u) = 0)
    (small : ‖(a.symm : F →L[𝕜] E)‖ * ‖(a : E →L[𝕜] F) - π.comp b‖ ≤ (1 : ℝ) / 2)
    {c : ℝ} (hc : 0 < c) (old : ∀ x : X, π x = 0 → c * ‖x‖ ≤ ‖d₀ x‖)
    (close : ‖d - d₀‖ ≤ c / 2) :
    (∀ x : X, d x = 0 → ∃ u, b u = x ∧
      ‖u‖ ≤ 2 * (‖(a.symm : F →L[𝕜] E)‖ * (‖π‖ * ‖x‖))) ∧
    (∀ x : X, ∃ y, d y = d x ∧ ‖y‖ ≤ (2 / c) * ‖d x‖) := by
  apply split_complex_lifting a π b d complex small
  intro x hx
  have perturbed := lowerBoundAt d₀ d x (old x hx)
  have compare := mul_le_mul_of_nonneg_right close (norm_nonneg x)
  rw [div_mul_eq_mul_div₀, le_div_iff₀ hc]
  nlinarith only [perturbed, compare]

end ArvesonDouglas.Perturbation
