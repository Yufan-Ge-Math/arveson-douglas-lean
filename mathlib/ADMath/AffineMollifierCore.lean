import ADMath.WeakPolynomial
import ADMath.ChartFormsGreen

/-! Local regularization for constant first-order symbols, including a
continuous matrix of zeroth-order coefficients. Both Wirtinger signs use
one scalar kernel. The distribution equation is tested against translated
reflections of that kernel, without presupposing individual derivatives of
the coefficients. -/
noncomputable section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Convolution Topology
namespace ADMath.AffineMollifierCore
open ProjectiveCurvature ChartGreen ChartFormsGreen WeakDolbeault
variable {s a c : ℕ}

private theorem expand (b : Bool) (i : Fin s) (f : Scalar s) (x : Z s) :
    wirtinger b i f x = (2:ℂ)⁻¹ * (fderiv ℝ f x (Pi.single i 1) +
      (if b then Complex.I else -Complex.I) * fderiv ℝ f x (Pi.single i Complex.I)) := rfl

theorem regularize_deriv (b : Bool) {u κ : Scalar s} (hu : LocallyIntegrable u volume)
    (hκ : Smooth κ) (hc : HasCompactSupport κ) (i : Fin s) (z : Z s) :
    wirtinger b i (regularize u κ) z = ∫ y, u y * wirtinger b i κ (z-y) := by
  have it (v : Z s) : Integrable (fun y => u y * fderiv ℝ κ (z-y) v) :=
    (hc.fderiv_apply ℝ v).convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) hu
      ((hκ.continuous_fderiv (by simp)).clm_apply continuous_const) z
  simp only [expand,derivative_regularize hu hκ hc]
  let β : ℂ := if b then Complex.I else -Complex.I
  have eq (y : Z s) : u y * ((2:ℂ)⁻¹ * (fderiv ℝ κ (z-y) (Pi.single i 1) +
      β * fderiv ℝ κ (z-y) (Pi.single i Complex.I))) =
      (2:ℂ)⁻¹ * (u y * fderiv ℝ κ (z-y) (Pi.single i 1) +
      β * (u y * fderiv ℝ κ (z-y) (Pi.single i Complex.I))) := by ring
  change (2:ℂ)⁻¹ * ((∫ y, u y * fderiv ℝ κ (z-y) (Pi.single i 1)) +
    β * ∫ y, u y * fderiv ℝ κ (z-y) (Pi.single i Complex.I)) =
    ∫ y, u y * ((2:ℂ)⁻¹ * (fderiv ℝ κ (z-y) (Pi.single i 1) + β * fderiv ℝ κ (z-y) (Pi.single i Complex.I)))
  simp_rw [eq]
  rw [integral_const_mul, integral_add (it _) ((it _).const_mul _), integral_const_mul]

theorem reflected (b : Bool) {κ : Scalar s} (hκ : Smooth κ) (i : Fin s) (z y : Z s) :
    wirtinger b i (fun x => κ (z-x)) y = -wirtinger b i κ (z-y) := by
  have h := (hκ.differentiable (by simp) (z-y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (x := y) z).sub (hasFDerivAt_id y))
  have eq : fderiv ℝ (fun x => κ (z-x)) y =
      (fderiv ℝ κ (z-y)).comp (0 - ContinuousLinearMap.id ℝ _) := h.fderiv
  simp only [expand,eq]
  simp
  ring

def zeroOrder (B : Fin c → Fin a → Scalar s) (u : Section s a) (j : Fin c) (z : Z s) : ℂ :=
  ∑ m, B j m z * u m z

def differential (b : Bool) (L : Symbol s a c) (B : Fin c → Fin a → Scalar s)
    (u : Section s a) (j : Fin c) (z : Z s) : ℂ :=
  (∑ i, ∑ m, L i j m * wirtinger b i (u m) z) + zeroOrder B u j z

def Weak (b : Bool) (L : Symbol s a c) (B : Fin c → Fin a → Scalar s)
    (u : Section s a) (v : Section s c) : Prop :=
  (∀ m, LocallyIntegrable (u m) volume) ∧ (∀ j, LocallyIntegrable (v j) volume) ∧
    ∀ j (φ : Scalar s), Smooth φ → HasCompactSupport φ →
      (∑ i, ∑ m, L i j m * ∫ z, u m z * wirtinger b i φ z) =
        -(∫ z, v j z * φ z) + ∫ z, zeroOrder B u j z * φ z

/-- Exact commutator for a distributional solution, including the formal
adjoint sign. The same mollification applies to any two such equations. -/
theorem commutator {b : Bool} {L : Symbol s a c} {B : Fin c → Fin a → Scalar s}
    {u : Section s a} {v : Section s c} (h : Weak b L B u v)
    {κ : Scalar s} (hκ : Smooth κ) (hc : HasCompactSupport κ) (j : Fin c) (z : Z s) :
    differential b L B (fun m => regularize (u m) κ) j z =
      regularize (v j) κ z + zeroOrder B (fun m => regularize (u m) κ) j z -
        regularize (zeroOrder B u j) κ z := by
  have e := h.2.2 j (fun y => κ (z-y)) (hκ.comp (contDiff_const.sub contDiff_id))
    (hc.comp_homeomorph (Homeomorph.subLeft z))
  simp only [reflected b hκ,mul_neg,integral_neg,Finset.sum_neg_distrib] at e
  simp only [differential,regularize_deriv b (h.1 _) hκ hc]
  change -(∑ i, ∑ m, L i j m * ∫ y, u m y * wirtinger b i κ (z-y)) =
    -regularize (v j) κ z + regularize (zeroOrder B u j) κ z at e
  linear_combination -e

theorem ae_graph_convergence {b : Bool} {L : Symbol s a c} {B : Fin c → Fin a → Scalar s}
    {u : Section s a} {v : Section s c} (h : Weak b L B u v)
    (hBu : ∀ j, LocallyIntegrable (zeroOrder B u j) volume) :
    ∀ᵐ z, (∀ m, Tendsto (fun n => regularize (u m) (WeakPolynomial.kernel s n) z)
      atTop (𝓝 (u m z))) ∧ ∀ j, Tendsto (fun n => differential b L B
        (fun m => regularize (u m) (WeakPolynomial.kernel s n)) j z) atTop (𝓝 (v j z)) := by
  have hu := (ae_all_iff.mpr (fun m => WeakPolynomial.kernel_converges (h.1 m)))
  have hv := (ae_all_iff.mpr (fun j => WeakPolynomial.kernel_converges (h.2.1 j)))
  have hB := (ae_all_iff.mpr (fun j => WeakPolynomial.kernel_converges (hBu j)))
  filter_upwards [hu,hv,hB] with z hz htz hBz
  refine ⟨hz,fun j => ?_⟩
  simp_rw [commutator h (WeakPolynomial.kernel_smooth s _) (WeakPolynomial.kernel_compact s _)]
  have hm : Tendsto (fun n => zeroOrder B (fun m => regularize (u m) (WeakPolynomial.kernel s n)) j z)
      atTop (𝓝 (zeroOrder B u j z)) :=
    tendsto_finset_sum _ (fun m _ => tendsto_const_nhds.mul (hz m))
  simpa only [add_sub_cancel_right] using ((htz j).add hm).sub (hBz j)

end ADMath.AffineMollifierCore
