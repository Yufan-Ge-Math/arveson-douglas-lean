import ADMath.CenteredFrames
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Measurability of the actual cutoff derivatives as their centered charts
move. Difference quotients use the explicit continuous bisecting frame. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.CenteredCutoffs
open CenteredFrames ProjectiveCochainSections ProjectiveCochainTower ProjectiveCutoffs
open ProjectiveChordal ProjectiveMeasure ProjectiveCurvature ExteriorDolbeault
variable {s : ℕ}

theorem measurable_direction {α : Type*} [MeasurableSpace α] (f : α → Z s → ℂ)
    (meas : ∀ v, Measurable (fun a => f a v)) (diff : ∀ a, DifferentiableAt ℝ (f a) 0) (v : Z s) :
    Measurable (fun a => fderiv ℝ (f a) 0 v) := by
  let g (a : α) (t : ℝ) := f a (t • v)
  have slope_meas (t : ℝ) : Measurable (fun a => slope (g a) 0 t) := by
    change Measurable (fun a => (t-0)⁻¹ • (f a (t • v) - f a ((0:ℝ) • v)))
    exact measurable_const.smul ((meas _).sub (meas _))
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℝ)) slope_meas (tendsto_pi_nhds.mpr ?_)
  intro a
  have hd : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  apply hasDerivAt_iff_tendsto_slope.mp
  exact ((diff a).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (zero_smul _ _).symm)

theorem continuous_actual {F : Finset (Base s)} {t : ℝ} (ht : 0<t)
    (cov : ∀ x : Base s, ∃ i∈F, dist x i<t) (i : F) : Continuous (actual F t i) := by
  have cc (p : Base s) : Continuous (cut p t) :=
    (model s).continuous.comp (continuous_const.smul (continuous_projector.sub continuous_const))
  exact Complex.continuous_ofReal.comp ((cc i.val).div (continuous_finset_sum _ fun p _ => cc p)
    (fun x => (zero_lt_one.trans_le (total_one ht cov x)).ne'))

theorem measurable_rho {F : Finset (Base s)} {t : ℝ} (ht : 0<t)
    (cov : ∀ x : Base s, ∃ i∈F, dist x i<t) (i : F) (w : Z s) :
    Measurable (fun z : Z s => cutIn (actual F t) (unitary z) i w) :=
  ((continuous_actual ht cov i).comp (continuous_point_at w)).measurable

theorem measurable_gradient {F : Finset (Base s)} {t : ℝ} (ht : 0<t)
    (cov : ∀ x : Base s, ∃ i∈F, dist x i<t) (i : F) (k : Fin s) :
    Measurable (fun z : Z s => gradient (cutIn (actual F t) (unitary z) i) 0 k) := by
  have each (v : Z s) := measurable_direction (fun z : Z s => cutIn (actual F t) (unitary z) i)
    (measurable_rho ht cov i) (fun z => (actual_smooth ht cov (unitary z) i).differentiable (by simp) 0) v
  exact measurable_const.mul ((each (Pi.single k 1)).add (measurable_const.mul (each (Pi.single k Complex.I))))

#print axioms measurable_gradient
end ADMath.CenteredCutoffs
