import ADMath.ProjectiveChartVolume
import ADMath.ProjectiveAtlas
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The standard chart and its almost-everywhere inverse on projective probability space. -/
noncomputable section
open MeasureTheory Set
open scoped ADMath.ProjectiveMeasure ENNReal
namespace ADMath.ProjectiveChartTransport
open SphereLift ProjectiveMeasure HopfCoordinates ProjectiveAtlas ProjectiveChartVolume

def chartMeasure (s : ℕ) : Measure (Fin s → ℂ) :=
  volume.withDensity (fun z => ENNReal.ofReal (weight z))

theorem coords_preserving (s : ℕ) :
    MeasurePreserving (@coords s) (projectiveVolume s) (chartMeasure s) :=
  ⟨measurable_coords s, map_coords s⟩

theorem affine_coords_ae (s : ℕ) :
    (affine ∘ coords) =ᵐ[projectiveVolume s] id := by
  have h : ∀ᵐ p ∂projectiveVolume s, p ∈ domain s := by
    rw [ae_iff]
    exact hyperplane_null s
  filter_upwards [h] with p hp
  exact affine_coords hp

theorem affine_preserving (s : ℕ) :
    MeasurePreserving (@affine s) (chartMeasure s) (projectiveVolume s) := by
  refine ⟨continuous_affine.measurable, ?_⟩
  rw [← (coords_preserving s).map_eq, Measure.map_map continuous_affine.measurable (measurable_coords s),
    Measure.map_congr (affine_coords_ae s), Measure.map_id]

/-- Scalar L² of the Hopf measure, in the standard Fubini–Study chart. -/
def l2Chart (s : ℕ) : Lp ℂ 2 (projectiveVolume s) ≃ₗᵢ[ℂ] Lp ℂ 2 (chartMeasure s) := by
  let T := Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℂ) ℂ affine (affine_preserving s)
  apply LinearIsometryEquiv.ofSurjective T
  intro g
  let f := Lp.compMeasurePreserving coords (coords_preserving s) g
  refine ⟨f, ?_⟩
  apply Lp.ext
  have h₁ := Lp.coeFn_compMeasurePreserving f (affine_preserving s)
  have h₂ := (affine_preserving s).quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving g (coords_preserving s))
  filter_upwards [h₁, h₂] with z h₁z h₂z
  exact h₁z.trans (h₂z.trans (congrArg g (coords_affine z)))

#print axioms affine_preserving
#print axioms l2Chart
end ADMath.ProjectiveChartTransport
