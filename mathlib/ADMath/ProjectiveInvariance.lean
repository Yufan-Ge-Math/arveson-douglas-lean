import ADMath.ProjectiveMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Unitary invariance of the normalized spherical and projective measures. -/
noncomputable section
open Set Metric MeasureTheory
open scoped Pointwise ADMath.ProjectiveMeasure
namespace ADMath.ProjectiveInvariance
open SphereMoments SphereLift ProjectiveMeasure

variable {s : ℕ}
local instance (s : ℕ) : MeasurableSpace (Space s) := borel (Space s)
local instance (s : ℕ) : BorelSpace (Space s) := ⟨rfl⟩

abbrev Unitary (s : ℕ) := Space s ≃ₗᵢ[ℂ] Space s

def realUnitary (U : Unitary s) : Space s ≃ₗᵢ[ℝ] Space s :=
  { U.toLinearEquiv.restrictScalars ℝ with norm_map' := U.norm_map }

/-- Restriction of an ambient unitary to the unit sphere. -/
def rotate (U : Unitary s) (x : Surface s) : Surface s :=
  ⟨U x,by simpa only [mem_sphere,dist_zero_right,U.norm_map] using norm_unit x⟩

theorem continuous_rotate (U : Unitary s) : Continuous (rotate U) :=
  (U.continuous.comp continuous_subtype_val).subtype_mk _

theorem cone_preimage (U : Unitary s) (A : Set (Surface s)) :
    Ioo (0:ℝ) 1 • (Subtype.val '' (rotate U ⁻¹' A)) =
    U ⁻¹' (Ioo (0:ℝ) 1 • (Subtype.val '' A)) := by
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨r,hr,_,⟨rotate U y,hy,rfl⟩,?_⟩
    exact ((realUnitary U).map_smul r (y:Space s)).symm
  · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,he⟩
    refine ⟨r,hr,_,⟨rotate U.symm y,?_,rfl⟩,?_⟩
    · have h : rotate U (rotate U.symm y) = y := Subtype.ext (U.apply_symm_apply _)
      change rotate U (rotate U.symm y) ∈ A
      rwa [h]
    · apply U.injective
      rw [← he]
      change realUnitary U (r • (U.symm y)) = r • (y:Space s)
      rw [map_smul]
      exact congrArg (r • ·) (U.apply_symm_apply _)

theorem rotate_preserves_surface (U : Unitary s) :
    MeasurePreserving (rotate U) (surface s) (surface s) := by
  refine ⟨(continuous_rotate U).measurable,?_⟩
  ext A hA
  rw [Measure.map_apply (continuous_rotate U).measurable hA, surface,
    Measure.toSphere_apply' _ ((continuous_rotate U).measurable hA),Measure.toSphere_apply' _ hA,
    cone_preimage]
  congr 1
  let V := realUnitary U
  have H := V.toHomeomorph.measurableEmbedding.map_apply (volume : Measure (Space s))
    (Ioo (0:ℝ) 1 • (Subtype.val '' A))
  change ((volume : Measure (Space s)).map V) _ = volume (V ⁻¹' _) at H
  rw [V.measurePreserving.map_eq] at H
  exact H.symm

theorem rotate_preserves_probability (U : Unitary s) :
    MeasurePreserving (rotate U) (probability s) (probability s) := by
  refine ⟨(continuous_rotate U).measurable,?_⟩
  rw [probability,Measure.map_smul,(rotate_preserves_surface U).map_eq]

def rotateBase (U : Unitary s) : Base s → Base s :=
  Projectivization.map U.toLinearEquiv.toLinearMap U.injective

theorem rotate_hopf (U : Unitary s) (x : Surface s) : rotateBase U (hopf x) = hopf (rotate U x) := rfl

theorem continuous_rotateBase (U : Unitary s) : Continuous (rotateBase U) :=
  continuous_coinduced_dom.2 ((continuous_hopf s).comp (continuous_rotate U))

theorem rotate_preserves_projectiveVolume (U : Unitary s) :
    MeasurePreserving (rotateBase U) (projectiveVolume s) (projectiveVolume s) := by
  refine ⟨(continuous_rotateBase U).measurable,?_⟩
  rw [projectiveVolume,Measure.map_map (continuous_rotateBase U).measurable (continuous_hopf s).measurable]
  change (probability s).map (hopf ∘ rotate U) = (probability s).map hopf
  rw [← Measure.map_map (continuous_hopf s).measurable (continuous_rotate U).measurable,
    (rotate_preserves_probability U).map_eq]

#print axioms rotate_preserves_surface
#print axioms rotate_preserves_projectiveVolume
end ADMath.ProjectiveInvariance
