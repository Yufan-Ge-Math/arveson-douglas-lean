import ADMath.RayCochainTower

/-! Centered unitary frames on the affine chart of full projective volume.
Reflection in the bisecting complex line gives a continuous choice of the
matrix at every affine point, including the origin. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.CenteredFrames
open SphereMoments SphereLift ProjectiveMeasure ProjectiveInvariance MovingTensorNorm
open ProjectiveAtlas ProjectiveChordal ProjectiveCochainSections ProjectiveCurvature
variable {s : ℕ}

def axis (z : Z s) : Space s := pole s + affineUnit z

def unitary (z : Z s) : Unitary s := (ℂ ∙ axis z).reflection

theorem affine_real (z : Z s) : (affineUnit z : Space s) 0 = (‖affineVec z‖⁻¹ : ℝ) := by
  change ((‖affineVec z‖⁻¹ : ℝ) • (1:ℂ)) = _
  simp [Complex.real_smul]

theorem axis_ne (z : Z s) : axis z ≠ 0 := by
  intro h
  have e := congrArg (fun w : Space s => (w 0).re) h
  change ((pole s) 0 + (affineUnit z : Space s) 0).re = 0 at e
  rw [affine_real] at e
  simp [pole] at e
  linarith [inv_nonneg.mpr (norm_nonneg (affineVec z))]

theorem axis_norm (z : Z s) : ‖axis z‖^2 = 2*(1+‖affineVec z‖⁻¹) := by
  rw [axis,@norm_add_sq ℂ (Space s) _ _ _ _ _,north_inner,affine_real,norm_unit]
  simp [pole]; ring

theorem sends (z : Z s) : unitary z (pole s) = affineUnit z := by
  have ci : inner (𝕜:=ℂ) (axis z) (pole s) = (1+(‖affineVec z‖⁻¹:ℝ):ℝ) := by
    rw [axis,inner_add_left,←inner_conj_symm (𝕜:=ℂ) (affineUnit z : Space s) (pole s)]
    simp only [north_inner,affine_real,Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_one]
    simp [pole]
  have n : (‖axis z‖:ℂ)^2 = (2:ℂ)*(1+(‖affineVec z‖⁻¹:ℝ)) := by exact_mod_cast axis_norm z
  have nz : (1+(‖affineVec z‖⁻¹:ℝ):ℝ) ≠ 0 := by positivity
  have c : (2:ℂ)*(inner (𝕜:=ℂ) (axis z) (pole s) / (‖axis z‖:ℂ)^2) = 1 := by
    rw [ci,n,←mul_div_assoc,Complex.ofReal_add,Complex.ofReal_one]
    exact div_self (mul_ne_zero (by norm_num) (by exact_mod_cast nz))
  rw [unitary,Submodule.reflection_singleton_apply, two_smul,←add_smul]
  rw [←two_mul]
  convert_to ((2:ℂ)*(inner (𝕜:=ℂ) (axis z) (pole s)/(‖axis z‖:ℂ)^2)) • axis z - pole s = _
  rw [c,one_smul,axis]; abel

theorem center_affine (z : Z s) : center (unitary z) = affine z := by
  change hopf (rotate (unitary z) (north s)) = hopf (affineUnit z)
  exact congrArg hopf (Subtype.ext (sends z))

theorem continuous_unit : Continuous (fun z : Z s => (affineUnit z : Space s)) :=
  (continuous_affineVec.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (affine_ne z))).smul continuous_affineVec

theorem continuous_apply_unitary (v : Space s) : Continuous (fun z : Z s => unitary z v) := by
  have ca : Continuous (axis (s:=s)) := continuous_const.add continuous_unit
  simp only [unitary,Submodule.reflection_singleton_apply,two_smul]
  have cn : Continuous (fun z : Z s => (inner (𝕜:=ℂ) (axis z) v / (‖axis z‖:ℂ)^2) • axis z) :=
    ((ca.inner continuous_const).div ((Complex.continuous_ofReal.comp ca.norm).pow 2)
      (fun z => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (axis_ne z))))).smul ca
  exact (cn.add cn).sub continuous_const

theorem continuous_point_at (w : Z s) : Continuous (fun z : Z s => point (unitary z) w) := by
  change Continuous (fun z => hopf (rotate (unitary z) (affineUnit w)))
  exact (continuous_hopf s).comp ((continuous_apply_unitary (affineUnit w : Space s)).subtype_mk _)

def centered (p : Base s) : Unitary s := by
  classical
  exact if p ∈ HopfCoordinates.domain s then unitary (HopfCoordinates.coords p)
    else (scaled_chart_comparison p).choose

theorem centered_at (p : Base s) : center (centered p) = p := by
  classical
  by_cases h : p∈HopfCoordinates.domain s
  · rw [centered,if_pos h,center_affine,affine_coords h]
  · rw [centered,if_neg h]
    exact (scaled_chart_comparison p).choose_spec.1

theorem centered_affine (z : Z s) : centered (affine z) = unitary z := by
  classical
  rw [centered,if_pos (affine_mem z),coords_affine]

#print axioms sends
#print axioms continuous_point_at
#print axioms centered_at
end ADMath.CenteredFrames
