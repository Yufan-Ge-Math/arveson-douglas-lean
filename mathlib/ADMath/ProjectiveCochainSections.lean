import ADMath.DirectionalCochains

/-! Actual line-bundle coefficients in arbitrary unitary charts of complex
projective space. A value over a projective point is recorded at a chosen
unit representative. The compensation by its frame scalar enforces the
homogeneity law and makes the construction independent of that choice. -/
noncomputable section
open Set Metric Filter MvPolynomial
open scoped Topology ContDiff ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.ProjectiveCochainSections
open SphereMoments SphereLift ProjectiveMeasure ProjectiveInvariance ProjectiveAtlas
open HopfCoordinates ProjectiveLineTransition ProjectiveCutoffs ProjectiveCurvature
open ExteriorDolbeault GluedDolbeault DirectionalCochains
variable {s q t d : ℕ} {ι : Type*} [Fintype ι]

abbrev point (U : Unitary s) := MovingTensorNorm.chart U
abbrev vec (U : Unitary s) (z : Z s) := U (MovingTensorNorm.affineVec z)

theorem continuous_point (U : Unitary s) : Continuous (point U) :=
  (continuous_rotateBase U).comp continuous_affine

theorem vec_ne (U : Unitary s) (z : Z s) : vec U z ≠ 0 := by
  intro he
  exact MovingTensorNorm.affine_ne z (U.injective (he.trans U.map_zero.symm))

theorem point_mk (U : Unitary s) (z : Z s) :
    point U z = Projectivization.mk ℂ (vec U z) (vec_ne U z) := by
  rw [point,MovingTensorNorm.chart,MovingTensorNorm.affine_is_chart]; rfl

def unitRep (p : Base s) : Surface s := (hopf_surjective s p).choose

theorem unitRep_hopf (p : Base s) : hopf (unitRep p) = p := (hopf_surjective s p).choose_spec

/-- The unit representative of [U(1,z)] as a multiple of the chart frame. -/
def repScalar (U : Unitary s) (z : Z s) : ℂ := U.symm (unitRep (point U z) : Space s) 0

theorem rep_in_frame (U : Unitary s) (z : Z s) :
    (unitRep (point U z) : Space s) = repScalar U z • vec U z := by
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp
    ((unitRep_hopf (point U z)).trans (point_mk U z))
  have scale : repScalar U z = c := by
    unfold repScalar
    rw [←hc,map_smul,U.symm_apply_apply]
    change c*1=c
    ring
  rw [scale,hc]

theorem repScalar_ne (U : Unitary s) (z : Z s) : repScalar U z ≠ 0 := by
  intro h
  have eq : (unitRep (point U z) : Space s) = 0 := by simpa [h] using rep_in_frame U z
  have ne := norm_unit (unitRep (point U z))
  rw [eq,norm_zero] at ne
  exact zero_ne_one ne

/-- Diagonal changes of line frame, including different twists on different
fiber summands. -/
def diag (k : Fin q → ℕ) (a : ℂ) : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ) where
  toFun v := fun m => a^(k m)*v m
  map_add' v w := by ext m; simp [mul_add]
  map_smul' c v := by ext m; simp [mul_left_comm]

def frame (k : Fin q → ℕ) (U : Unitary s) (z : Z s) : (Fin q → ℂ) ≃ₗ[ℂ] (Fin q → ℂ) :=
  LinearEquiv.ofLinear (diag k (repScalar U z)⁻¹) (diag k (repScalar U z))
    (by ext v m; simp [diag,←mul_assoc,←mul_pow,repScalar_ne])
    (by ext v m; simp [diag,←mul_assoc,←mul_pow,repScalar_ne])

def localize (k : Fin q → ℕ) (U : Unitary s) (v : Base s → Fin q → ℂ) (z : Z s) :=
  frame k U z (v (point U z))

def transitionMap (U V : Unitary s) := ProjectiveLineTransition.change (U.trans V.symm)

def overlapSet (U V : Unitary s) := {z : Z s | numerator (U.trans V.symm) 0 z ≠ 0}

theorem open_overlap (U V : Unitary s) : IsOpen (overlapSet U V) :=
  isOpen_ne_fun (differentiable_numerator _ _).continuous continuous_const

theorem transition_hol (U V : Unitary s) {z : Z s} (hz : z∈overlapSet U V) :
    DifferentiableAt ℂ (transitionMap U V) z := by
  have h := holomorphic_transition (U.trans V.symm)
  have eq : {y : Z s | point (U.trans V.symm) y ∈ domain s} = overlapSet U V :=
    Set.ext (fun y => transition_domain _ _)
  rw [eq] at h
  exact h.differentiableAt ((open_overlap U V).mem_nhds hz)

theorem same_point (U V : Unitary s) {z : Z s} (hz : z∈overlapSet U V) :
    point V (transitionMap U V z) = point U z := by
  have h := (affine_coords ((transition_domain (U.trans V.symm) z).mpr hz))
  change rotateBase V (affine (transitionMap U V z)) = _
  change affine (transitionMap U V z) = _ at h
  rw [h]
  change rotateBase V (hopf (rotate (U.trans V.symm) (MovingTensorNorm.affineUnit z))) = _
  rw [rotate_hopf]
  change hopf _ = hopf (rotate U (MovingTensorNorm.affineUnit z))
  exact congrArg hopf (Subtype.ext (V.apply_symm_apply _))

theorem frame_change (k : Fin q → ℕ) (U V : Unitary s) {z : Z s} (hz : z∈overlapSet U V)
    (v : Base s → Fin q → ℂ) :
    diag k (numerator (U.trans V.symm) 0 z) (localize k V v (transitionMap U V z)) = localize k U v z := by
  have h : repScalar V (transitionMap U V z) = repScalar U z * numerator (U.trans V.symm) 0 z := by
    unfold repScalar
    rw [same_point U V hz,rep_in_frame U z,map_smul]
    change repScalar U z * _ = _
    rw [←rep_in_frame U z]
    rfl
  ext m
  change (numerator (U.trans V.symm) 0 z)^(k m) * ((repScalar V (transitionMap U V z))⁻¹^(k m)*
    v (point V (transitionMap U V z)) m) = (repScalar U z)⁻¹^(k m)*v (point U z) m
  rw [h,same_point U V hz,mul_inv_rev,←mul_assoc,←mul_pow,←mul_assoc,mul_inv_cancel₀ hz,one_mul]

def cutIn (ρ : ι → Base s → ℂ) (U : Unitary s) (i : ι) (z : Z s) := ρ i (point U z)

/-- Local arrays of the glued projective form, evaluated on arbitrary
lists of tangent directions, rather than only on coordinate vectors. -/
def inFrame (k : Fin q → ℕ) (ρ : ι → Base s → ℂ) (j : ℕ) (u : List ι → Base s → Fin q → ℂ)
    (U : Unitary s) (z : Z s) (W : Fin d → Z s) : Form d q :=
  tested (cutIn ρ U) j (fun l => localize k U (u l)) z W

theorem inFrame_basis (k : Fin q → ℕ) (ρ : ι → Base s → ℂ) (j : ℕ) (u : List ι → Base s → Fin q → ℂ)
    (U : Unitary s) (z : Z s) :
    inFrame k ρ j u U z (fun i : Fin s => Pi.single i 1) =
      glued (cutIn ρ U) j (fun l => localize k U (u l)) z := tested_basis .. 

/-- The forms constructed from actual projective-vector values transform
on every unitary affine overlap by the line transition powers and by the
ordinary differential of the holomorphic change of coordinates. -/
theorem inFrame_change (k : Fin q → ℕ) (ρ : ι → Base s → ℂ) (j : ℕ)
    (u : List ι → Base s → Fin q → ℂ) (U V : Unitary s) (z : Z s) (hz : z∈overlapSet U V)
    (W : Fin d → Z s) (hρ : ∀ i, DifferentiableAt ℝ (cutIn ρ V i) (transitionMap U V z)) :
    fiber (diag k (numerator (U.trans V.symm) 0 z))
      (inFrame k ρ j u V (transitionMap U V z) (fun i => fderiv ℂ (transitionMap U V) z (W i))) =
      inFrame k ρ j u U z W := by
  apply DirectionalCochains.change j _ _ _ _ (transitionMap U V) z W _ (transition_hol U V hz) hρ
  · intro i
    filter_upwards [(open_overlap U V).mem_nhds hz] with y hy
    exact congrArg (ρ i) (same_point U V hy).symm
  · intro l _ _; exact frame_change k U V hz _

#print axioms inFrame_change
end ADMath.ProjectiveCochainSections
