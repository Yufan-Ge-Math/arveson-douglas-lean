import ADMath.HopfCoordinates
import ADMath.MovingTensorNorm

/-! The standard affine chart and its unitary changes of coordinates on
the actual projectivization. The hyperplane at infinity has zero Hopf mass. -/
noncomputable section
open MeasureTheory Set Metric
open scoped ADMath.ProjectiveMeasure
namespace ADMath.ProjectiveAtlas
open SphereMoments SphereLift ProjectiveMeasure ProjectiveInvariance HopfCoordinates
open MovingTensorNorm
variable {s : ℕ}
local instance (s : ℕ) : MeasurableSpace (Space s) := borel (Space s)
local instance (s : ℕ) : BorelSpace (Space s) := ⟨rfl⟩

def affine (z : Fin s → ℂ) := hopf (affineUnit z)

theorem coords_affine (z : Fin s → ℂ) : coords (affine z) = z := by
  rw [affine,coords_hopf]
  let c : ℂ := (‖affineVec z‖⁻¹ : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (affine_ne z)))
  change ratio (c • (Fin.cons 1 z : Fin (s+1) → ℂ)) = z
  rw [ratio_scale _ hc]
  funext i; simp [ratio]

theorem affine_mem (z : Fin s → ℂ) : affine z ∈ domain s := by
  apply (domain_hopf _).mpr
  change (‖affineVec z‖⁻¹:ℝ) • (1:ℂ) ≠ 0
  simp [Complex.real_smul,affine_ne]

theorem affine_coords {p : Base s} (hp : p ∈ domain s) : affine (coords p) = p := by
  rw [affine,affine_is_chart]
  apply Eq.trans _ p.mk_rep
  symm
  apply (Projectivization.mk_eq_mk_iff' ..).mpr
  refine ⟨p.rep 0,?_⟩
  ext i
  cases i using Fin.cases with
  | zero => change p.rep 0 * 1 = _; simp
  | succ j =>
    change p.rep 0 * (p.rep j.succ / p.rep 0) = _
    field_simp [show p.rep 0 ≠ 0 from hp]

theorem continuous_affineVec : Continuous (@affineVec s) := by
  apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (s+1) => ℂ)).symm.continuous.comp
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ j => exact continuous_apply j

theorem continuous_affine : Continuous (@affine s) := by
  apply (continuous_hopf s).comp
  have c := @continuous_affineVec s
  have cont : Continuous (fun z : Fin s → ℂ => ‖affineVec z‖⁻¹ • affineVec z) :=
    (c.norm.inv₀ (fun z => norm_ne_zero_iff.mpr (affine_ne z))).smul c
  exact cont.subtype_mk _

def homeomorph (s : ℕ) : (Fin s → ℂ) ≃ₜ domain s where
  toFun z := ⟨affine z,affine_mem z⟩
  invFun p := coords p.val
  left_inv := coords_affine
  right_inv p := Subtype.ext (affine_coords p.property)
  continuous_toFun := continuous_affine.subtype_mk _
  continuous_invFun := by
    apply continuous_def.mpr
    intro U hU
    have eq : (fun p : domain s => coords p.val) ⁻¹' U =
        Subtype.val ⁻¹' (domain s ∩ coords ⁻¹' U) := by
      ext p; simp [p.property]
    rw [eq]
    exact (open_chart_preimage hU).preimage continuous_subtype_val

theorem hyperplane_null (s : ℕ) : projectiveVolume s ((domain s)ᶜ) = 0 := by
  classical
  let q := fun x : Fin (s+1) → ℂ => if x 0 = 0 then (1:ℝ) else 0
  have hom (r : ℝ) (hr : 0 < r) (x : Fin (s+1) → ℂ) : q (r • x) = q x := by
    simp [q,Pi.smul_apply,Complex.real_smul,hr.ne']
  have H := angular_gaussian q hom
  have ae : ∀ᵐ x : Fin (s+1) → ℂ, x 0 ≠ 0 := by
    simp only [ae_iff,not_ne_iff]
    exact Measure.pi_eval_preimage_null (i := 0) (fun _ : Fin (s+1) => (volume : Measure ℂ))
      (measure_singleton (0:ℂ))
  have eq : (∫ z, q z*FischerIdentity.density z) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae] with x hx
    simp [q,hx]
  rw [eq] at H
  have Z := (mul_eq_zero.mp H).resolve_right (pow_ne_zero _ GaussianFischer.discArea_pos.ne')
  have I : (∫ p, ((domain s)ᶜ.indicator (fun _ => (1:ℝ))) p ∂projectiveVolume s) = 0 := by
    rw [projectiveVolume,integral_map (continuous_hopf s).measurable.aemeasurable
       (measurable_const.indicator (open_domain s).measurableSet.compl).aestronglyMeasurable]
    convert Z using 1
    apply integral_congr_ae
    filter_upwards with x
    simp only [Set.indicator_apply,mem_compl_iff,domain_hopf,not_ne_iff,q]
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  exact (integral_indicator_one (μ := projectiveVolume s) (open_domain s).measurableSet.compl).symm.trans I

#print axioms homeomorph
#print axioms hyperplane_null

def numerator (U : Unitary s) (i : Fin (s+1)) (z : Fin s → ℂ) := U (affineVec z) i

theorem differentiable_numerator (U : Unitary s) (i : Fin (s+1)) :
    Differentiable ℂ (numerator U i) := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (s+1) => ℂ)
  have hd : Differentiable ℂ (fun z : Fin s → ℂ => (Fin.cons 1 z : Fin (s+1) → ℂ)) := by
    apply differentiable_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => exact differentiable_const _
    | succ j => exact differentiable_apply j
  exact (differentiable_apply i).comp (e.differentiable.comp
    (U.toContinuousLinearEquiv.differentiable.comp (e.symm.differentiable.comp hd)))

theorem transition (U : Unitary s) (z : Fin s → ℂ) :
    coords (MovingTensorNorm.chart U z) = fun i => numerator U i.succ z / numerator U 0 z := by
  rw [MovingTensorNorm.chart,rotate_hopf,coords_hopf]
  let c : ℂ := (‖affineVec z‖⁻¹ : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (affine_ne z)))
  have eq : (affineUnit z : Space s) = c • affineVec z := (Complex.coe_smul ..).symm
  change ratio (fun i => U (affineUnit z : Space s) i) = _
  rw [eq,map_smul]
  exact ratio_scale (fun i => U (affineVec z) i) hc

theorem transition_domain (U : Unitary s) (z : Fin s → ℂ) :
    MovingTensorNorm.chart U z ∈ domain s ↔ numerator U 0 z ≠ 0 := by
  rw [MovingTensorNorm.chart,rotate_hopf,domain_hopf]
  let c : ℂ := (‖affineVec z‖⁻¹ : ℝ)
  have eq : (affineUnit z : Space s) = c • affineVec z := (Complex.coe_smul ..).symm
  change U (affineUnit z : Space s) 0 ≠ 0 ↔ _
  rw [eq,map_smul]
  change c * numerator U 0 z ≠ 0 ↔ _
  simp [c,affine_ne]

/-- On a real overlap of the two projective charts the change of
coordinates is holomorphic, with the original unitary numerator. -/
theorem holomorphic_transition (U : Unitary s) :
    DifferentiableOn ℂ (fun z => coords (MovingTensorNorm.chart U z))
      {z | MovingTensorNorm.chart U z ∈ domain s} := by
  simp_rw [transition]
  apply differentiableOn_pi.mpr
  intro i
  simp only [div_eq_mul_inv]
  exact (differentiable_numerator U i.succ).differentiableOn.mul
    ((differentiable_numerator U 0).differentiableOn.inv (fun z hz => (transition_domain U z).mp hz))

#print axioms holomorphic_transition
end ADMath.ProjectiveAtlas
