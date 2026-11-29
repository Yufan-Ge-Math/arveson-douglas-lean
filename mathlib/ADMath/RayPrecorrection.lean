import ADMath.RayGluedIntegral

/-! Smooth global descent forms of the fixed physical resolution before
solving the inhomogeneous Dolbeault equations. -/
noncomputable section
open Set Metric Filter MeasureTheory MvPolynomial
open scoped Topology ContDiff NNReal ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayPrecorrection
open ProjectiveCurvature ProjectiveCochainSections ProjectiveCochainTower ProjectiveCutoffs
open ProjectiveMeasure ProjectiveInvariance ProjectiveChordal ExteriorDolbeault GluedDolbeault
open RayResolution RayCochainTower RayUniformRadii RayGluedIntegral ShrinkingCochains
variable {s : ℕ}

def polynomialMap (M : Model s) (U : Unitary s) (j : ℕ) (z : Z s) :=
  IntrinsicResolution.mixLinear (fun k l => eval (fun i => vec U z i) (M.B j k l))

theorem actual_matrix (M : Model s) (U : Unitary s) (j : ℕ) (hj : j≤s+1) (z : Z s) :
    horizontal M.rank M.twist M.rawD U j z = polynomialMap M U j z := by
  let w := M.r⁻¹ • z
  have er : M.r • w = z := by simp [w,smul_smul,M.positive.ne']
  apply LinearMap.ext
  intro c; funext i
  let raw := (frame (M.twist (j+1)) U z).symm c
  have h := M.framed_delta U j hj w raw
  rw [FixedResolutionLift.evaluated,er] at h
  simp only [raw,LinearEquiv.apply_symm_apply] at h
  exact congrFun h i

def Field (M : Model s) := (j : ℕ) → Unitary s → ExteriorDolbeault.Field s (M.rank (j+1))

def ChartData (M : Model s) (h : Poly (s+1)) (f : Field M) : Prop :=
  (∀ j≤s, ∀ U J m, ContDiff ℝ ∞ (fun z => f j U z J m)) ∧
  (∀ j≤s, ∀ U z, Pure j (f j U z)) ∧
  (∀ U z, fiber (polynomialMap M U 0 z) (f 0 U z) =
    zeroForm (fun _ => eval (fun i => vec U z i) h)) ∧
  (∀ j<s, ∀ U z, fiber (polynomialMap M U (j+1) z) (f (j+1) U z) = dbar (f j U) z) ∧
  (∀ U z, dbar (f s U) z=0)

theorem chart_data (M : Model s) (rad : Radii s) (F : Mesh s) (h : Poly (s+1)) (hom : h.IsHomogeneous M.n)
    (cov : ∀ x : Base s, ∃ p∈F.points, dist x p<rad.η*M.r)
    (v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j) (beg : v 0=(fun _ => M.datum h))
    (geo : ∀ j≤s, GeometricLayer (ε:=rad.ε*M.r) (a:=fun j => rad.inner j*M.r) M.rank M.twist M.rawD (Raw M F v) j) :
    ChartData M h (forms (t:=rad.η*M.r) M.rank M.twist (Raw M F v)) := by
  have pos := mul_pos rad.eta_pos M.positive
  have sep : 2*(2*(rad.η*M.r)) ≤ rad.ε*M.r := by
    rw [show 2*(2*(rad.η*M.r))=(4*rad.η)*M.r by ring]
    exact mul_le_mul_of_nonneg_right rad.sep M.positive.le
  have small j (hj : j≤s) : 2*(rad.η*M.r) ≤ rad.inner j*M.r := by
    rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (rad.inside j hj) M.positive.le
  refine ⟨fun j hj => forms_smooth _ _ _ _ (geo j hj) pos cov sep (small j hj),?_,?_,?_,?_⟩
  · intro j hj U z J ne
    let ρ := cutIn (actual F.points (rad.η*M.r)) U
    let u := fun l => localize (M.twist (j+1)) U (Raw M F v (j+1) l)
    change (∑ i : F.points, ρ i z • tails ρ j (fun l => u (i::l)) z) J=0
    simp only [Finset.sum_apply,Pi.smul_apply,tails_pure _ _ _ _ J ne,smul_zero,Finset.sum_const_zero]
  · intro U z
    have ha := forms_augmentation _ _ _ _ (geo 0 (Nat.zero_le _)) pos cov sep (small 0 (Nat.zero_le _)) U z
    rw [actual_matrix M U 0 (by omega)] at ha
    rw [ha]; apply congrArg (zeroForm (s:=s))
    funext i
    change localize _ U (Raw M F v 0 []) z i = _
    have er : Raw M F v 0 [] = (fun y => M.underlying (M.datum h y)) := by funext y; unfold Raw; rw [beg]
    rw [er]
    exact M.localized_polynomial 0 (fun _ => h) (fun _ => by simpa [Model.twist,SyzygyMetric.slots] using hom) U z i
  · intro j hj U z
    have ha := forms_overlap _ _ _ _ j (geo j hj.le) (geo (j+1) hj) pos cov sep (small j hj.le) (small (j+1) hj) U z
    rw [actual_matrix M U (j+1) (by omega)] at ha; exact ha
  · exact forms_terminal_dimension _ _ _ _ (geo s le_rfl) pos cov sep (small s le_rfl)

/-- The chart representatives satisfy the differential and all overlap and
mass bounds before the analytic correction is performed. -/
theorem uniform_data (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) {R : ℝ} (hR : 0<R) :
    ∃ D : ℕ, 1≤D ∧ ∃ (rad : Radii s) (N : ℕ) (L : ℝ≥0) (n₀ : ℕ),
      ∀ M : Model s, Eligible M D H R → n₀≤M.n → ∃ F : Mesh s,
      ∀ h : Poly (s+1), h∈M.I → h.IsHomogeneous M.n →
      ∃ v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j,
        ChartData M h (forms (t:=rad.η*M.r) M.rank M.twist (Raw M F v)) ∧
        (∀ j≤s, IntegralLayer M rad N L R F h v j) ∧
        ∀ j (U V : Unitary s) (z : Z s), z∈overlapSet U V →
          ∀ (d : ℕ) (W : Fin d → Z s),
          fiber (diag (M.twist (j+1)) (ProjectiveAtlas.numerator (U.trans V.symm) 0 z))
            (inFrame (M.twist (j+1)) (actual F.points (rad.η*M.r)) j (Raw M F v (j+1))
              V (transitionMap U V z) (fun i => fderiv ℂ (transitionMap U V) z (W i))) =
            inFrame (M.twist (j+1)) (actual F.points (rad.η*M.r)) j (Raw M F v (j+1)) U z W := by
  obtain ⟨D,hD,rad,N,L,n₀,all⟩ := uniform_integral m H bound hR
  refine ⟨D,hD,rad,N,L,n₀,?_⟩
  intro M eligible hn
  obtain ⟨F,cov,_,tower⟩ := all M eligible hn
  refine ⟨F,?_⟩
  intro h hi hom
  obtain ⟨v,beg,layers⟩ := tower h hi hom
  refine ⟨v,chart_data M rad F h hom cov v beg (fun j hj => (layers j hj).2.1),
    fun j hj => (layers j hj).2.2,?_⟩
  intro j U V z hz d W
  exact inFrame_change _ _ _ _ _ _ _ hz W (fun i =>
    (actual_smooth (mul_pos rad.eta_pos M.positive) cov V i).differentiable (by simp) _)

#print axioms uniform_data
#print axioms actual_matrix
#print axioms chart_data
end ADMath.RayPrecorrection
