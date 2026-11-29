import ADMath.RayChartPair
import ADMath.ProjectiveMaximal

/-! The smooth Čech–Dolbeault precorrection fields are genuine elements of
the fixed-chart Hilbert space. Their squared norms equal their intrinsic
projective integrals, including the normalizing probability density. -/
noncomputable section
open Matrix Set Metric Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayHilbertSection
open ProjectiveCurvature ProjectiveFormGreen ProjectiveHilbertGauge ProjectiveChartVolume ProjectiveChartTransport
open RayChartPair RayResolution RayUniformRadii RayCochainTower RayGluedIntegral RayPrecorrection
open ProjectiveCochainSections ProjectiveCochainTower ShrinkingCochains ProjectiveInvariance ProjectiveMeasure
open ExteriorDolbeault GluedDolbeault CenteredFrames
variable {s t p q k : ℕ}

theorem chart_preserving (V : Unitary s) : MeasurePreserving (point V) (chartMeasure s) (projectiveVolume s) :=
  (rotate_preserves_projectiveVolume V).comp (affine_preserving s)

theorem encoded_sq (r : ℝ) (P : Frame s t q) (z : Z s) (v : EuclideanSpace ℂ (Cols s q p)) :
    ‖lin (gauge p k r P z) v‖^2=weight z*(formPair (formMetric p (twistedGram k r P)) z v v).re := by
  let x := lin (gauge p k r P z) v
  calc
    ‖x‖^2 = (inner (𝕜:=ℂ) x x).re := (inner_self_eq_norm_sq (𝕜:=ℂ) x).symm
    _ = _ := (congrArg Complex.re (point_pair p k r P z v v)).trans (Complex.re_ofReal_mul ..)

theorem realize (p k : ℕ) {r : ℝ} (hr : 0<r) {P : Frame s t q} (orth : IsOrthonormalFrame P)
    (V : Unitary s) (u : Z s → EuclideanSpace ℂ (Cols s q p)) (cont : Continuous u)
    (mass : Base s → ℝ) (im : Integrable mass (projectiveVolume s))
    (eq : ∀ z, mass (point V z)=(formPair (formMetric p (twistedGram k r P)) z (u z) (u z)).re) :
    ∃ w : ProjectiveHilbertGauge.Space s t q p k r P, coeff p k r P w=ᵐ[volume] u ∧
      ‖w‖^2=∫ x, mass x ∂projectiveVolume s := by
  let G := fun z => lin (gauge p k r P z)
  let f := fun z => G z (u z)
  have fc : Continuous f := (continuous_lin.comp (continuous_gauge p k r P)).clm_apply cont
  have integr : Integrable (fun z => mass (point V z)) (chartMeasure s) := ((chart_preserving V).integrable_comp im.1).mpr im
  have wm := (continuous_weight s).measurable.ennreal_ofReal
  have wt : ∀ᵐ z : Z s ∂volume, ENNReal.ofReal (weight z)<⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have e (z : Z s) : ‖f z‖^2=weight z*mass (point V z) := by rw [eq]; exact encoded_sq .. 
  have mem : MemLp f 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm fc.aestronglyMeasurable).mpr
    have raw := (integrable_withDensity_iff_integrable_smul' wm wt).mp integr
    convert raw using 1
    funext z
    simpa only [ENNReal.toReal_ofReal (weight_pos z).le,smul_eq_mul] using e z
  let w := HilbertGauge.ofFunction volume G u mem
  have read := HilbertGauge.decode_ofFunction volume G (fun z => lin (decoder p k r P z))
    (reconstruct p k hr orth) u mem
  refine ⟨w,read,?_⟩
  have L : (∫ z, ‖f z‖^2 ∂volume)=∫ x, mass x ∂projectiveVolume s := by
    have tr := integral_map (chart_preserving V).measurable.aemeasurable
      ((chart_preserving V).map_eq ▸ im.aestronglyMeasurable)
    rw [(chart_preserving V).map_eq] at tr
    rw [tr,chartMeasure,integral_withDensity_eq_integral_toReal_smul wm wt]
    apply integral_congr_ae
    exact .of_forall (fun z => by simpa only [ENNReal.toReal_ofReal (weight_pos z).le,smul_eq_mul] using e z)
  have val : ∀ᵐ z ∂volume, w.val z=f z := mem.coeFn_toLp
  have h := L2.inner_def (𝕜:=ℂ) w.val w.val
  change inner (𝕜:=ℂ) w w = _ at h
  have ei := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K] at ei
  change ((‖w‖:ℂ)^2).re=_ at ei
  rw [←Complex.ofReal_pow,Complex.ofReal_re] at ei
  rw [←L,ei]
  have ir := Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜:=ℂ) w.val w.val)
  apply ir.symm.trans
  apply integral_congr_ae
  filter_upwards [val] with z hz
  rw [hz]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) (f z)

def Order (M : Model s) (j : ℕ) := M.n-SyzygyMetric.slots M.D (j+1)

def NormedLayer (M : Model s) (rad : Radii s) (F : Mesh s) (V : Unitary s) (j : ℕ)
    (B : FrameAt M V j) (v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j) (h : Poly (s+1)) (C : ℝ) : Prop :=
  ∃ w : ProjectiveHilbertGauge.Space s (M.D+j) (M.rank (j+1)) j (Order M j) M.r B.P,
    coeff j (Order M j) M.r B.P w=ᵐ[volume] inGauge M rad F v j V B.A ∧
    ‖w‖^2=∫ y, gluedMass M rad F v j centered y ∂projectiveVolume s ∧
    ‖w‖^2≤C/M.r^(2*j)*∫ y, descend (SphereLift.valueSq h) y ∂projectiveVolume s

theorem continuous_inGauge (M : Model s) (rad : Radii s) (F : Mesh s) (j : ℕ) (V : Unitary s)
    (B : FrameAt M V j) (v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j)
    (reg : ∀ J m, Continuous (fun z => forms (t:=rad.η*M.r) M.rank M.twist (Raw M F v) j V z J m)) :
    Continuous (inGauge M rad F v j V B.A) := by
  let E := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Cols s (M.rank (j+1)) j => ℂ)).symm
  apply E.continuous.comp
  apply continuous_pi
  intro i
  let P := (enc s j (M.rank (j+1))).symm i
  exact (continuous_apply P.2).comp (B.A.toLinearMap.continuous_of_finiteDimensional.comp
    (continuous_pi (reg P.1.val)))

theorem uniform_hilbert_at (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k≤Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) {R : ℝ} (hR : 0<R) :
    ∃ (rad : Radii s) (C : ℕ → ℝ) (n₀ : ℕ),
    ∀ M : Model s, Eligible M (FixedResolutionLift.selection m H bound) H R → n₀≤M.n → ∃ F : Mesh s,
    ∀ h : Poly (s+1), h∈M.I → h.IsHomogeneous M.n →
      ∃ v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j,
      ChartData M h (forms (t:=rad.η*M.r) M.rank M.twist (Raw M F v)) ∧
      ∀ j≤s, ∀ (V : Unitary s) (B : FrameAt M V j), NormedLayer M rad F V j B v h (C j) := by
  let D := FixedResolutionLift.selection m H bound
  obtain ⟨rad,N,L,n₀,all⟩ := uniform_integral_at m H bound hR
  let C := fun j => ProjectiveDescentMass.cochainConstant s N j L rad.η (nextBound rad.cost j) *
    ProjectiveDescentMass.meanConstant s (1+2*rad.η) R
  refine ⟨rad,C,n₀,?_⟩
  intro M eligible hn
  obtain ⟨F,cov,_,tower⟩ := all M eligible hn
  refine ⟨F,?_⟩
  intro h hi hom
  obtain ⟨v,beg,layers⟩ := tower h hi hom
  have data := chart_data M rad F h hom cov v beg (fun j hj => (layers j hj).2.1)
  refine ⟨v,data,?_⟩
  intro j hj V B
  obtain ⟨im,bd⟩ := (layers j hj).2.2
  obtain ⟨w,coe,eq⟩ := realize j (Order M j) M.positive B.orth V _ (continuous_inGauge M rad F j V B v
    (fun J m => (data.1 j hj V J m).continuous)) _ im (frame_pair M rad F j cov V B v)
  refine ⟨w,coe,eq,eq.trans_le (bd.trans_eq ?_)⟩
  dsimp only [C]; ring

theorem uniform_hilbert (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k≤Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) {R : ℝ} (hR : 0<R) :
    ∃ D : ℕ, 1≤D ∧ ∃ (rad : Radii s) (C : ℕ → ℝ) (n₀ : ℕ),
    ∀ M : Model s, Eligible M D H R → n₀≤M.n → ∃ F : Mesh s,
    ∀ h : Poly (s+1), h∈M.I → h.IsHomogeneous M.n →
      ∃ v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j,
      ChartData M h (forms (t:=rad.η*M.r) M.rank M.twist (Raw M F v)) ∧
      ∀ j≤s, ∀ (V : Unitary s) (B : FrameAt M V j), NormedLayer M rad F V j B v h (C j) :=
  ⟨FixedResolutionLift.selection m H bound, FixedResolutionLift.selection_positive m H bound,
    uniform_hilbert_at m H bound hR⟩

#print axioms uniform_hilbert
#print axioms realize
end ADMath.RayHilbertSection
