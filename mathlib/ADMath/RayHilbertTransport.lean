import ADMath.RayChartIsometry
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Hilbert transport with the true Fubini–Study measure, all exterior
degrees and independent orthonormal presentations on the two charts. -/
noncomputable section
open Matrix Set Filter MeasureTheory
open scoped Topology ComplexConjugate ContDiff ENNReal ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayHilbertTransport
open ProjectiveCochainSections ProjectiveCurvature AlternatingGram CompoundJacobian RayChartIsometry
open SmoothExteriorPullback ProjectiveLineTransition ProjectiveInvariance RayChartPair
open RayResolution RayHilbertSection RayHilbertHorizontal ProjectiveHilbertGauge ProjectiveFormGreen
open ProjectiveChartVolume ProjectiveChartTransport ProjectiveTransitionGerm ProjectiveMeasure
variable {s j : ℕ}
local instance (ι : Type*) [Fintype ι] : MeasurableSpace (EuclideanSpace ℂ ι) := borel _
local instance (ι : Type*) [Fintype ι] : BorelSpace (EuclideanSpace ℂ ι) := ⟨rfl⟩

theorem ae_overlap (U V : Unitary s) : ∀ᵐ z ∂chartMeasure s, z∈overlapSet U V := by
  have h : ∀ᵐ y ∂projectiveVolume s, y∈HopfCoordinates.domain s := by
    rw [ae_iff]; exact ProjectiveAtlas.hyperplane_null s
  filter_upwards [(RayHilbertSection.chart_preserving (U.trans V.symm)).quasiMeasurePreserving.ae h] with z hz
  exact (ProjectiveAtlas.transition_domain _ _).mp hz

theorem measurable_compound (p : ℕ) (T : Z s → Z s) (K J : Face s p) :
    Measurable (fun z => pull p (jac T z) K J) := by
  apply Complex.continuous_conj.measurable.comp
  change Measurable (fun z => ((jac T z).submatrix (order J) (order K)).det)
  simp only [Matrix.det_apply',Matrix.submatrix_apply]
  apply Finset.measurable_sum; intro σ _
  apply Measurable.const_mul
  apply Finset.measurable_prod; intro i _
  exact (measurable_pi_apply _).comp (measurable_fderiv_apply_const ℂ T (Pi.single _ 1))

theorem measurable_change (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j)
    (p : ℕ) (v : Z s → Coeff s p (M.rank (j+1))) (mv : Measurable v) :
    Measurable (fun z => changeCoordinates M U V A B p z (v z)) := by
  have r (J : Face s p) : Measurable (fun z => raw M B p (v z) J) := by
    apply B.A.symm.toLinearMap.continuous_of_finiteDimensional.measurable.comp
    exact measurable_pi_lambda _ (fun i => (ProjectiveMaximal.component p J.val i).continuous.measurable.comp mv)
  have a (J : Face s p) : Measurable (fun z => act p (Order M j) U V z (raw M B p (v z)) J) :=
    (holomorphic_factor _ _).continuous.measurable.smul (Finset.measurable_sum _ (fun K _ =>
      (measurable_compound p _ J K).smul (r K)))
  let T := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Cols s (M.rank (j+1)) p => ℂ)).symm
  apply T.continuous.measurable.comp
  apply measurable_pi_lambda; intro i
  let b := (enc s p (M.rank (j+1))).symm i
  exact (measurable_pi_apply b.2).comp (A.A.toLinearMap.continuous_of_finiteDimensional.measurable.comp (a b.1))

theorem measurable_coeff (M : Model s) (V : Unitary s) (B : FrameAt M V j) (p : ℕ) (w : Space M B p) :
    Measurable (coeff p (Order M j) M.r B.P w) :=
  (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
    ((continuous_lin.comp (continuous_decoder p (Order M j) M.positive B.orth)).stronglyMeasurable.prodMk
      (Lp.stronglyMeasurable w.val))).measurable

theorem hilbert_energy (M : Model s) (V : Unitary s) (B : FrameAt M V j) (p : ℕ) (u : Space M B p) :
    let e := fun z => energy M B p z (coeff p (Order M j) M.r B.P u z)
    Integrable e (chartMeasure s) ∧ ∫ z, e z ∂chartMeasure s = ‖u‖^2 := by
  dsimp only
  have eq : ∀ᵐ z ∂volume, ‖u.val z‖^2=weight z*energy M B p z (coeff p (Order M j) M.r B.P u z) := by
    filter_upwards [HilbertGauge.realizes volume (fun z => lin (gauge p (Order M j) M.r B.P z))
      (fun z => lin (decoder p (Order M j) M.r B.P z)) (reconstruct p _ M.positive B.orth) u] with z hz
    exact (congrArg (fun v => ‖v‖^2) hz.symm).trans (encoded_sq ..)
  have meas := (continuous_weight s).measurable.ennreal_ofReal
  have finite : ∀ᵐ z : Z s ∂volume, ENNReal.ofReal (weight z)<⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  rw [chartMeasure,integrable_withDensity_iff_integrable_smul' meas finite,
    integral_withDensity_eq_integral_toReal_smul meas finite]
  simp only [ENNReal.toReal_ofReal (weight_pos _).le,smul_eq_mul]
  refine ⟨((Lp.memLp u.val).norm.integrable_sq).congr eq,?_⟩
  rw [←integral_congr_ae eq]
  have h := MeasureTheory.L2.inner_def (𝕜:=ℂ) u.val u.val
  simp only [inner_self_eq_norm_sq_to_K] at h
  change (‖u.val‖:ℂ)^2 = ∫ z, (‖u.val z‖:ℂ)^2 at h
  simp only [←Complex.ofReal_pow] at h
  rw [integral_complex_ofReal] at h
  exact (Complex.ofReal_injective h).symm

theorem transport_exists (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j)
    (p : ℕ) (w : Space M B p) :
    ∃ v : Space M A p, ‖v‖=‖w‖ ∧
      ∀ᵐ z ∂volume, ∀ J : Face s p, read M A p v z J.val =
        act p (Order M j) U V z (fun K => read M B p w (transitionMap U V z) K.val) J := by
  let T := transitionMap U V
  let g := coeff p (Order M j) M.r B.P w
  let f := fun z => changeCoordinates M U V A B p z (g (T z))
  let G := fun z => lin (gauge p (Order M j) M.r A.P z)
  let e := fun z => energy M B p z (g z)
  have hT := preserving U V
  have mf : Measurable f := measurable_change M U V A B p (g ∘ T) ((measurable_coeff M V B p w).comp hT.measurable)
  have mg : AEStronglyMeasurable (fun z => G z (f z)) volume :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      (continuous_lin.comp (continuous_gauge p (Order M j) M.r A.P)).aestronglyMeasurable mf.aestronglyMeasurable
  have he := hilbert_energy M V B p w
  have eq : (fun z => energy M A p z (f z))=ᵐ[chartMeasure s] (e ∘ T) := by
    filter_upwards [ae_overlap U V] with z hz
    exact energy_change M U V A B p hz _
  have integr : Integrable (fun z => energy M A p z (f z)) (chartMeasure s) :=
    ((hT.integrable_comp he.1.1).mpr he.1).congr eq.symm
  have wm := (continuous_weight s).measurable.ennreal_ofReal
  have finite : ∀ᵐ z : Z s ∂volume, ENNReal.ofReal (weight z)<⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have mem : MemLp (fun z => G z (f z)) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm mg).mpr
    have ri := (integrable_withDensity_iff_integrable_smul' wm finite).mp integr
    apply ri.congr
    exact .of_forall (fun z => by simpa only [ENNReal.toReal_ofReal (weight_pos z).le,smul_eq_mul] using
      (encoded_sq M.r A.P z (f z) (k:=Order M j)).symm)
  let v := HilbertGauge.ofFunction volume G f mem
  have hv : coeff p (Order M j) M.r A.P v=ᵐ[volume] f :=
    HilbertGauge.decode_ofFunction volume G (fun z => lin (decoder p _ M.r A.P z))
      (reconstruct p _ M.positive A.orth) f mem
  refine ⟨v,?_,?_⟩
  · have ev := (hilbert_energy M U A p v).2
    have ae : (fun z => energy M A p z (coeff p (Order M j) M.r A.P v z))=ᵐ[chartMeasure s] (e ∘ T) := by
      filter_upwards [(equivalent_volume s).2.ae_eq hv,eq] with z hx hz
      rw [hx]; exact hz
    have tr := integral_map hT.measurable.aemeasurable (hT.map_eq ▸ he.1.1)
    rw [hT.map_eq] at tr
    have sq : ‖v‖^2=‖w‖^2 := ev.symm.trans ((integral_congr_ae ae).trans (tr.symm.trans he.2))
    nlinarith [norm_nonneg v,norm_nonneg w]
  · filter_upwards [hv] with z hz
    intro J
    change raw M A p (coeff p (Order M j) M.r A.P v z) J = _
    rw [hz]
    exact congrFun (raw_pack M A p _) J

def transport (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j)
    (p : ℕ) (w : Space M B p) : Space M A p := (transport_exists M U V A B p w).choose

theorem norm_transport (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j)
    (p : ℕ) (w : Space M B p) : ‖transport M U V A B p w‖=‖w‖ := (transport_exists M U V A B p w).choose_spec.1

theorem read_transport (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j)
    (p : ℕ) (w : Space M B p) : ∀ᵐ z ∂volume, ∀ J : Face s p,
      read M A p (transport M U V A B p w) z J.val =
        act p (Order M j) U V z (fun K => read M B p w (transitionMap U V z) K.val) J :=
  (transport_exists M U V A B p w).choose_spec.2

#print axioms transport_exists
#print axioms hilbert_energy
end ADMath.RayHilbertTransport
