import ADMath.ChartGaugeTransfer

/-! A closed projective Hilbert datum enters the penalized affine solution
operator with a quantitative norm bound and exactly the same distribution
coefficients. -/
noncomputable section
open Set Filter MeasureTheory
namespace ADMath.FlatProjectiveInput
open ProjectiveCurvature ProjectiveFormGreen ProjectiveHilbertGauge
open AffineProjectiveComparison ProjectiveChartVolume ChartGaugeTransfer FlatGaugeMaximal
variable {s t q p : ℕ}
local instance (ι : Type*) [Fintype ι] : MeasurableSpace (EuclideanSpace ℂ ι) := borel _
local instance (ι : Type*) [Fintype ι] : BorelSpace (EuclideanSpace ℂ ι) := ⟨rfl⟩
abbrev E (s q p : ℕ) := EuclideanSpace ℂ (Cols s q p)

abbrev coeffs {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : WeakGaugeGraph.Gauge s q (E s q p) F) (u : WeakGaugeGraph.Space A) :=
  HilbertGauge.decode volume A.encode A.inverse u

theorem proj_input (p k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (u : WeakGaugeGraph.Space (ProjectiveMaximal.actual p k hr hF)) :
    let A := ProjectiveMaximal.actual p k hr hF
    Integrable (fun z => projectiveEnergy k r F z (fun j => coeffs A u z j)) ∧
    (∫ z, projectiveEnergy k r F z (fun j => coeffs A u z j)) = ‖u‖^2 := by
  let A := ProjectiveMaximal.actual p k hr hF
  simp only [projective_norm]
  exact ⟨space_integrable A u,space_norm A u⟩

theorem flat_input (p k n : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (u : FlatGaugeMaximal.Space (PenalizedFlatSolve.model k n hr hF) p) :
    let A := FlatGaugeMaximal.gauge (PenalizedFlatSolve.model k n hr hF) p
    Integrable (fun z => flatPenalty k n r F z (fun j => coeffs A u z j)) ∧
    (∫ z, flatPenalty k n r F z (fun j => coeffs A u z j)) = normalization s * ‖u‖^2 := by
  let A := FlatGaugeMaximal.gauge (PenalizedFlatSolve.model k n hr hF) p
  simp only [flat_norm,integral_const_mul]
  exact ⟨(space_integrable A u).const_mul _,congrArg (fun x => normalization s*x) (space_norm A u)⟩

theorem projective_realize (p k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (x : Z s → E s q p) (hx : Measurable x) (ix : Integrable (fun z => projectiveEnergy k r F z (fun j => x z j))) :
    ∃ u : WeakGaugeGraph.Space (ProjectiveMaximal.actual p k hr hF),
      coeffs (ProjectiveMaximal.actual p k hr hF) u =ᵐ[volume] x ∧
      ‖u‖^2 = ∫ z, projectiveEnergy k r F z (fun j => x z j) := by
  let A := ProjectiveMaximal.actual p k hr hF
  have hc : Continuous A.encode := continuous_lin.comp (continuous_gauge p k r F)
  have hme : StronglyMeasurable (fun z => A.encode z (x z)) := isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
    (hc.stronglyMeasurable.prodMk hx.stronglyMeasurable)
  have mem : MemLp (fun z => A.encode z (x z)) 2 volume := (memLp_two_iff_integrable_sq_norm hme.aestronglyMeasurable).mpr
    (by simpa only [projective_norm] using ix)
  let u := HilbertGauge.ofFunction volume A.encode x mem
  have hu : coeffs A u =ᵐ[volume] x := HilbertGauge.decode_ofFunction volume A.encode A.inverse A.left x mem
  exact ⟨u,hu,(proj_input p k hr hF u).2.symm.trans (integral_congr_ae (hu.mono fun z h =>
    congrArg (fun v : E s q p => projectiveEnergy k r F z (fun j => v j)) h))⟩

set_option maxHeartbeats 1000000 in
theorem flat_realize (p k n : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (x : Z s → E s q p) (hx : Measurable x) (ix : Integrable (fun z => flatPenalty k n r F z (fun j => x z j))) :
    let A := FlatGaugeMaximal.gauge (PenalizedFlatSolve.model k n hr hF) p
    ∃ u : WeakGaugeGraph.Space A, coeffs A u =ᵐ[volume] x ∧
      normalization s * ‖u‖^2 = ∫ z, flatPenalty k n r F z (fun j => x z j) := by
  let M := PenalizedFlatSolve.model k n hr hF
  let A := FlatGaugeMaximal.gauge M p
  have hc : Continuous A.encode := continuous_lin.comp (block_cont M.continuous_G p)
  have hme : StronglyMeasurable (fun z => A.encode z (x z)) := isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
    (hc.stronglyMeasurable.prodMk hx.stronglyMeasurable)
  have eq (z) : flatPenalty k n r F z (fun j => x z j) = normalization s * ‖A.encode z (x z)‖^2 := flat_norm .. 
  have mem : MemLp (fun z => A.encode z (x z)) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hme.aestronglyMeasurable).mpr
    have h := ix.const_mul (normalization s)⁻¹
    simpa only [eq,←mul_assoc,inv_mul_cancel₀ (positive_normalization s).ne',one_mul] using h
  let u := HilbertGauge.ofFunction volume A.encode x mem
  have hu : coeffs A u =ᵐ[volume] x := HilbertGauge.decode_ofFunction volume A.encode A.inverse A.left x mem
  exact ⟨u,hu,(flat_input p k n hr hF u).2.symm.trans (integral_congr_ae (hu.mono fun z h =>
    congrArg (fun v : E s q p => flatPenalty k n r F z (fun j => v j)) h))⟩

theorem flatten (p k n : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (u : WeakGaugeGraph.Space (ProjectiveMaximal.actual p k hr hF)) :
    let A := FlatGaugeMaximal.gauge (PenalizedFlatSolve.model k n hr hF) p
    ∃ v : WeakGaugeGraph.Space A, coeffs A v =ᵐ[volume] coeffs (ProjectiveMaximal.actual p k hr hF) u ∧
      normalization s * ‖v‖^2 ≤ (Fintype.card (Equiv.Perm (Fin p)):ℝ)*‖u‖^2 := by
  let P := ProjectiveMaximal.actual p k hr hF
  let x := coeffs P u
  have me : Measurable x := decoded_measurable P u
  have h := global_integral (p := p) k n r F (fun j => (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.measurable.comp me) (proj_input p k hr hF u).1
  obtain ⟨v,e,mass⟩ := flat_realize p k n hr hF x me h.1
  exact ⟨v,e,mass.le.trans (h.2.trans_eq (congrArg (fun x => _*x) (proj_input p k hr hF u).2))⟩

theorem flatten_cycle (p k n : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (u : WeakGaugeGraph.Space (ProjectiveMaximal.actual p k hr hF))
    (cycle : (u,0) ∈ (ProjectiveMaximal.dbar p k hr hF).graph) :
    let M := PenalizedFlatSolve.model k n hr hF
    ∃ v : FlatGaugeMaximal.Space M p, (v,0) ∈ (D M p).graph ∧
      coeffs (FlatGaugeMaximal.gauge M p) v =ᵐ[volume] coeffs (ProjectiveMaximal.actual p k hr hF) u ∧
      normalization s * ‖v‖^2 ≤ (Fintype.card (Equiv.Perm (Fin p)):ℝ)*‖u‖^2 := by
  obtain ⟨v,e,b⟩ := flatten p k n hr hF u
  refine ⟨v,?_,e,b⟩
  let M := PenalizedFlatSolve.model k n hr hF
  let A := FlatGaugeMaximal.gauge M p
  let P := ProjectiveMaximal.actual p k hr hF
  have a : WeakGaugeGraph.read P u =ᵐ[volume] WeakGaugeGraph.read A v := by
    filter_upwards [e] with z hz
    funext J m
    exact congrArg (ProjectiveMaximal.component p J m) hz.symm
  let P' := ProjectiveMaximal.actual (p+1) k hr hF
  let A' := FlatGaugeMaximal.gauge M (p+1)
  have zero : WeakGaugeGraph.read P' 0 =ᵐ[volume] WeakGaugeGraph.read A' 0 :=
    (WeakGaugeGraph.read_zero P').trans (WeakGaugeGraph.read_zero A').symm
  change (_,_) ∈ (WeakGaugeGraph.maximal _ _).graph at cycle ⊢
  rw [WeakGaugeGraph.maximal_graph] at cycle ⊢
  exact WeakExteriorDolbeault.congr_ae isOpen_univ cycle (a.mono fun _ h _ => h) (zero.mono fun _ h _ => h)

#print axioms flatten_cycle
end ADMath.FlatProjectiveInput
