import ADMath.RayWeakChange
import ADMath.RayHilbertTransport
import ADMath.RayMaximalGraph
import ADMath.AffineHyperplane

/-! Weak Dolbeault covariance for the actual Hilbert spaces on unitary charts. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayTransportGraph
open ProjectiveCochainSections ProjectiveCurvature AlternatingGram ProjectiveInvariance
open RayChartPair RayResolution RayHilbertSection RayHilbertHorizontal RayHilbertTransport
open ProjectiveHilbertGauge ProjectiveFormGreen CompactDolbeaultApprox ProjectiveTransitionGerm
variable {s j : ℕ}
local instance (ι : Type*) [Fintype ι] : MeasurableSpace (EuclideanSpace ℂ ι) := borel _
local instance (ι : Type*) [Fintype ι] : BorelSpace (EuclideanSpace ℂ ι) := ⟨rfl⟩

theorem local_square (M : Model s) {V : Unitary s} (B : FrameAt M V j) (p : ℕ) (u : Space M B p) :
    LocalSquare (read M B p u) := by
  intro K hK J m
  let G := fun z => lin (gauge p (Order M j) M.r B.P z)
  let L := fun z => lin (decoder p (Order M j) M.r B.P z)
  have dec := HilbertGauge.decode_locallySquare volume G L
    (continuous_lin.comp (continuous_decoder p (Order M j) M.positive B.orth)) u hK
  let S := ContinuousLinearMap.pi (fun i : Fin (M.rank (j+1)) => ProjectiveMaximal.component p J i)
  let A := B.A.symm.toLinearMap.toContinuousLinearMap
  let P := (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (M.rank (j+1)) => ℂ) m).comp (A.comp S)
  exact dec.of_le_mul (P.continuous.comp_aestronglyMeasurable dec.1)
    (.of_forall fun z => P.le_opNorm _)

theorem read_off (M : Model s) {V : Unitary s} (B : FrameAt M V j) (p : ℕ) (u : Space M B p)
    (z : Z s) (J : KahlerForm.Face s) (h : J.card ≠ p) : read M B p u z J = 0 := by
  change B.A.symm (unpack p _ J) = 0
  have zero (v : EuclideanSpace ℂ (Cols s (M.rank (j+1)) p)) : unpack p v J=0 := by
    funext m
    simp [unpack,ProjectiveMaximal.component,h]
  rw [zero,map_zero]

theorem read_line (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j)
    (p : ℕ) (u : Space M B p) :
    read M A p (transport M U V A B p u) =ᵐ[volume] RayWeakChange.lineAct p (Order M j) U V (read M B p u) := by
  filter_upwards [read_transport M U V A B p u] with z hz
  funext J
  by_cases h : J.card=p
  · exact (hz ⟨J,h⟩).trans (RayWeakChange.face_formula p (Order M j) U V (read M B p u) z ⟨J,h⟩).symm
  · rw [read_off M A p _ z J h]
    funext m
    simp [RayWeakChange.lineAct,WeakExteriorDolbeault.multiply,WeakProjectivePullback.act,h]

theorem overlap (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j)
    (p : ℕ) {u : Space M B p} {v : Space M B (p+1)}
    (h : (u,v) ∈ (ProjectiveMaximal.dbar p (Order M j) M.positive B.orth).graph) :
    WeakExteriorDolbeault.HasWeakOn (overlapSet U V)
      (read M A p (transport M U V A B p u)) (read M A (p+1) (transport M U V A B (p+1) v)) := by
  apply WeakExteriorDolbeault.congr_ae (open_overlap U V) (RayWeakChange.with_line p (Order M j) U V
    ((RayMaximalGraph.graph_iff M V j p B u v).mp h) (local_square M B p u) (local_square M B (p+1) v))
  · exact (read_line M U V A B p u).symm.mono fun _ hz _ => hz
  · exact (read_line M U V A B (p+1) v).symm.mono fun _ hz _ => hz

/-- Every projective overlap is the complement of the zero set of a
nontrivial affine functional, including the case of a constant denominator. -/
theorem affine_overlap (U V : Unitary s) : ∃ (a : ℂ) (b : Fin s → ℂ), (a≠0 ∨ b≠0) ∧
    overlapSet U V={z : Z s | a+∑ i,b i*z i≠0} := by
  classical
  let W := U.trans V.symm
  let e := fun i : Fin (s+1) => EuclideanSpace.single i (1:ℂ)
  let a := W (e 0) 0
  let b := fun i : Fin s => W (e i.succ) 0
  have sum_at (f : Fin s → SphereMoments.Space s) (k : Fin (s+1)) :
      (∑ i, f i) k=∑ i,(f i) k := map_sum (EuclideanSpace.proj (𝕜:=ℂ) k) f Finset.univ
  have repr (z : Z s) : MovingTensorNorm.affineVec z = e 0+∑ i : Fin s,z i • e i.succ := by
    ext k
    cases k using Fin.cases with
    | zero =>
      have ne (i : Fin s) : (0 : Fin (s+1))≠i.succ := Ne.symm (Fin.succ_ne_zero i)
      simp [e,MovingTensorNorm.affineVec,EuclideanSpace.single_apply,PiLp.add_apply,sum_at,PiLp.smul_apply,ne]
    | succ k => simp [e,MovingTensorNorm.affineVec,EuclideanSpace.single_apply,PiLp.add_apply,sum_at,PiLp.smul_apply,ite_mul,mul_ite]
  have denom (z : Z s) : ProjectiveAtlas.numerator W 0 z=a+∑ i,b i*z i := by
    change W (MovingTensorNorm.affineVec z) 0=_
    rw [repr,map_add,map_sum]
    simp only [a,b,PiLp.add_apply,sum_at,map_smul,PiLp.smul_apply,smul_eq_mul,mul_comm]
  have eq : overlapSet U V={z : Z s | a+∑ i,b i*z i≠0} := Set.ext (fun z => by
    change ProjectiveAtlas.numerator W 0 z≠0 ↔ _
    rw [denom]; rfl)
  refine ⟨a,b,?_,eq⟩
  by_cases ha : a=0
  · right
    intro hb
    have ae : ∀ᵐ z ∂volume, z∈overlapSet U V := (equivalent_volume s).1.ae_le (ae_overlap U V)
    obtain ⟨z,hz'⟩ := ae.exists
    rw [eq] at hz'
    simp [ha,hb] at hz'
  · exact Or.inl ha

theorem local_integrable {q : ℕ} {f : ExteriorDolbeault.Field s q} (hf : LocalSquare f) :
    WeakExteriorDolbeault.Loc univ f := by
  intro J m
  apply locallyIntegrableOn_univ.mpr
  apply locallyIntegrable_iff.mpr
  intro K hK
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (hf K hK J m).integrable (by norm_num)

/-- Unitary changes of affine chart transport the entire maximal Hilbert
graph, including tests meeting the exceptional hyperplane. -/
theorem global_graph (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j)
    (p : ℕ) {u : Space M B p} {v : Space M B (p+1)}
    (h : (u,v) ∈ (ProjectiveMaximal.dbar p (Order M j) M.positive B.orth).graph) :
    (transport M U V A B p u, transport M U V A B (p+1) v) ∈
      (ProjectiveMaximal.dbar p (Order M j) M.positive A.orth).graph := by
  rw [RayMaximalGraph.graph_iff]
  obtain ⟨a,b,hb,eq⟩ := affine_overlap U V
  let src := local_square M A p (transport M U V A B p u)
  let dst := local_square M A (p+1) (transport M U V A B (p+1) v)
  apply AffineHyperplane.removable a b hb (local_integrable src) (local_integrable dst)
    (fun J m K _ hc => src K hc J m)
  rw [univ_inter,←eq]
  exact overlap M U V A B p h

#print axioms global_graph
#print axioms affine_overlap
#print axioms overlap
end ADMath.RayTransportGraph
