import ADMath.RayPartitionUnit
import ADMath.FiniteAtlasCorrection

/-! Assemble the actual localized projective Hilbert triples in a
common affine reference chart. The scalar cutoff pieces reconstruct the
datum exactly; the signed residuals are controlled before summing. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayPatchAssembly
open RayResolution ProjectiveInvariance RayChartPair RayHilbertSection RayHilbertHorizontal RayTransportEquiv
open RayHilbertTransport RayPartitionUnit RayChartIsometry ProjectiveCochainSections ProjectiveCurvature ProjectiveMeasure
open ProjectiveCutoffs CenteredFrames FixedAffinePartition FiniteAtlasCorrection
variable {s j : ℕ}

abbrev differential (M : Model s) {V : Unitary s} (B : FrameAt M V j) (p : ℕ) :=
  ProjectiveMaximal.dbar p (Order M j) M.positive B.orth

def Preserves (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j) (p : ℕ) : Prop :=
  ∀ {u : Space M B p} {v : Space M B (p+1)}, (u,v)∈(differential M B p).graph →
    (transport M U V A B p u,transport M U V A B (p+1) v)∈(differential M A p).graph

def LocalPatch (M : Model s) (p : ℕ) (F : Finset (Base s)) (a : F) (B : FrameAt M (centered a) j)
    (c : ℝ) : Prop := ∀ w : Space M B (p+1), (w,0)∈(differential M B (p+1)).graph →
    ∃ u : Space M B p, ∃ g e : Space M B (p+1),
      (u,g+e)∈(differential M B p).graph ∧
      coordinates M B (p+1) g=ᵐ[volume] (fun z => cutAt F a z • coordinates M B (p+1) w z) ∧
      ‖u‖≤c*M.r*‖w‖ ∧ ‖e‖≤c*M.r*‖w‖

set_option maxHeartbeats 1300000 in
theorem pieces (M : Model s) (V : Unitary s) (A : FrameAt M V j) (p : ℕ)
    (F : Finset (Base s)) (unit : ∀ x, ∑ a∈F, partition F radius a x=1)
    (B : (a : F) → FrameAt M (centered a) j) (c : F → ℝ)
    (incoming : ∀ a : F, Preserves M (centered a) V (B a) A (p+1))
    (outgoing : ∀ a : F, Preserves M V (centered a) A (B a) p)
    (patch : ∀ a, LocalPatch M p F a (B a) (c a))
    (v : Space M A (p+1)) (hv : (v,0)∈(differential M A (p+1)).graph) :
    Pieces (differential M A p) c M.r v := by
  let w := fun a : F => transport M (centered a) V (B a) A (p+1) v
  have closed (a : F) : (w a,0)∈(differential M (B a) (p+1)).graph := by
    have h := incoming a hv
    have hz : transport M (centered a) V (B a) A (p+1+1) 0=0 := (equiv M (centered a) V (B a) A (p+1+1)).map_zero
    rwa [hz] at h
  choose u g e hgraph hg h₁ h₂ using fun a => patch a (w a) (closed a)
  refine ⟨fun a => transport M V (centered a) A (B a) (p+1) (g a),sum_cutoff M V A (p+1) F unit B v g hg,?_⟩
  intro a
  refine ⟨transport M V (centered a) A (B a) p (u a),transport M V (centered a) A (B a) (p+1) (e a),?_,?_,?_⟩
  · have h := outgoing a (u:=u a) (v:=g a+e a) (hgraph a)
    rwa [transport_add M V (centered a) A (B a) (p+1) (g a) (e a)] at h
  · apply (norm_transport M V (centered a) A (B a) p (u a)).trans_le
    simpa only [w,norm_transport M (centered a) V (B a) A (p+1) v] using h₁ a
  · apply (norm_transport M V (centered a) A (B a) (p+1) (e a)).trans_le
    simpa only [w,norm_transport M (centered a) V (B a) A (p+1) v] using h₂ a

theorem enumerate_pieces {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (A : E →ₗ.[ℂ] V) {ι : Type*} [Fintype ι]
    (c : ι → ℝ) {r : ℝ} {x : V} (h : Pieces A c r x) :
    Pieces A (c ∘ (Fintype.equivFin ι).symm) r x := by
  obtain ⟨g,eq,p⟩ := h
  refine ⟨g ∘ (Fintype.equivFin ι).symm,?_,fun i => p _⟩
  exact ((Fintype.equivFin ι).symm.sum_comp g).trans eq

#print axioms pieces
end ADMath.RayPatchAssembly
