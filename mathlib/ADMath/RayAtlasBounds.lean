import ADMath.RayPatchAssembly
import ADMath.RayUniformPatches
import ADMath.RayTransportGraph

/-! All finite-atlas constants and local estimates supplied by the
penalized affine inverse, assembled using the projective graph change. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayAtlasBounds
open RayResolution ProjectiveInvariance RayChartPair RayHilbertSection RayHilbertHorizontal RayTransportEquiv
open RayPatchAssembly RayUniformPatches RayCorrection ProjectiveCurvature ProjectiveMeasure
open CenteredFrames FixedAffinePartition FiniteAtlasCorrection CenteredGluing
variable {s : ℕ}

def AllCharts (s : ℕ) : Prop := ∀ (M : Model s) (U V : Unitary s) (j : ℕ)
  (A : FrameAt M U j) (B : FrameAt M V j) (p : ℕ), Preserves M U V A B p

theorem of_preserves (D : ℕ) (change : AllCharts s) : ChartBounds s D := by
  classical
  obtain ⟨R,C,r0,c0,N,uniform⟩ := RayUniformPatches.uniform s D
  refine ⟨R,C,r0,c0,N,?_⟩
  intro M hD hN hr _ j hj
  obtain ⟨F,c,_,cost,unit,localData⟩ := uniform M hD hN hr j hj
  let V := standard s
  let A := selected M V (j+1) hj
  let B := fun a : F => selected M (centered a) (j+1) hj
  let c' := fun _ : F => c
  let e := (Fintype.equivFin F).symm
  refine ⟨Fintype.card F,c' ∘ e,((e.sum_comp c').trans_le cost),?_⟩
  intro v cycle
  apply enumerate_pieces (differential M A j) c'
  exact pieces M V A j F unit B c' (fun a => change M (centered a) V _ (B a) A (j+1))
    (fun a => change M V (centered a) _ A (B a) j) (fun a => localData a (B a)) v cycle

theorem all_charts (s : ℕ) : AllCharts s := by
  intro M U V j A B p u v h
  exact RayTransportGraph.global_graph M U V A B p h

theorem bounds (s D : ℕ) : ChartBounds s D := of_preserves D (all_charts s)

#print axioms bounds
#print axioms of_preserves
end ADMath.RayAtlasBounds
