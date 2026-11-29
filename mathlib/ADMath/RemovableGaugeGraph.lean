import ADMath.WeakGaugeGraph
import ADMath.HyperplaneRemovability

/-! In a locally nondegenerate continuous frame the maximal Hilbert graph is
already determined by tests away from a coordinate hyperplane. -/
noncomputable section
open Set MeasureTheory
namespace ADMath.RemovableGaugeGraph
open WeakGaugeGraph WeakExteriorDolbeault
variable {s q : ℕ}
variable {E F E' F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
variable (A : Gauge (s+1) q E F) (B : Gauge (s+1) q E' F')

theorem local_square (u : Space A) (J : KahlerForm.Face (s+1)) (m : Fin q)
    {K : Set (ProjectiveCurvature.Z (s+1))} (hK : IsCompact K) :
    MemLp (fun z => read A u z J m) 2 (volume.restrict K) := by
  have h := HilbertGauge.decode_locallySquare volume A.encode A.inverse A.continuous_inverse u hK
  apply MemLp.of_le_mul h ((A.coord J m).continuous.comp_aestronglyMeasurable h.1)
  exact Filter.Eventually.of_forall (fun z => (A.coord J m).le_opNorm _)

theorem determines_graph (i : Fin (s+1)) (u : Space A) (v : Space B) :
    (u,v) ∈ graph A B ↔ HasWeakOn {z | z i ≠ 0} (read A u) (read B v) := by
  change HasWeakOn univ (read A u) (read B v) ↔ _
  constructor
  · exact fun h => restrict h (subset_univ _)
  · intro h
    apply HyperplaneRemovability.removable i (read_loc A u) (read_loc B v)
    · exact fun J m K _ hc => local_square A u J m hc
    · simpa using h

#print axioms determines_graph
end ADMath.RemovableGaugeGraph
