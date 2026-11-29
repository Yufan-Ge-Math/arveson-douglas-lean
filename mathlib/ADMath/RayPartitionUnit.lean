import ADMath.RayTransportEquiv
import ADMath.SinglePatchParametrix

/-! The finite projective partition reconstructs every actual Hilbert
input after the localized pieces have been carried to one reference chart. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayPartitionUnit
open RayResolution ProjectiveInvariance RayChartPair RayHilbertSection RayHilbertHorizontal RayTransportEquiv
open RayHilbertTransport RayChartIsometry ProjectiveCochainSections ProjectiveCurvature ProjectiveMeasure
open ProjectiveTransitionGerm ProjectiveCutoffs ProjectiveGluingEstimate CenteredFrames FixedAffinePartition
open AlternatingGram
variable {s j : ℕ}

def coordinates (M : Model s) {V : Unitary s} (B : FrameAt M V j) (p : ℕ) (u : Space M B p) :=
  FlatProjectiveInput.coeffs (ProjectiveMaximal.actual p (Order M j) M.positive B.orth) u

theorem raw_scalar (M : Model s) {V : Unitary s} (B : FrameAt M V j) (p : ℕ) (χ : Z s → ℂ)
    {g u : Space M B p} (h : coordinates M B p g=ᵐ[volume] fun z => χ z • coordinates M B p u z) :
    ∀ᵐ z ∂volume, ∀ J, read M B p g z J=χ z • read M B p u z J := by
  filter_upwards [h] with z hz J
  change B.A.symm (fun m => ProjectiveMaximal.component p J m (coordinates M B p g z)) = _
  rw [hz]
  change B.A.symm (fun m => ProjectiveMaximal.component p J m (χ z • coordinates M B p u z))=_
  simp only [map_smul]
  exact B.A.symm.map_smul _ _

theorem transport_scalar (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j)
    (p : ℕ) (χ : Z s → ℂ) {g u : Space M B p}
    (h : coordinates M B p g=ᵐ[volume] fun z => χ z • coordinates M B p u z) :
    ∀ᵐ z ∂volume, ∀ J : Face s p, read M A p (transport M U V A B p g) z J.val =
      χ (transitionMap U V z) • read M A p (transport M U V A B p u) z J.val := by
  filter_upwards [read_transport M U V A B p g,read_transport M U V A B p u,
    (preserves_null U V).ae (raw_scalar M B p χ h)] with z a b c J
  rw [a J,b J]
  simp_rw [c]
  exact congrFun (act_smul p _ U V z _ _) J

theorem returned (M : Model s) (V : Unitary s) (A : FrameAt M V j) (p : ℕ)
    (F : Finset (Base s)) (a : F) (B : FrameAt M (centered a) j) (v : Space M A p)
    (g : Space M B p) (hg : coordinates M B p g=ᵐ[volume] fun z =>
      cutAt F a z • coordinates M B p (transport M (centered a) V B A p v) z) :
    ∀ᵐ z ∂volume, ∀ J : Face s p, read M A p (transport M V (centered a) A B p g) z J.val =
      (partition F radius a (point V z):ℂ) • read M A p v z J.val := by
  have h := transport_scalar M V (centered a) A B p (cutAt F a) hg
  rw [transport_comp,transport_self] at h
  have ov := (equivalent_volume s).1.ae_le (ae_overlap V (centered a))
  filter_upwards [h,ov] with z hz hy J
  rw [hz J]
  simp only [cutAt,chartCut,show MovingTensorNorm.chart (centered a) (transitionMap V (centered a) z)=point V z
    from same_point V (centered a) hy]

theorem read_sum {ι : Type*} (M : Model s) {V : Unitary s} (A : FrameAt M V j) (p : ℕ)
    (I : Finset ι) (u : ι → Space M A p) :
    ∀ᵐ z ∂volume, ∀ J, read M A p (∑ i∈I, u i) z J=∑ i∈I, read M A p (u i) z J := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using RayMaximalGraph.read_zero M V j p A
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [read_add M A p (u i) (∑ l∈I,u l),ih] with z h e J
    rw [h,e]

theorem sum_cutoff (M : Model s) (V : Unitary s) (A : FrameAt M V j) (p : ℕ)
    (F : Finset (Base s)) (unit : ∀ x, ∑ a∈F, partition F radius a x=1)
    (B : (a : F) → FrameAt M (centered a) j) (v : Space M A p) (g : (a : F) → Space M (B a) p)
    (hg : ∀ a, coordinates M (B a) p (g a)=ᵐ[volume] fun z =>
      cutAt F a z • coordinates M (B a) p (transport M (centered a) V (B a) A p v) z) :
    (∑ a : F, transport M V (centered a) A (B a) p (g a))=v := by
  apply sep M A p
  filter_upwards [read_sum M A p Finset.univ (fun a : F => transport M V (centered a) A (B a) p (g a)),
    eventually_all.mpr (fun a : F => returned M V A p F a (B a) v (g a) (hg a))] with z h e J
  rw [h]
  simp_rw [e]
  rw [←Finset.sum_smul]
  have realUnit : (∑ a : F, partition F radius a (point V z))=1 := by
    exact (Finset.sum_coe_sort F (fun a => partition F radius a (point V z))).trans (unit _)
  have complexUnit : (∑ a : F, (partition F radius a (point V z):ℂ))=1 := by exact_mod_cast realUnit
  rw [complexUnit,one_smul]

#print axioms sum_cutoff
end ADMath.RayPartitionUnit
