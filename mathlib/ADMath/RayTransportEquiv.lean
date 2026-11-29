import ADMath.RayHilbertTransport
import ADMath.RayMaximalGraph

/-! Unitary chart identifications of the physical Hilbert spaces. These
respect scalar multiplication, finite sums and the affine chart cocycle. -/
noncomputable section
open Matrix Set MeasureTheory
open scoped Topology ComplexConjugate ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayTransportEquiv
open ProjectiveCochainSections ProjectiveInvariance ProjectiveCurvature RayChartTransition
open RayChartIsometry RayHilbertTransport RayChartPair RayResolution RayHilbertSection RayHilbertHorizontal
open AlternatingGram CompoundJacobian SmoothExteriorPullback ProjectiveLineTransition RayLocalFrames
open ProjectiveTransitionGerm
variable {s j p q : ℕ}

theorem self_map (U : Unitary s) : transitionMap U U=id := by
  funext z
  let hz : z∈overlapSet U U := overlap_of_point ⟨z,rfl⟩
  have e := congrArg (inverseChart U) (same_point U U hz)
  simpa only [inverse_point] using e

theorem self_factor (U : Unitary s) (k : ℕ) (z : Z s) : factor k (U.trans U.symm) z=1 := by
  have e : ProjectiveAtlas.numerator (U.trans U.symm) 0 z=1 := by
    change U.symm (U (MovingTensorNorm.affineVec z)) 0=1
    rw [U.symm_apply_apply]; rfl
  simp only [factor,e,one_pow]

theorem pull_one (p : ℕ) : pull p (1 : Matrix (Fin s) (Fin s) ℂ)=1 := by
  ext K J
  have e := ordered_row (0:Z s) J K
  have eq : ((1:Matrix (Fin s) (Fin s) ℂ).submatrix (order J) (order K)).det =
      alternates (0:Z s) (fun i => some (order J i)) K := by
    apply congrArg Matrix.det
    ext i l
    rfl
  simp only [pull,eq,e,Matrix.one_apply]
  by_cases h : K=J
  · subst K; simp
  · rw [if_neg h,if_neg (Ne.symm h),map_zero]

theorem act_self (p k : ℕ) (U : Unitary s) (z : Z s) (v : Face s p → Fin q → ℂ) :
    act p k U U z v = v := by
  have eq : jac (transitionMap U U) z=1 := by
    ext i l
    rw [self_map]
    simp only [jac,fderiv_id,ContinuousLinearMap.id_apply,Pi.single_apply,Matrix.one_apply,eq_comm]
  funext K
  rw [act,combine,self_factor,eq,pull_one,one_smul]
  simp [Matrix.one_apply,ite_smul]

theorem act_add (p k : ℕ) (U V : Unitary s) (z : Z s) (v w : Face s p → Fin q → ℂ) :
    act p k U V z (v+w)=act p k U V z v + act p k U V z w := by
  funext J; simp only [act,combine,Pi.add_apply,smul_add,Finset.sum_add_distrib]

theorem act_smul (p k : ℕ) (U V : Unitary s) (z : Z s) (a : ℂ) (v : Face s p → Fin q → ℂ) :
    act p k U V z (a • v)=a • act p k U V z v := by
  funext J
  simp only [act,combine,Pi.smul_apply,smul_comm _ a,←Finset.smul_sum]

theorem off_degree (M : Model s) {V : Unitary s} (B : FrameAt M V j) (p : ℕ) (v : Space M B p)
    (z : Z s) {J : KahlerForm.Face s} (ne : J.card≠p) : read M B p v z J=0 := by
  change B.A.symm (unpack p (ProjectiveHilbertGauge.coeff p (Order M j) M.r B.P v z) J)=0
  have e : unpack p (ProjectiveHilbertGauge.coeff p (Order M j) M.r B.P v z) J=0 := by
    funext i; simp [unpack,ProjectiveMaximal.component,ne]
  rw [e,map_zero]

theorem sep (M : Model s) {V : Unitary s} (B : FrameAt M V j) (p : ℕ) {v w : Space M B p}
    (h : ∀ᵐ z ∂volume, ∀ J : Face s p, read M B p v z J.val=read M B p w z J.val) : v=w := by
  apply RayMaximalGraph.read_ext M V j p B
  filter_upwards [h] with z hz J
  by_cases n : J.card=p
  · exact hz ⟨J,n⟩
  · rw [off_degree M B p v z n,off_degree M B p w z n]

theorem transport_self (M : Model s) (U : Unitary s) (A : FrameAt M U j) (p : ℕ) (w : Space M A p) :
    transport M U U A A p w=w := by
  apply sep M A p
  filter_upwards [read_transport M U U A A p w] with z hz J
  rw [hz J,act_self,self_map,id_eq]

theorem transport_comp (M : Model s) (W U V : Unitary s) (C : FrameAt M W j) (A : FrameAt M U j)
    (B : FrameAt M V j) (p : ℕ) (u : Space M B p) :
    transport M W U C A p (transport M U V A B p u) = transport M W V C B p u := by
  apply sep M C p
  have ou : ∀ᵐ z ∂volume, z∈overlapSet W U := (equivalent_volume s).1.ae_le (ae_overlap W U)
  have ov : ∀ᵐ z ∂volume, z∈overlapSet U V := (equivalent_volume s).1.ae_le (ae_overlap U V)
  filter_upwards [read_transport M W U C A p _,(preserves_null W U).ae (read_transport M U V A B p u),
    read_transport M W V C B p u,ou,(preserves_null W U).ae ov] with z h1 h2 h3 hz hy J
  rw [h1 J,h3 J]
  simp_rw [h2]
  rw [←compose_point W U V hz hy,act_comp p _ W U V hz hy]

theorem read_add (M : Model s) {V : Unitary s} (B : FrameAt M V j) (p : ℕ) (u v : Space M B p) :
    ∀ᵐ z ∂volume, ∀ J, read M B p (u+v) z J=read M B p u z J+read M B p v z J := by
  filter_upwards [WeakGaugeGraph.read_add (ProjectiveMaximal.actual p (Order M j) M.positive B.orth) u v] with z hz J
  change B.A.symm (WeakGaugeGraph.read (ProjectiveMaximal.actual p (Order M j) M.positive B.orth) (u+v) z J)=_
  rw [hz,Pi.add_apply,Pi.add_apply,map_add]
  rfl

theorem read_smul (M : Model s) {V : Unitary s} (B : FrameAt M V j) (p : ℕ) (c : ℂ) (u : Space M B p) :
    ∀ᵐ z ∂volume, ∀ J, read M B p (c • u) z J=c • read M B p u z J := by
  filter_upwards [WeakGaugeGraph.read_smul (ProjectiveMaximal.actual p (Order M j) M.positive B.orth) c u] with z hz J
  change B.A.symm (WeakGaugeGraph.read (ProjectiveMaximal.actual p (Order M j) M.positive B.orth) (c • u) z J)=_
  rw [hz,Pi.smul_apply,Pi.smul_apply,map_smul]
  rfl

theorem transport_add (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j)
    (p : ℕ) (w v : Space M B p) :
    transport M U V A B p (w+v)=transport M U V A B p w+transport M U V A B p v := by
  apply sep M A p
  filter_upwards [read_transport M U V A B p _,read_add M A p _ _,
    (preserves_null U V).ae (read_add M B p w v),read_transport M U V A B p w,
    read_transport M U V A B p v] with z h a b e f J
  rw [h J,a J.val,e J,f J]
  simp_rw [b]
  exact congrFun (act_add p _ U V z _ _) J

theorem transport_smul (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j)
    (p : ℕ) (c : ℂ) (w : Space M B p) :
    transport M U V A B p (c • w)=c • transport M U V A B p w := by
  apply sep M A p
  filter_upwards [read_transport M U V A B p _,read_smul M A p c _,(preserves_null U V).ae (read_smul M B p c w),
    read_transport M U V A B p w] with z h a b e J
  rw [h J,a J.val,e J]
  simp_rw [b]
  exact congrFun (act_smul p _ U V z c _) J

def equiv (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j)
    (p : ℕ) : Space M B p ≃ₗᵢ[ℂ] Space M A p where
  toFun := transport M U V A B p
  invFun := transport M V U B A p
  left_inv w := (transport_comp M V U V B A B p w).trans (transport_self M V B p w)
  right_inv w := (transport_comp M U V U A B A p w).trans (transport_self M U A p w)
  map_add' := transport_add M U V A B p
  map_smul' := transport_smul M U V A B p
  norm_map' := norm_transport M U V A B p

#print axioms equiv
#print axioms transport_comp
end ADMath.RayTransportEquiv
