import ADMath.RayChartTransition

/-! Pointwise change of orthonormal coefficient frame, line frame and
exterior affine coordinates on the whole overlap of two projective charts. -/
noncomputable section
open Matrix Set Filter MeasureTheory
open scoped Topology ComplexConjugate ContDiff ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayChartIsometry
open RayChartTransition ProjectiveCochainSections ProjectiveCurvature AlternatingGram CompoundJacobian
open SmoothExteriorPullback RayLocalFrames ProjectiveLineTransition ProjectiveInvariance RayChartPair
open RayResolution RayHilbertSection RayHilbertHorizontal ProjectiveHilbertGauge ProjectiveFormGreen
open CenteredFrames ProjectiveMeasure ProjectiveChordal ResolutionEmbedding
variable {s p q j : ℕ}

def combine (a : ℂ) (Q : Matrix (Face s p) (Face s p) ℂ) (v : Face s p → Fin q → ℂ)
    (K : Face s p) := a • ∑ J : Face s p, Q K J • v J

theorem combine_comp (a b : ℂ) (Q R : Matrix (Face s p) (Face s p) ℂ)
    (v : Face s p → Fin q → ℂ) :
    combine a Q (combine b R v)=combine (a*b) (Q*R) v := by
  ext K i
  simp only [combine,Matrix.mul_apply,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

def act (p k : ℕ) (U V : Unitary s) (z : Z s) (v : Face s p → Fin q → ℂ) :=
  combine (factor k (U.trans V.symm) z) (pull p (jac (transitionMap U V) z)) v

theorem act_comp (p k : ℕ) (W U V : Unitary s) {x : Z s} (hx : x∈overlapSet W U)
    (hy : transitionMap W U x∈overlapSet U V) (v : Face s p → Fin q → ℂ) :
    act p k W U x (act p k U V (transitionMap W U x) v)=act p k W V x v := by
  unfold act
  rw [combine_comp,←compose_factor k W U V hx,←pull_mul,←compose_jac W U V hx hy]

abbrev Coeff (s p q : ℕ) := EuclideanSpace ℂ (Cols s q p)

def raw (M : Model s) {V : Unitary s} (B : FrameAt M V j) (p : ℕ) (v : Coeff s p (M.rank (j+1)))
    (J : Face s p) := B.A.symm (unpack p v J.val)

def pack (M : Model s) {V : Unitary s} (B : FrameAt M V j) (p : ℕ) (v : Face s p → Fin (M.rank (j+1)) → ℂ) :
    Coeff s p (M.rank (j+1)) :=
  (WithLp.equiv 2 _).symm (fun i => B.A (v ((enc s p (M.rank (j+1))).symm i).1) ((enc s p (M.rank (j+1))).symm i).2)

theorem raw_pack (M : Model s) {V : Unitary s} (B : FrameAt M V j) (p : ℕ) (v : Face s p → Fin (M.rank (j+1)) → ℂ) :
    raw M B p (pack M B p v)=v := by
  funext J
  change B.A.symm (unpack p _ J.val)=_
  have e : unpack p (pack M B p v) J.val=B.A (v J) := by
    ext i; rw [unpack_on]
    simp only [pack,WithLp.equiv_symm_pi_apply,Equiv.symm_apply_apply]
  rw [e,B.A.symm_apply_apply]

def energy (M : Model s) {V : Unitary s} (B : FrameAt M V j) (p : ℕ) (z : Z s)
    (v : Coeff s p (M.rank (j+1))) :=
  (formPair (formMetric p (twistedGram (Order M j) M.r B.P)) z v v).re

theorem from_origin (M : Model s) (W V : Unitary s) (B : FrameAt M V j) (p : ℕ)
    {z : Z s} (hz : (0:Z s)∈overlapSet W V) (tr : transitionMap W V 0=z) (v : Coeff s p (M.rank (j+1))) :
    energy M B p z v = ∑ K : Face s p, MovingTensorNorm.tensorEnergy M.r
      (assemble (embed M.B j) (act p (Order M j) W V 0 (raw M B p v) K)) (point V z) := by
  let a := factor (Order M j) (W.trans V.symm) 0
  let Q := pull p (jac (transitionMap W V) 0)
  have hQ : Q.conjTranspose * Q=minorGram z := tr ▸ exterior_gram p W V hz
  have ha : conj a*a=lineMetric (Order M j) z := tr ▸ line_factor W V hz (Order M j)
  have e := pair_eq (Order M j) M.r B.P z a Q hQ ha (unpack p v)
  rw [pack_unpack] at e
  apply e.trans
  apply Finset.sum_congr rfl
  intro K _
  rw [←B.sq]
  simp only [act,combine,raw,map_smul,map_sum,LinearEquiv.apply_symm_apply]
  rfl

def changeCoordinates (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j) (p : ℕ)
    (z : Z s) (v : Coeff s p (M.rank (j+1))) : Coeff s p (M.rank (j+1)) :=
  pack M A p (act p (Order M j) U V z (raw M B p v))

theorem energy_change (M : Model s) (U V : Unitary s) (A : FrameAt M U j) (B : FrameAt M V j) (p : ℕ)
    {z : Z s} (hz : z∈overlapSet U V) (v : Coeff s p (M.rank (j+1))) :
    energy M A p z (changeCoordinates M U V A B p z v)=energy M B p (transitionMap U V z) v := by
  let W := centered (point U z)
  have c : point W 0=point U z := (center_chart_zero _).trans (centered_at _)
  have hu : (0:Z s)∈overlapSet W U := overlap_of_point (c ▸ ⟨_,rfl⟩)
  have hw : transitionMap W U 0=z := by
    have e := congrArg (inverseChart U) ((same_point W U hu).trans c)
    simpa only [inverse_point] using e
  have hz' : transitionMap W U 0∈overlapSet U V := hw ▸ hz
  have c' := c.trans (same_point U V hz).symm
  have hv : (0:Z s)∈overlapSet W V := overlap_of_point ⟨_,c'.symm⟩
  have hw' : transitionMap W V 0=transitionMap U V z := (compose_point W U V hu hz').trans (congrArg _ hw)
  rw [from_origin M W U A p hu hw,from_origin M W V B p hv hw',changeCoordinates,raw_pack,same_point U V hz]
  have comp := act_comp p (Order M j) W U V hu hz' (raw M B p v)
  rw [hw] at comp
  rw [comp]

#print axioms energy_change
end ADMath.RayChartIsometry
