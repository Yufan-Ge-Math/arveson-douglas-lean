import ADMath.RayHorizontal

/-! Bounded horizontal action on the physical Hilbert spaces of projective
forms. The exterior degree and line twist are tracked separately. -/
noncomputable section
open Matrix Set Metric Filter MeasureTheory MvPolynomial
open scoped Topology ContDiff ENNReal NNReal InnerProductSpace ComplexConjugate ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayHilbertHorizontal
open ProjectiveCurvature ProjectiveFormGreen ProjectiveHilbertGauge ProjectiveChartVolume ProjectiveChartTransport
open RayChartPair RayResolution RayUniformRadii RayCochainTower RayGluedIntegral RayPrecorrection RayHilbertSection
open ProjectiveCochainSections ProjectiveCochainTower ShrinkingCochains ProjectiveInvariance ProjectiveMeasure
open ExteriorDolbeault GluedDolbeault CenteredFrames AlternatingGram ProjectiveChordal
variable {s : ℕ}
local instance (ι : Type*) [Fintype ι] : MeasurableSpace (EuclideanSpace ℂ ι) := borel _
local instance (ι : Type*) [Fintype ι] : BorelSpace (EuclideanSpace ℂ ι) := ⟨rfl⟩

abbrev Space (M : Model s) {V : Unitary s} {j : ℕ} (B : FrameAt M V j) (p : ℕ) :=
  ProjectiveHilbertGauge.Space s (M.D+j) (M.rank (j+1)) p (Order M j) M.r B.P

def read (M : Model s) {V : Unitary s} {j : ℕ} (B : FrameAt M V j) (p : ℕ) (u : Space M B p)
    (z : Z s) (J : KahlerForm.Face s) :=
  B.A.symm (WeakGaugeGraph.read (ProjectiveMaximal.actual p (Order M j) M.positive B.orth) u z J)

def bottom (M : Model s) (B : FrameAt M (CenteredGluing.standard s) 0) (u : Space M B 0) (z : Z s) :=
  read M B 0 u z ∅

theorem bottom_def (M : Model s) (B : FrameAt M (CenteredGluing.standard s) 0)
    (u : Space M B 0) (z : Z s) :
    bottom M B u z = B.A.symm (fun i => coeff 0 (Order M 0) M.r B.P u z (enc s 0 (M.rank 1) (⟨∅,rfl⟩,i))) := by
  rfl

def unpack (p : ℕ) {q : ℕ} (v : EuclideanSpace ℂ (Cols s q p)) : Form s q :=
  fun J m => ProjectiveMaximal.component p J m v

theorem unpack_on {p q : ℕ} (v : EuclideanSpace ℂ (Cols s q p)) (J : Face s p) (i : Fin q) :
    unpack p v J.val i = v (enc s p q (J,i)) := by simp [unpack,ProjectiveMaximal.component,J.property]

theorem pack_unpack (p : ℕ) {q : ℕ} (v : EuclideanSpace ℂ (Cols s q p)) : flatten p (unpack p v)=v := by
  ext i
  obtain ⟨⟨J,m⟩,rfl⟩ := (enc s p q).surjective i
  change unpack p v ((enc s p q).symm ((enc s p q) (J,m))).1.val ((enc s p q).symm ((enc s p q) (J,m))).2 = _
  rw [Equiv.symm_apply_apply,unpack_on]

theorem unpack_flatten {p q : ℕ} {v : Form s q} (hv : Pure p v) : unpack p (flatten p v)=v := by
  funext J m
  by_cases h : J.card=p
  · simp [unpack,ProjectiveMaximal.component,h,flatten]
  · simp [unpack,ProjectiveMaximal.component,h,hv J h]

def fiberAction (M : Model s) (V : Unitary s) (j : ℕ) (B : FrameAt M V j) (C : FrameAt M V (j+1))
    (z : Z s) := B.A.toLinearMap.comp ((polynomialMap M V (j+1) z).comp C.A.symm.toLinearMap)

def action (M : Model s) (V : Unitary s) (j : ℕ) (B : FrameAt M V j) (C : FrameAt M V (j+1))
    (p : ℕ) (z : Z s) (v : EuclideanSpace ℂ (Cols s (M.rank (j+2)) p)) :=
  flatten p (fun J => fiberAction M V j B C z (unpack p v J))

theorem line_modulus {a : ℂ} (k : ℕ) (z : Z s) (h : conj a*a=lineMetric k z) :
    ‖a‖^2=‖lineMetric k z‖ := by rw [←h,norm_mul,RCLike.norm_conj,pow_two]

theorem contract (M : Model s) (V : Unitary s) (j : ℕ) (hj : j≤s) (B : FrameAt M V j) (C : FrameAt M V (j+1))
    (p : ℕ) (z : Z s) (v : EuclideanSpace ℂ (Cols s (M.rank (j+2)) p)) :
    ‖lin (gauge p (Order M j) M.r B.P z) (action M V j B C p z v)‖^2 ≤
    ‖lin (gauge p (Order M (j+1)) M.r C.P z) v‖^2 := by
  let x := point V z
  let U := centered x
  let a := ProjectiveAtlas.numerator (U.trans V.symm) 0 0
  let Q := CompoundJacobian.pull p (CompoundJacobian.tangent U V)
  have ex : point U 0=x := (center_chart_zero _).trans (centered_at x)
  have hz : (0 : Z s)∈overlapSet U V := RayLocalFrames.overlap_of_point (ex ▸ ⟨z,rfl⟩)
  have tr : transitionMap U V 0=z := by
    have h := congrArg (RayLocalFrames.inverseChart V) ((same_point U V hz).trans ex)
    simpa only [x,RayLocalFrames.inverse_point] using h
  have hQ : Q.conjTranspose*Q=minorGram z := tr ▸ CompoundJacobian.exterior_gram p U V hz
  have ha (k : ℕ) : conj (a^k)*a^k=lineMetric k z := tr ▸ line_factor U V hz k
  let E := unpack p v
  have e := pack_unpack p v
  rw [encoded_sq,encoded_sq]
  apply mul_le_mul_of_nonneg_left _ (weight_pos z).le
  change (formPair _ z (flatten p (fun J => fiberAction M V j B C z (E J))) (flatten p (fun J => fiberAction M V j B C z (E J)))).re ≤ _
  rw [pair_eq (Order M j) M.r B.P z _ Q hQ (ha _)]
  conv_rhs => rw [←e]
  rw [pair_eq (Order M (j+1)) M.r C.P z _ Q hQ (ha _)]
  apply Finset.sum_le_sum
  intro K _
  let c := C.A.symm (∑ J : Face s p, Q K J • E J.val)
  let y := point V z
  have out : a^(Order M j) • ∑ J : Face s p, Q K J • fiberAction M V j B C z (E J.val) =
      B.A (a^(Order M j) • polynomialMap M V (j+1) z c) := by
    simp only [c,map_smul,map_sum,fiberAction,LinearMap.comp_apply,LinearEquiv.coe_coe]
  have ine : a^(Order M (j+1)) • ∑ J : Face s p, Q K J • unpack p v J.val =
      C.A (a^(Order M (j+1)) • c) := by simp [c,E]
  rw [out,ine,B.sq,C.sq,←ProjectiveGluingEstimate.physicalMap_sq,←ProjectiveGluingEstimate.physicalMap_sq]
  simp only [map_smul,norm_smul,mul_pow,line_modulus _ z (ha _)]
  exact RayHorizontal.weighted_act M V j hj z c

theorem hol_entry (U : Unitary s) (P : Poly (s+1)) :
    Differentiable ℂ (fun z => eval (fun k => vec U z k) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p k hp => simpa only [map_mul,eval_X] using hp.mul (ProjectiveAtlas.differentiable_numerator U k)

theorem measurable_action (M : Model s) (V : Unitary s) (j : ℕ) (B : FrameAt M V j) (C : FrameAt M V (j+1))
    (p : ℕ) (f : Z s → EuclideanSpace ℂ (Cols s (M.rank (j+2)) p)) (hf : Measurable f) :
    Measurable (fun z => action M V j B C p z (f z)) := by
  let u (J : KahlerForm.Face s) (z : Z s) := C.A.symm (unpack p (f z) J)
  have hu J : Measurable (u J) := C.A.symm.toLinearMap.continuous_of_finiteDimensional.measurable.comp
    (measurable_pi_lambda _ (fun i => (ProjectiveMaximal.component p J i).continuous.measurable.comp hf))
  have out J : Measurable (fun z => B.A (polynomialMap M V (j+1) z (u J z))) := by
    apply B.A.toLinearMap.continuous_of_finiteDimensional.measurable.comp
    apply measurable_pi_lambda; intro i
    change Measurable (fun z => ∑ l, eval (fun k => vec V z k) (M.B (j+1) l i) * u J z l)
    exact Finset.measurable_sum _ (fun l _ => (hol_entry V (M.B (j+1) l i)).continuous.measurable.mul ((measurable_pi_apply l).comp (hu J)))
  let T := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Cols s (M.rank (j+1)) p => ℂ)).symm
  apply T.continuous.measurable.comp
  apply measurable_pi_lambda; intro i
  let b := (enc s p (M.rank (j+1))).symm i
  exact (measurable_pi_apply b.2).comp (out b.1.val)

theorem unpack_action (M : Model s) (V : Unitary s) (j : ℕ) (B : FrameAt M V j) (C : FrameAt M V (j+1))
    (p : ℕ) (z : Z s) (v : EuclideanSpace ℂ (Cols s (M.rank (j+2)) p)) :
    unpack p (action M V j B C p z v) = fun J => fiberAction M V j B C z (unpack p v J) := by
  apply unpack_flatten
  intro J ne
  have hz : unpack p v J=0 := by funext i; simp [unpack,ProjectiveMaximal.component,ne]
  change fiberAction M V j B C z (unpack p v J) = 0
  rw [hz,map_zero]

theorem horiz_exists (M : Model s) (V : Unitary s) (j : ℕ) (hj : j≤s) (B : FrameAt M V j) (C : FrameAt M V (j+1))
    (p : ℕ) (w : Space M C p) :
    ∃ y : Space M B p, ‖y‖≤‖w‖ ∧
      ∀ᵐ z ∂volume, ∀ J, read M B p y z J=polynomialMap M V (j+1) z (read M C p w z J) := by
  let G := fun z => lin (gauge p (Order M j) M.r B.P z)
  let G' := fun z => lin (gauge p (Order M (j+1)) M.r C.P z)
  let u := coeff p (Order M (j+1)) M.r C.P w
  let f := fun z => action M V j B C p z (u z)
  let D := fun z => lin (decoder p (Order M (j+1)) M.r C.P z)
  have mc : Measurable u := (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
    ((continuous_lin.comp (continuous_decoder p (Order M (j+1)) M.positive C.orth)).stronglyMeasurable.prodMk
      (Lp.stronglyMeasurable w.val))).measurable
  have mf := measurable_action M V j B C p u mc
  have encoded : AEStronglyMeasurable (fun z => G z (f z)) volume :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      (continuous_lin.comp (continuous_gauge p (Order M j) M.r B.P)).aestronglyMeasurable mf.aestronglyMeasurable
  have rep : (fun z => G' z (u z)) =ᵐ[volume] w.val :=
    HilbertGauge.realizes volume G' D (reconstruct p _ M.positive C.orth) w
  have bd : ∀ᵐ z ∂volume, ‖G z (f z)‖≤‖w.val z‖ := by
    filter_upwards [rep] with z hz
    rw [←hz]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (contract M V j hj B C p z _)
  have mem := (Lp.memLp w.val).mono encoded bd
  let out := HilbertGauge.ofFunction volume G f mem
  have raw := HilbertGauge.decode_ofFunction volume G (fun z => lin (decoder p _ M.r B.P z))
    (reconstruct p _ M.positive B.orth) f mem
  refine ⟨out,?_,?_⟩
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [mem.coeFn_toLp,bd] with z hz hb
    exact (congrArg norm hz).trans_le hb
  · filter_upwards [raw] with z hz
    intro J
    change B.A.symm (unpack p (HilbertGauge.decode volume G (fun z => lin (decoder p (Order M j) M.r B.P z)) (HilbertGauge.ofFunction volume G f mem) z) J) = _
    rw [hz,show f z=action M V j B C p z (u z) from rfl,unpack_action]
    exact B.A.symm_apply_apply _

#print axioms horiz_exists
#print axioms contract
end ADMath.RayHilbertHorizontal
