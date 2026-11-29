import ADMath.ExteriorFrameChange

/-! Identification of the actual ray cochains' centered mass with the
fixed-chart Fubini–Study form pairing used by the projective Hilbert
realization. -/
noncomputable section
open Matrix Set Metric MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayChartPair
open AlternatingGram ProjectiveFormGreen ProjectiveHilbertGauge ProjectiveCurvature ChartMetricGreen
open ProjectiveInvariance ProjectiveCochainSections ProjectiveCochainTower ProjectiveChordal
open ProjectiveMeasure RayResolution RayCochainTower RayUniformRadii RayGluedIntegral
open ExteriorDolbeault GluedDolbeault ProjectiveJacobianGram CompoundJacobian
variable {s t p q : ℕ}

def flatten (p : ℕ) (v : Form s q) : EuclideanSpace ℂ (Cols s q p) :=
  (WithLp.equiv 2 _).symm (fun i => v ((enc s p q).symm i).1.val ((enc s p q).symm i).2)

def rect (a : ℂ) (Q : Matrix (Face s p) (Face s p) ℂ) (C : Matrix (Index s t) (Fin q) ℂ) :
    Matrix (Face s p × Index s t) (Cols s q p) ℂ :=
  fun K i => a * Q K.1 ((enc s p q).symm i).1 * C K.2 ((enc s p q).symm i).2

theorem rect_gram (k : ℕ) (r : ℝ) (P : Frame s t q) (z : Z s) (a : ℂ)
    (Q : Matrix (Face s p) (Face s p) ℂ) (hQ : Q.conjTranspose*Q=minorGram z)
    (ha : conj a*a=lineMetric k z) :
    let R := rect a Q (physicalColumns r P z)
    R.conjTranspose*R=KahlerChern.matrix (formMetric p (twistedGram k r P)) z := by
  dsimp only
  ext i j
  let x := (enc s p q).symm i; let y := (enc s p q).symm j
  have mi := congrFun (congrFun hQ x.1) y.1
  have fi := congrFun (congrFun (physical_eq r P z) x.2) y.2
  change physicalGram r P x.2 y.2 z =
    ∑ b, conj (physicalColumns r P z b x.2)*physicalColumns r P z b y.2 at fi
  change (∑ K, conj (rect a Q (physicalColumns r P z) K i)*rect a Q (physicalColumns r P z) K j) =
    minorGram z x.1 y.1 * (lineMetric k z*physicalGram r P x.2 y.2 z)
  change (∑ K, conj (Q K x.1)*Q K y.1)=_ at mi
  rw [←mi,←ha,fi,Fintype.sum_prod_type]
  simp only [rect,map_mul]
  change (∑ K, ∑ b, ((conj a*conj (Q K x.1))*conj (physicalColumns r P z b x.2)) *
      (a*Q K y.1*physicalColumns r P z b y.2))=_
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro K _
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem rect_apply (a : ℂ) (Q : Matrix (Face s p) (Face s p) ℂ) (C : Matrix (Index s t) (Fin q) ℂ)
    (v : Form s q) (K : Face s p) (b : Index s t) :
    (rect a Q C).mulVec (flatten p v) (K,b) =
      C.mulVec (a • ∑ J : Face s p, Q K J • v J.val) b := by
  change (∑ i, rect a Q C (K,b) i * flatten p v i)=_
  rw [←(enc s p q).sum_comp,Fintype.sum_prod_type]
  simp only [rect,flatten,WithLp.equiv_symm_pi_apply,Equiv.symm_apply_apply]
  change (∑ J : Face s p, ∑ i, (a*Q K J*C b i)*v J.val i)=_
  change _=(∑ i, C b i*(a*(∑ J : Face s p, Q K J • v J.val) i))
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem pair_eq (k : ℕ) (r : ℝ) (P : Frame s t q) (z : Z s) (a : ℂ)
    (Q : Matrix (Face s p) (Face s p) ℂ) (hQ : Q.conjTranspose*Q=minorGram z)
    (ha : conj a*a=lineMetric k z) (v : Form s q) :
    (formPair (formMetric p (twistedGram k r P)) z (flatten p v) (flatten p v)).re =
      ∑ K : Face s p, ∑ b, ‖(physicalColumns r P z).mulVec (a • ∑ J : Face s p, Q K J • v J.val) b‖^2 := by
  let R := rect a Q (physicalColumns r P z)
  have gram := gram_inner R (flatten p v) (flatten p v)
  change inner (𝕜:=ℂ) _ _ = dotProduct _ ((R.conjTranspose*R).mulVec _) at gram
  rw [show R.conjTranspose*R=_ from rect_gram k r P z a Q hQ ha] at gram
  change inner (𝕜:=ℂ) _ _ = formPair _ z _ _ at gram
  rw [←gram,inner_self_eq_norm_sq_to_K]
  change ((‖lin R (flatten p v)‖ : ℂ)^2).re=_
  rw [←Complex.ofReal_pow,Complex.ofReal_re,PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro K _
  apply Finset.sum_congr rfl
  intro b _
  change ‖R.mulVec (flatten p v) (K,b)‖^2=_
  rw [show R.mulVec (flatten p v) (K,b)=_ from rect_apply a Q _ v K b]

theorem line_factor (U V : Unitary s) (h : (0 : Z s)∈overlapSet U V) (k : ℕ) :
    let c := ProjectiveAtlas.numerator (U.trans V.symm) 0 0
    conj (c^k)*c^k=lineMetric k (transitionMap U V 0) := by
  let T := U.trans V.symm
  have nz : mat T 0 0≠0 := by change ProjectiveAtlas.numerator T 0 0≠0 at h; rwa [mat_zero] at h
  have e := denom T nz
  dsimp only
  rw [mat_zero,map_pow,←mul_pow]
  have he : conj (mat T 0 0)*mat T 0 0=(fsDen (transitionMap U V 0))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm (conj _)]; exact e)
  change (conj (mat T 0 0) * mat T 0 0)^k=_
  rw [he,inv_pow]; rfl

open ShrinkingCochains ProjectiveGluingEstimate ResolutionEmbedding CenteredFrames ProjectiveCutoffs
variable {H : ℕ → ℕ}

theorem pure_mass (M : Model s) (j : ℕ) (y : Base s) (v : Form s (M.rank (j+1))) (h : Pure j v) :
    formSq M.B j M.r y v = ∑ J : Face s j, ‖physicalMap M.B j M.r y (v J.val)‖^2 := by
  classical
  let f := fun J : Finset (Fin s) => ‖physicalMap M.B j M.r y (v J)‖^2
  have eq := Fintype.sum_subtype_add_sum_subtype (fun J : Finset (Fin s) => J.card=j) f
  have z : (∑ J : {J : Finset (Fin s) // ¬ J.card=j}, f J.val)=0 :=
    Finset.sum_eq_zero fun J _ => by simp [f,h J.val J.property]
  rw [z,add_zero] at eq; exact eq.symm

def inGauge (M : Model s) (rad : Radii s) (F : Mesh s) (v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j)
    (j : ℕ) (V : Unitary s) (A : (Fin (M.rank (j+1)) → ℂ) ≃ₗ[ℂ] (Fin (M.rank (j+1)) → ℂ)) (z : Z s) :=
  flatten j (fun J => A (forms (t:=rad.η*M.r) M.rank M.twist (Raw M F v) j V z J))

/-- One orthonormal coefficient frame in the fixed chart, independent of
the point and of the input cochain.  Every homogeneous Cech glued form
has exactly the pointwise pairing used by the affine Hilbert gauge. -/
structure FrameAt (M : Model s) (V : Unitary s) (j : ℕ) where
  P : Frame s (M.D+j) (M.rank (j+1))
  A : (Fin (M.rank (j+1)) → ℂ) ≃ₗ[ℂ] (Fin (M.rank (j+1)) → ℂ)
  orth : IsOrthonormalFrame P
  sq : ∀ z c, ∑ b, ‖(physicalColumns M.r P z).mulVec (A c) b‖^2 =
    MovingTensorNorm.tensorEnergy M.r (assemble (embed M.B j) c) (point V z)

def frameAt (M : Model s) (V : Unitary s) (j : ℕ) (hj : j≤s+1) : FrameAt M V j := Classical.choice (by
  obtain ⟨P,A,h,e⟩ := ChartPhysicalTensor.presentation M V j hj
  exact ⟨⟨P,A,h,e⟩⟩)

theorem frame_pair (M : Model s) (rad : Radii s) (F : Mesh s) (j : ℕ)
    (cov : ∀ x : Base s, ∃ i∈F.points, dist x i<rad.η*M.r) (V : Unitary s) (B : FrameAt M V j)
    (v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j) (z : Z s) :
      gluedMass M rad F v j centered (point V z) =
        (formPair (formMetric j (twistedGram (M.n-SyzygyMetric.slots M.D (j+1)) M.r B.P)) z
          (inGauge M rad F v j V B.A z) (inGauge M rad F v j V B.A z)).re := by
  obtain ⟨P,A,orth,sq⟩ := B
  let x := point V z
  let U := centered x
  let field := forms (t:=rad.η*M.r) M.rank M.twist (Raw M F v) j
  let k := M.n - SyzygyMetric.slots M.D (j+1)
  let a := ProjectiveAtlas.numerator (U.trans V.symm) 0 0 ^ k
  let Q := pull j (tangent U V)
  have ex : point U 0=x := (center_chart_zero _).trans (centered_at x)
  have hz : (0 : Z s)∈overlapSet U V := RayLocalFrames.overlap_of_point (ex ▸ ⟨z,rfl⟩)
  have tr : transitionMap U V 0=z := by
    have h := congrArg (RayLocalFrames.inverseChart V) ((same_point U V hz).trans ex)
    simpa only [x,RayLocalFrames.inverse_point] using h
  have hQ : Q.conjTranspose*Q=minorGram z := tr ▸ exterior_gram j U V hz
  have ha : conj a*a=lineMetric k z := tr ▸ line_factor U V hz k
  have fg (K : Face s j) : field U 0 K.val = a • ∑ J : Face s j, Q K J • field V z J.val := by
    funext m
    have h := ExteriorFrameChange.centered_components (M.twist (j+1)) (actual F.points (rad.η*M.r)) j
      (Raw M F v (j+1)) U V hz K m (fun i => (actual_smooth (mul_pos rad.eta_pos M.positive) cov V i).differentiable (by simp) _)
    rw [tr] at h
    simpa only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul] using h
  have pure : Pure j (field U 0) := by
    intro J ne
    let ρ := cutIn (actual F.points (rad.η*M.r)) U
    let u := fun l => localize (M.twist (j+1)) U (Raw M F v (j+1) l)
    change (∑ i : F.points, ρ i 0 • tails ρ j (fun l => u (i::l)) 0) J = 0
    simp only [Finset.sum_apply,Pi.smul_apply,tails_pure _ _ _ _ J ne,smul_zero,Finset.sum_const_zero]
  change formSq M.B j M.r x (field U 0) = _
  rw [pure_mass M j x _ pure]
  change _=(formPair (formMetric j (twistedGram k M.r P)) z
    (flatten j (fun J => A (field V z J))) (flatten j (fun J => A (field V z J)))).re
  rw [pair_eq k M.r P z a Q hQ ha]
  apply Finset.sum_congr rfl
  intro K _
  rw [physicalMap_sq,fg,←sq]
  simp only [map_smul,map_sum]

theorem fixed_pair (M : Model s) (rad : Radii s) (F : Mesh s) (j : ℕ) (hj : j≤s+1)
    (cov : ∀ x : Base s, ∃ i∈F.points, dist x i<rad.η*M.r) (V : Unitary s) :
    ∃ (P : Frame s (M.D+j) (M.rank (j+1)))
      (A : (Fin (M.rank (j+1)) → ℂ) ≃ₗ[ℂ] (Fin (M.rank (j+1)) → ℂ)), IsOrthonormalFrame P ∧
      ∀ (v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j) (z : Z s),
      gluedMass M rad F v j centered (point V z) =
        (formPair (formMetric j (twistedGram (M.n-SyzygyMetric.slots M.D (j+1)) M.r P)) z
          (inGauge M rad F v j V A z) (inGauge M rad F v j V A z)).re := by
  let B := frameAt M V j hj
  exact ⟨B.P,B.A,B.orth,frame_pair M rad F j cov V B⟩

#print axioms fixed_pair
#print axioms pair_eq
end ADMath.RayChartPair
