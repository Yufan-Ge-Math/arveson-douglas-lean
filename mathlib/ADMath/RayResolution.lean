import ADMath.RayLocalFrames
import ADMath.ProjectiveGluingEstimate
import ADMath.WeightedDivision

/-! Actual pointwise norms and differentials of the chosen homogeneous
resolution in the unit-representative projective model. -/
noncomputable section
open Set Metric MvPolynomial
open scoped ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayResolution
open SphereMoments ProjectiveMeasure ProjectiveInvariance ProjectiveCurvature ProjectiveCochainSections
open ProjectiveGluingEstimate ResolutionEmbedding ResolutionFamily ResolutionScaling IntrinsicResolution
open MovingTensorNorm UnitaryResolution WienerBallDivision RayLocalFrames
variable {s : ℕ}

structure Model (s : ℕ) where
  D : ℕ
  H : ℕ → ℕ
  I : Ideal (Poly (s+1))
  B : Matrices (s+1) D H
  resolves : Resolves I D _ B
  n : ℕ
  high : D+s+1 ≤ n
  r : ℝ
  positive : 0<r

namespace Model
variable (M : Model s)

abbrev rank (j : ℕ) := sizes (s+1) M.D M.H j
def twist (j : ℕ) (_ : Fin (M.rank j)) := M.n - SyzygyMetric.slots M.D j

theorem physical_injective (j : ℕ) (hj : j≤s+1) (y : Base s) :
    Function.Injective (physicalMap M.B j M.r y) := by
  intro a b eq
  let p := unitRep y
  let v := fun i => (p:Space s) i
  let A := scaleMatrix v M.r
  let J := scaleMatrix v M.r⁻¹
  have ma : J*A=1 := by
    rw [show J*A=scaleMatrix v (M.r⁻¹*M.r) from transverse_mul v (WeightedDivision.coord_unit p) _ _,
      inv_mul_cancel₀ M.positive.ne',transverse_one]
  have e : TensorMetric.power A (assemble (embed M.B j) a) = TensorMetric.power A (assemble (embed M.B j) b) :=
    congrArg (WithLp.equiv 2 _) eq
  apply embed_injective M.resolves j hj
  have act := congrArg (TensorMetric.power J) e
  rwa [power_mul,power_mul,ma,power_id,power_id] at act

/-- The coefficient vector recorded at the chosen unit lift of its point.
Its norm below is pulled back from the physical ordered tensor power. -/
def Fiber (j : ℕ) (_ : Base s) := Vec (M.rank j)

instance (j) (y : Base s) : AddCommGroup (M.Fiber j y) := inferInstanceAs (AddCommGroup (Vec (M.rank j)))

def coordinateIsom (j : ℕ) := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (M.rank j) => ℂ)).symm

def toAmbient (y : Base s) : (j : ℕ) → Vec (M.rank j) →ₗ[ℂ]
    (EuclideanSpace ℂ (Fin (M.rank j)) × EuclideanSpace ℂ (TensorMetric.Word (s+1) (SyzygyMetric.slots M.D j)))
  | 0 => (M.coordinateIsom 0).toLinearEquiv.toLinearMap.prod 0
  | j+1 => if j≤s+1 then (0: _ →ₗ[ℂ] EuclideanSpace ℂ _).prod (physicalMap M.B j M.r y)
    else (M.coordinateIsom (j+1)).toLinearEquiv.toLinearMap.prod 0

theorem ambient_injective (y : Base s) (j : ℕ) : Function.Injective (M.toAmbient y j) := by
  intro a b eq
  cases j with
  | zero => exact (M.coordinateIsom 0).injective (congrArg Prod.fst eq)
  | succ j =>
    by_cases hj : j≤s+1
    · simp only [toAmbient,if_pos hj] at eq
      exact M.physical_injective j hj y (congrArg Prod.snd eq)
    · simp only [toAmbient,if_neg hj] at eq
      exact (M.coordinateIsom _).injective (congrArg Prod.fst eq)

instance (j) (y : Base s) : NormedAddCommGroup (M.Fiber j y) :=
  NormedAddCommGroup.induced _ _ (M.toAmbient y j).toAddMonoidHom (M.ambient_injective y j)

def underlying {j y} (u : M.Fiber j y) : Vec (M.rank j) := u
def pack {j y} (c : Vec (M.rank j)) : M.Fiber j y := c

theorem fiber_zero (y : Base s) (c : M.Fiber 0 y) : ‖c‖^2= energy (M.underlying c) := by
  change ‖((M.coordinateIsom 0) c,(0: EuclideanSpace ℂ (TensorMetric.Word (s+1) 0)))‖^2 = _
  rw [Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _)]
  exact PiLp.norm_sq_eq_of_L2 _ _

theorem fiber_succ {j : ℕ} (hj : j≤s+1) (y : Base s) (c : M.Fiber (j+1) y) :
    ‖c‖ = ‖physicalMap M.B j M.r y (M.underlying c)‖ := by
  change ‖M.toAmbient y (j+1) c‖ = _
  simp [toAmbient,hj,Prod.norm_mk,underlying]
  rfl

def rawD (j : ℕ) (y : Base s) : Vec (M.rank (j+1)) →ₗ[ℂ] Vec (M.rank j) :=
  mixLinear (fun k l => eval (fun i => (unitRep y : Space s) i) (M.B j k l))

def delta (j : ℕ) (y : Base s) : M.Fiber (j+1) y →+ M.Fiber j y :=
  (M.rawD j y).toAddMonoidHom

theorem slot_degree (j : ℕ) (hj : j≤s+1) :
    M.n - SyzygyMetric.slots M.D (j+1) + (if j=0 then M.D else 1) = M.n-SyzygyMetric.slots M.D j := by
  have high := M.high
  cases j with
  | zero => simp only [SyzygyMetric.slots,add_zero,if_true,Nat.sub_zero]; omega
  | succ j => simp only [SyzygyMetric.slots, Nat.succ_ne_zero,if_false]; omega

theorem framed_delta (U : Unitary s) (j : ℕ) (hj : j≤s+1) (z : Z s)
    (v : Vec (M.rank (j+1))) :
    frame (M.twist j) U (M.r • z) (M.rawD j (point U (M.r • z)) v) =
      action (chartMatrix U M.r M.B j) z (frame (M.twist (j+1)) U (M.r • z) v) := by
  let a := repScalar U (M.r • z)
  have ha : a≠0 := repScalar_ne _ _
  have scales (k l) : eval (fun i => (unitRep (point U (M.r • z)) : Space s) i) (M.B j k l) =
      a^(if j=0 then M.D else 1)*eval (fun i => vec U (M.r • z) i) (M.B j k l) := by
    rw [rep_in_frame]
    exact eval_scale (M.resolves.degrees j k l) _ _
  have cancel : a⁻¹^(M.n-SyzygyMetric.slots M.D j) * a^(if j=0 then M.D else 1) =
      a⁻¹^(M.n-SyzygyMetric.slots M.D (j+1)) := by
    rw [←M.slot_degree j hj,pow_add]
    rw [mul_assoc,←mul_pow,inv_mul_cancel₀ ha,one_pow,mul_one]
  rw [FixedResolutionLift.evaluated]
  funext l
  change a⁻¹^(M.n-SyzygyMetric.slots M.D j) * (∑ k, _ * v k) =
    (∑ k, _ * (a⁻¹^(M.n-SyzygyMetric.slots M.D (j+1))*v k))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [scales,←cancel]
  ring

theorem repScalar_norm (U : Unitary s) (z : Z s) : ‖repScalar U z‖ = ‖affineVec z‖⁻¹ := by
  have he := congrArg norm (rep_in_frame U z)
  rw [norm_unit,norm_smul,U.norm_map] at he
  exact (eq_div_iff (norm_ne_zero_iff.mpr (affine_ne z))).mpr he.symm |> (fun e => by simpa only [one_div] using e)

theorem line_rep (U : Unitary s) (z : Z s) (k : ℕ) :
    ‖lineMetric k z‖ = (‖repScalar U z‖^k)^2 := by
  have he := MovingFrame.line_norm 1 k z
  simp only [one_smul,one_pow,one_mul] at he
  rw [he,←ProjectiveChordal.norm_affine_sq,repScalar_norm]
  simp only [inv_pow,←pow_mul,Nat.mul_comm]

theorem frame_scalar (j : ℕ) (U : Unitary s) (z : Z s) (c : Vec (M.rank j)) :
    frame (M.twist j) U z c = (repScalar U z)⁻¹^(M.n-SyzygyMetric.slots M.D j) • c := rfl

theorem plain_value (j : ℕ) (hj : j≤s+2) (U : Unitary s) (z : Z s) (c : Vec (M.rank j)) :
    valueSq U M.B M.r M.n j c z = ‖lineMetric (M.n-SyzygyMetric.slots M.D j) (M.r • z)‖ *
      ‖M.pack (y:=point U (M.r • z)) c‖^2 := by
  cases j with
  | zero => rw [M.fiber_zero]; rfl
  | succ j =>
    rw [M.fiber_succ (by omega : j≤s+1),physicalMap_sq]
    rfl

theorem value_localize (j : ℕ) (hj : j≤s+2) (U : Unitary s)
    (v : (p : Base s) → M.Fiber j p) (z : Z s) :
    valueSq U M.B M.r M.n j (localize (M.twist j) U (fun p => M.underlying (v p)) (M.r • z)) z =
      ‖v (point U (M.r • z))‖^2 := by
  let y := point U (M.r • z)
  let k := M.n-SyzygyMetric.slots M.D j
  let a := repScalar U (M.r • z)
  have ha : a ≠ 0 := repScalar_ne _ _
  rw [M.plain_value j hj,line_rep U,localize,M.frame_scalar]
  change (‖a‖^k)^2 * ‖M.toAmbient y j (a⁻¹^k • (M.underlying (v y)))‖^2 = ‖M.toAmbient y j (M.underlying (v y))‖^2
  rw [map_smul,norm_smul,norm_pow,norm_inv,←mul_pow,←mul_assoc,←mul_pow,mul_inv_cancel₀
    (norm_ne_zero_iff.mpr ha),one_pow,one_mul]

def holOps : ShrinkingCochains.HolomorphicOps M.Fiber where
  hol j S f := Hol (M.twist j) S (fun p => M.underlying (f p))
  mono := by
    intro j V O f incl h U
    exact (h U).mono (Set.preimage_mono incl)
  zero j S U := by
    change DifferentiableOn ℂ (fun z => frame (M.twist j) U z (0 : Vec (M.rank j))) _
    simp only [map_zero]
    exact differentiableOn_const _
  sub j S f g hf hg U := by
    change DifferentiableOn ℂ (fun z => frame (M.twist j) U z
      (M.underlying (f (point U z)) - M.underlying (g (point U z)))) _
    simp only [map_sub]
    exact (hf U).sub (hg U)

#print axioms value_localize
#print axioms framed_delta
end Model
end ADMath.RayResolution
