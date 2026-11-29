import ADMath.WeakProjectivePullback
import ADMath.RayChartIsometry

/-! Weak transformation with the actual holomorphic line factor and
constant frame change. The local integrability of the transformed
coefficients follows directly from the source local square norm. -/
noncomputable section
open Matrix Set Filter MeasureTheory Metric
open scoped ComplexConjugate ContDiff Topology
namespace ADMath.RayWeakChange
open ProjectiveCurvature ProjectiveInvariance ProjectiveCochainSections ExteriorDolbeault
open AlternatingGram SmoothExteriorPullback ProjectiveTransitionGerm ChartTestLimits CompactDolbeaultApprox
open WeakProjectivePullback ProjectiveLineTransition
variable {s p q t : ℕ}

theorem integrable_pullback (p : ℕ) (U V : Unitary s) {u : Field s q} (u2 : LocalSquare u) :
    WeakExteriorDolbeault.Loc (overlapSet U V) (act p (transitionMap U V) u) := by
  classical
  let T := transitionMap U V
  intro J m
  rw [locallyIntegrableOn_iff (open_overlap U V).isLocallyClosed]
  intro K sub kc
  by_cases jp : J.card=p
  · let Jp : Face s p := ⟨J,jp⟩
    obtain ⟨S,hs,he⟩ := compact_extension U V kc sub
    let K' := S '' K
    have ik : IsCompact K' := kc.image hs.continuous
    obtain ⟨B,_,hB⟩ := kc.isBounded.subset_ball_lt 0 0
    obtain ⟨N,hN⟩ := exists_nat_gt B
    let χ := AffineExhaustion.cutoff s N
    have one (z) (hz : z∈K) : χ z = 1 := by
      apply AffineExhaustion.one
      have e := hB hz
      rw [mem_ball,dist_zero_right] at e
      dsimp [AffineExhaustion.radius]; linarith
    let f (L : Face s p) := K'.indicator (fun z => u z L.val m)
    have mf (L) : MemLp (f L) 2 volume :=
      (memLp_indicator_iff_restrict ik.measurableSet).mpr (u2 _ ik L.val m)
    let c (L : Face s p) := fun z => minor S Jp L z * χ z
    have mc (L) : Continuous (c L) := (minor_smooth hs Jp L).continuous.mul (AffineExhaustion.smooth s N).continuous
    have cc (L) : HasCompactSupport (c L) := (AffineExhaustion.compact s N).mul_left
    have int : Integrable (fun z => ∑ L : Face s p, f L (T z)*c L z) :=
      integrable_finset_sum _ (fun L _ => pair_integrable U V (mf L) (mc L) (cc L))
    apply int.integrableOn.congr
    apply (ae_restrict_iff' kc.measurableSet).mpr
    filter_upwards with z hz
    simp only [act,dif_pos jp]
    apply Finset.sum_congr rfl
    intro L _
    have mem : T z ∈ K' := ⟨z,hz,(he z hz).self_of_nhds.symm⟩
    simp only [f,indicator_of_mem mem,c,one z hz,mul_one,minor_eq (he z hz) (transition_hol U V (sub hz))]
    ring
  · simp only [act,dif_neg jp]
    exact integrableOn_zero

theorem bare (p : ℕ) (U V : Unitary s) {u v : Field s q} (h : WeakExteriorDolbeault.HasWeakOn univ u v)
    (u2 : LocalSquare u) (v2 : LocalSquare v) :
    WeakExteriorDolbeault.HasWeakOn (overlapSet U V) (act p (transitionMap U V) u)
      (act (p+1) (transitionMap U V) v) :=
  WeakProjectivePullback.weak p U V h u2 v2 (integrable_pullback p U V u2) (integrable_pullback _ U V v2)

def lineAct (p k : ℕ) (U V : Unitary s) (u : Field s q) : Field s q :=
  WeakExteriorDolbeault.multiply (fun _ => factor k (U.trans V.symm)) (act p (transitionMap U V) u)

theorem with_line (p k : ℕ) (U V : Unitary s) {u v : Field s q} (h : WeakExteriorDolbeault.HasWeakOn univ u v)
    (u2 : LocalSquare u) (v2 : LocalSquare v) :
    WeakExteriorDolbeault.HasWeakOn (overlapSet U V) (lineAct p k U V u) (lineAct (p+1) k U V v) :=
  WeakExteriorDolbeault.multiply_holomorphic (open_overlap U V) (bare p U V h u2 v2) _
    (fun _ => (holomorphic_factor k _).differentiableOn)

theorem face_formula (p k : ℕ) (U V : Unitary s) (u : Field s q) (z : Z s) (J : Face s p) :
    lineAct p k U V u z J.val =
      RayChartIsometry.act p k U V z (fun L => u (transitionMap U V z) L.val) J := by
  funext m
  simp only [lineAct,WeakExteriorDolbeault.multiply,act,dif_pos J.property,RayChartIsometry.act,
    RayChartIsometry.combine,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]

def fiberwise (A : (Fin q → ℂ) →ₗ[ℂ] (Fin t → ℂ)) (u : Field s q) : Field s t := fun z J => A (u z J)

theorem const_matrix (A : (Fin q → ℂ) →ₗ[ℂ] (Fin t → ℂ)) {O : Set (Z s)} (o : IsOpen O)
    {u v : Field s q} (h : WeakExteriorDolbeault.HasWeakOn O u v) :
    WeakExteriorDolbeault.HasWeakOn O (fiberwise A u) (fiberwise A v) := by
  let M (i : Fin t) (j : Fin q) (_ : Z s) := A (Pi.single j 1) i
  have eq (f : Field s q) : WeakExteriorDolbeault.matrixAction M f = fiberwise A f := by
    funext z J m
    have e : ∑ i : Fin q, f z J i • (Pi.single i (1:ℂ) : Fin q → ℂ) = f z J := by
      funext i; simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    have me := congrArg (fun x : Fin q → ℂ => A x m) e
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at me
    simpa only [WeakExteriorDolbeault.matrixAction,fiberwise,M,mul_comm] using me
  rw [←eq,←eq]
  exact WeakExteriorDolbeault.matrix_holomorphic o h M (fun _ _ => (differentiable_const _).differentiableOn)

def framed (p k : ℕ) (U V : Unitary s) (A : (Fin q → ℂ) →ₗ[ℂ] (Fin t → ℂ)) (u : Field s q) :=
  fiberwise A (lineAct p k U V u)

theorem with_frame (p k : ℕ) (U V : Unitary s) (A : (Fin q → ℂ) →ₗ[ℂ] (Fin t → ℂ))
    {u v : Field s q} (h : WeakExteriorDolbeault.HasWeakOn univ u v) (u2 : LocalSquare u) (v2 : LocalSquare v) :
    WeakExteriorDolbeault.HasWeakOn (overlapSet U V) (framed p k U V A u) (framed (p+1) k U V A v) :=
  const_matrix A (open_overlap U V) (with_line p k U V h u2 v2)

#print axioms with_frame
end ADMath.RayWeakChange
