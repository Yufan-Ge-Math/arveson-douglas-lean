import ADMath.RayLocalDivision
import ADMath.ProjectiveLocalIntegral

/-! The homogeneous input section and a preliminary global polynomial
preimage in the fixed resolution. Only the output of local division, not
this preliminary preimage, has a uniform norm bound. -/
noncomputable section
open Set Metric MvPolynomial
open scoped ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayResolution.Model
open SphereMoments ProjectiveMeasure ProjectiveInvariance ProjectiveCochainSections
open ResolutionFamily ResolutionTower ResolutionStep ProjectiveCurvature
open ProjectiveLocalIntegral RayLocalFrames
variable {s : ℕ} (M : Model s)

def polynomialField (j : ℕ) (P : Fin (M.rank j) → Poly (s+1)) : (y : Base s) → M.Fiber j y :=
  fun y => M.pack (fun i => eval (fun k => (unitRep y : Space s) k) (P i))

theorem localized_polynomial (j : ℕ) (P : Fin (M.rank j) → Poly (s+1))
    (hp : ∀ i, (P i).IsHomogeneous (M.twist j i)) (U : Unitary s) (z : Z s) (i : Fin (M.rank j)) :
    localize (M.twist j) U (fun y => M.underlying (M.polynomialField j P y)) z i =
      eval (fun k => vec U z k) (P i) := by
  change (repScalar U z)⁻¹^(M.twist j i) * eval (fun k => (unitRep (point U z):Space s) k) (P i) = _
  rw [rep_in_frame]
  change (repScalar U z)⁻¹^(M.twist j i) * eval (fun k => (repScalar U z)*vec U z k) (P i) = _
  rw [eval_scale (hp i),←mul_assoc,←mul_pow,inv_mul_cancel₀ (repScalar_ne U z),one_pow,one_mul]

theorem polynomial_hol (j : ℕ) (P : Fin (M.rank j) → Poly (s+1))
    (hp : ∀ i, (P i).IsHomogeneous (M.twist j i)) (S : Set (Base s)) :
    M.holOps.hol j S (M.polynomialField j P) := by
  intro U
  apply differentiableOn_pi.mpr
  intro i
  simp only [M.localized_polynomial j P hp U]
  have hol (p : Poly (s+1)) : Differentiable ℂ (fun z => eval (fun k => vec U z k) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact differentiable_const _
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | mul_X p k hp => simpa only [map_mul,eval_X] using hp.mul (ProjectiveAtlas.differentiable_numerator U k)
  exact (hol _).differentiableOn

def datum (h : Poly (s+1)) := M.polynomialField 0 (fun _ => h)

theorem preliminary {h : Poly (s+1)} (hi : h∈M.I) (hom : h.IsHomogeneous M.n) :
    ∃ P : Fin (M.rank 1) → Poly (s+1), (∀ k, (P k).IsHomogeneous (M.n-M.D)) ∧
      ∀ y : Base s, M.delta 0 y (M.polynomialField 1 P y) = M.datum h y := by
  have high := M.high
  have trunc : truncated M.I M.D h := ⟨hi,fun k hk => by
    rw [homogeneousComponent_of_mem hom]
    simp [show k≠M.n by omega,show M.n≠k by omega]⟩
  obtain ⟨u,hu⟩ := (M.resolves.bottom h).mpr trunc
  let P := ResolutionTower.component (M.n-M.D) u
  have out : act (M.B 0) P = fun _ => h := by
    have a := act_component (M.resolves.degrees 0) u (M.n-M.D)
    rw [hu] at a
    have d : (if (0:ℕ)=0 then M.D else 1)+(M.n-M.D)=M.n := by simp; omega
    rw [d] at a
    exact a.trans (funext fun _ => by simp [ResolutionTower.component,homogeneousComponent_of_mem hom])
  refine ⟨P,fun k => homogeneousComponent_isHomogeneous _ _,?_⟩
  intro y
  funext l
  have eq := congrArg (eval (fun i => (unitRep y : Space s) i)) (congrFun out l)
  simpa only [act,map_sum,map_mul] using eq

theorem datum_norm {h : Poly (s+1)} (y : Base s) :
    ‖M.datum h y‖^2 = descend (SphereLift.valueSq h) y := by
  rw [M.fiber_zero]
  change (∑ _i : Fin 1, ‖eval (fun k => (unitRep y : Space s) k) h‖^2) = _
  rw [Fintype.sum_unique]
  rfl

theorem datum_on_ball {h : Poly (s+1)} (hi : h∈M.I) (hom : h.IsHomogeneous M.n) (x : Base s)
    {b : ℝ} (_hb : 0<b) :
    M.holOps.hol 0 (ball x b) (M.datum h) ∧
    (∀ y∈ball x b, ‖M.datum h y‖ ≤ Real.sqrt (localSup (descend (SphereLift.valueSq h)) b x)) ∧
      M.Compatible (ball x b) 0 (M.datum h) := by
  obtain ⟨P,hP,ep⟩ := M.preliminary hi hom
  refine ⟨M.polynomial_hol 0 _ (by intro i; simpa [twist,SyzygyMetric.slots] using hom) _,?_,
    M.polynomialField 1 P, M.polynomial_hol 1 P (fun k => by simpa [twist,SyzygyMetric.slots] using hP k) _,
    fun y _ => ep y⟩
  intro y hy
  let f := descend (SphereLift.valueSq h)
  have fc : Continuous f := continuous_descend (phase_valueSq hom) (continuous_valueSq h)
  obtain ⟨A,hA⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Base s))).exists_bound_of_continuousOn fc.continuousOn
  have bdd : BddAbove (f '' ball x b) := ⟨A,by rintro _ ⟨z,_,rfl⟩; exact (le_abs_self _).trans (hA z (mem_univ _))⟩
  have le : f y ≤ localSup f b x := le_csSup bdd ⟨y,hy,rfl⟩
  exact Real.le_sqrt_of_sq_le ((M.datum_norm y).trans_le le)

#print axioms datum_on_ball
end ADMath.RayResolution.Model
