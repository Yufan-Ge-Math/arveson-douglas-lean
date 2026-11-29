import ADMath.ProjectiveRaisedOne

/-! Lowering an antiholomorphic derivative after raising a (0,1) index.
The symmetric third derivatives of the Fubini–Study potential imply
torsion cancellation in the antisymmetric derivative. -/
noncomputable section
open Matrix
open scoped ComplexConjugate ContDiff
namespace ADMath.ProjectiveTorsion
open ProjectiveCurvature ChartGreen KahlerChern ChartMetricGreen FubiniStudyChart
open MatrixBochner MatrixOneBochner ProjectiveRaisedOne ProjectiveOneForms
variable {s q : ℕ}

def baseGram (z : Z s) : Matrix (Fin s) (Fin s) ℂ := (hessian z).transpose

theorem base_cot_inverse (z : Z s) : baseGram z * cotangent z = 1 ∧ cotangent z * baseGram z = 1 := by
  have det : IsUnit (baseGram z).det := by
    rw [baseGram,Matrix.det_transpose,det_hessian,isUnit_iff_ne_zero]
    exact density_ne z
  rw [cotangent_inverse]
  exact ⟨(baseGram z).mul_nonsing_inv det, (baseGram z).nonsing_inv_mul det⟩

private theorem slope_smooth (i : Fin s) : Smooth (wirtinger false i potential) := by
  have e : wirtinger false i potential = fun z : Z s => (fsDen z)⁻¹ * conj (z i) :=
    funext (potential_first false i)
  rw [e]
  exact (fsDen_smooth.inv denominator_ne).mul (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i))

theorem base_smooth (i j : Fin s) : Smooth (fun z : Z s => baseGram z i j) := by
  have e : (fun z : Z s => baseGram z i j) = wirtinger true i (wirtinger false j potential) :=
    funext fun z => (potential_hessian j i z).symm
  rw [e]
  exact w_smooth (slope_smooth j) true i

theorem kahler_symmetry (l j i : Fin s) (z : Z s) :
    wirtinger true j (fun y => baseGram y l i) z = wirtinger true l (fun y => baseGram y j i) z := by
  have e (a) : (fun y : Z s => baseGram y a i) = wirtinger true a (wirtinger false i potential) :=
    funext fun y => (potential_hessian i a y).symm
  rw [e l,e j,wirtinger_commute (slope_smooth i) true true]

def lower (u : One s q) : One s q := fun i a z => ∑ j, baseGram z i j * u j a z

theorem lower_raise (u : One s q) : lower (raise u) = u := by
  funext i a z
  change (baseGram z).mulVec ((cotangent z).mulVec (fun j => u j a z)) i = _
  rw [Matrix.mulVec_mulVec,(base_cot_inverse z).1,Matrix.one_mulVec]

theorem raise_lower (u : One s q) : raise (lower u) = u := by
  funext i a z
  change (cotangent z).mulVec ((baseGram z).mulVec (fun j => u j a z)) i = _
  rw [Matrix.mulVec_mulVec,(base_cot_inverse z).2,Matrix.one_mulVec]

/-- Covariant (0,1) derivative on a lowered antiholomorphic index. -/
def covariant (u : One s q) (j : Fin s) : One s q :=
  lower (fun i => nablaBar j (raise u i))

theorem raise_covariant (u : One s q) (j i : Fin s) :
    raise (covariant u j) i = nablaBar j (raise u i) := by
  exact congrFun (raise_lower _) i

theorem torsion_free (u : One s q) (hu : ∀ i, Test (u i)) (j l : Fin s) :
    gradient u j l - gradient u l j = covariant u j l - covariant u l j := by
  have deriv (j l : Fin s) (a : Fin q) (z : Z s) :
      gradient u j l a z = covariant u j l a z +
      ∑ i, raise u i a z * wirtinger true j (fun x => baseGram x l i) z := by
    have e : u l a = lower (raise u) l a := congrFun (congrFun (lower_raise u).symm l) a
    change wirtinger true j (u l a) z = _
    rw [e]
    unfold lower
    rw [w_sum (fun k => ((base_smooth l k).mul (raised_smooth hu k a)).differentiable (by simp) z)]
    simp only [w_prod ((base_smooth l _).differentiable (by simp) z)
      ((raised_smooth hu _ a).differentiable (by simp) z),Finset.sum_add_distrib]
    rfl
  funext a z
  simp only [Pi.sub_apply,deriv j l,deriv l j]
  have e : (∑ i, raise u i a z * wirtinger true j (fun x => baseGram x l i) z) =
      (∑ i, raise u i a z * wirtinger true l (fun x => baseGram x j i) z) :=
    Finset.sum_congr rfl (fun i _ => congrArg _ (kahler_symmetry l j i z))
  rw [e]
  ring

theorem covariant_smooth {u : One s q} (hu : ∀ i, Test (u i)) (j l : Fin s) : Test (covariant u j l) :=
  fun a => ContDiff.sum (s := Finset.univ) (fun i _ => (base_smooth l i).mul (w_smooth (raised_smooth hu i a) true j))

theorem covariant_compact {u : One s q} (cu : ∀ i, Compact (u i)) (j l : Fin s) : Compact (covariant u j l) := by
  classical
  intro a
  have h (S : Finset (Fin s)) : HasCompactSupport (fun z => ∑ i ∈ S, baseGram z l i * nablaBar j (raise u i) a z) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (HasCompactSupport.zero : HasCompactSupport (0 : Scalar s))
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((compact_w (raised_compact cu i a) true j).mul_left).add ih
  exact h Finset.univ

#print axioms torsion_free
end ADMath.ProjectiveTorsion
