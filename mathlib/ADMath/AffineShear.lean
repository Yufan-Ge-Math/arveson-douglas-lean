import ADMath.HyperplaneRemovability
import ADMath.ExteriorFrameChange

/-! A volume-preserving affine triangular change of coordinates straightens
a complex affine hyperplane. Its complex derivative is constant. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ADMath.AffineShear
open ProjectiveCurvature
variable {s : ℕ}

def rest (i : Fin (s+1)) (z : Z (s+1)) : Z s := fun j => z (i.succAbove j)

def shift (i : Fin (s+1)) (δ : Z s → ℂ) (z : Z (s+1)) : Z (s+1) :=
  fun j => if j=i then δ (rest i z)+z j else z j

theorem rest_shift (i : Fin (s+1)) (δ : Z s → ℂ) (z : Z (s+1)) :
    rest i (shift i δ z)=rest i z := by
  funext j; simp [rest,shift,Fin.succAbove_ne]

theorem cont_shift (i : Fin (s+1)) {δ : Z s → ℂ} (hδ : Continuous δ) : Continuous (shift i δ) := by
  apply continuous_pi; intro j
  by_cases eq : j=i <;> simp only [shift,eq,if_true,if_false]
  · exact (hδ.comp (continuous_pi (fun k => continuous_apply (i.succAbove k)))).add (continuous_apply _)
  · exact continuous_apply _

def homeo (i : Fin (s+1)) (δ : Z s → ℂ) (hd : Continuous δ) : Z (s+1) ≃ₜ Z (s+1) where
  toFun := shift i δ
  invFun := shift i (fun v => -δ v)
  left_inv x := by funext j; by_cases hj : j=i <;> simp [shift,rest_shift,hj]
  right_inv x := by funext j; by_cases hj : j=i <;> simp [shift,rest_shift,hj]
  continuous_toFun := cont_shift i hd
  continuous_invFun := cont_shift i hd.neg

theorem preserve (i : Fin (s+1)) (δ : Z s → ℂ) (hd : Continuous δ) :
    MeasurePreserving (homeo i δ hd) volume volume := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s+1) => ℂ) i
  have pE := volume_preserving_piFinSuccAbove (fun _ : Fin (s+1) => ℂ) i
  let f := fun x : Z s × ℂ => (x.1,δ x.1+x.2)
  have p : MeasurePreserving f (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure (Z s))).skew_product
      ((hd.measurable.comp measurable_fst).add measurable_snd) (.of_forall (fun x => map_add_left_eq_self volume (δ x)))
  have swap : MeasurePreserving Prod.swap ((volume : Measure (Z s)).prod (volume : Measure ℂ)) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have back : MeasurePreserving Prod.swap ((volume : Measure ℂ).prod (volume : Measure (Z s))) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have result := (pE.symm E).comp (swap.comp (p.comp (back.comp pE)))
  convert result using 1
  funext z
  apply E.injective
  change E (shift i δ z)=E (E.symm (δ _ + z i,rest i z))
  rw [E.apply_symm_apply]
  exact Prod.ext (by change (if i=i then δ (rest i z)+z i else z i)=_; rw [if_pos rfl]; rfl) (rest_shift i δ z)

def linearShift (i : Fin (s+1)) (L : Z s →L[ℂ] ℂ) : Z (s+1) →L[ℂ] Z (s+1) :=
  ContinuousLinearMap.pi (fun j => if j=i then
    L.comp (ContinuousLinearMap.pi (fun k => ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (s+1) => ℂ) (i.succAbove k)))+
      ContinuousLinearMap.proj j else ContinuousLinearMap.proj j)

theorem affine_formula (i : Fin (s+1)) (a : ℂ) (L : Z s →L[ℂ] ℂ) (z : Z (s+1)) :
    shift i (fun v => a+L v) z = Pi.single i a + linearShift i L z := by
  funext j
  by_cases eq : j=i
  · subst j; simp [shift,linearShift,rest,add_assoc]; rfl
  · simp [shift,linearShift,Pi.single_apply,eq,Ne.symm eq]

theorem affine_deriv (i : Fin (s+1)) (a : ℂ) (L : Z s →L[ℂ] ℂ) (z : Z (s+1)) :
    HasFDerivAt (shift i (fun v => a+L v)) (linearShift i L) z := by
  simp only [funext (affine_formula i a L)]
  exact (linearShift i L).hasFDerivAt.const_add _

#print axioms preserve
end ADMath.AffineShear
