import ADMath.ProjectiveJacobianGram

/-! Cauchy–Binet over increasing subsets and the induced exterior Gram
of the actual projective coordinate differential. -/
noncomputable section
open Matrix Equiv Set
open scoped ComplexConjugate
namespace ADMath.CompoundJacobian
open AlternatingGram
variable {s p : ℕ}

def lists (J : Face s p) (σ : Perm (Fin p)) (i : Fin p) := order J (σ i)

theorem lists_range (J : Face s p) (σ : Perm (Fin p)) :
    Set.range (lists J σ) = (J.val : Set (Fin s)) := by
  change Set.range ((order J) ∘ σ) = _
  rw [Set.range_comp,σ.surjective.range_eq,Set.image_univ,order,Finset.range_orderEmbOfFin]

def reorder : Face s p × Perm (Fin p) ≃ {w : Fin p → Fin s // Function.Injective w} :=
  Equiv.ofBijective (fun x => ⟨lists x.1 x.2,(order x.1).injective.comp x.2.injective⟩) (by
    constructor
    · rintro ⟨J,σ⟩ ⟨K,τ⟩ h
      have e : lists J σ=lists K τ := congrArg Subtype.val h
      have er := congrArg Set.range e
      simp only [lists_range] at er
      have hJ : J=K := Subtype.ext (Finset.coe_injective er)
      subst K
      have et : σ=τ := Equiv.ext (fun i => (order J).injective (congrFun e i))
      exact Prod.ext rfl et
    · rintro ⟨w,hw⟩
      let J : Face s p := ⟨Finset.univ.image w,by rw [Finset.card_image_of_injective _ hw,Finset.card_univ,Fintype.card_fin]⟩
      let e : Fin p ≃ J.val := Equiv.ofBijective (fun i => ⟨w i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
        ⟨fun _ _ h => hw (congrArg Subtype.val h),by rintro ⟨i,hi⟩; obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi; exact ⟨k,rfl⟩⟩
      let σ := e.trans (J.val.orderIsoOfFin J.property).toEquiv.symm
      refine ⟨⟨J,σ⟩,Subtype.ext (funext (fun i => ?_))⟩
      exact congrArg Subtype.val ((J.val.orderIsoOfFin J.property).apply_symm_apply (e i)))

theorem sorted_binet (X : Matrix (Fin p) (Fin s) ℂ) (Y : Matrix (Fin s) (Fin p) ℂ) :
    (∑ J : Face s p, (leftMinor X (order J)).det * (rightMinor Y (order J)).det) = (X*Y).det := by
  classical
  let f (w : Fin p → Fin s) := (leftMinor X w).det * (rightMinor Y w).det
  have off (w : Fin p → Fin s) (hw : ¬ Function.Injective w) : f w=0 := by
    obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp hw
    have z := Matrix.det_zero_of_column_eq (M:=leftMinor X w) ne (fun k => congrArg (X k) e)
    simp [f,z]
  have per (J : Face s p) (σ : Perm (Fin p)) : f (lists J σ)=f (order J) := by
    have a : (leftMinor X (lists J σ)).det = (Perm.sign σ:ℂ)*(leftMinor X (order J)).det := Matrix.det_permute' σ (leftMinor X (order J))
    have b : (rightMinor Y (lists J σ)).det = (Perm.sign σ:ℂ)*(rightMinor Y (order J)).det := Matrix.det_permute σ (rightMinor Y (order J))
    unfold f; rw [a,b]
    rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;> simp [h]
  have sum : (∑ w, f w) = ∑ w : {w : Fin p → Fin s // Function.Injective w}, f w.val := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun w : Fin p → Fin s => Function.Injective w) f
    have z : (∑ w : {w : Fin p → Fin s // ¬Function.Injective w}, f w.val)=0 :=
      Finset.sum_eq_zero (fun w _ => off _ w.property)
    rw [z,add_zero] at h; exact h.symm
  have eq := ordered_binet X Y
  change (∑ w, f w)=_ at eq
  rw [sum,←reorder.sum_comp,Fintype.sum_prod_type] at eq
  change (∑ J : Face s p, ∑ σ : Perm (Fin p), f (lists J σ))=_ at eq
  simp only [per,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum] at eq
  exact mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card (Perm (Fin p)):ℂ)≠0) eq

def pull (p : ℕ) (A : Matrix (Fin s) (Fin s) ℂ) : Matrix (Face s p) (Face s p) ℂ :=
  fun K J => conj ((A.submatrix (order J) (order K)).det)

theorem pull_gram (A : Matrix (Fin s) (Fin s) ℂ) :
    (pull p A).conjTranspose * pull p A =
      Matrix.of (fun J K : Face s p => ((A*A.conjTranspose).submatrix (order J) (order K)).det) := by
  ext J K
  let X := A.submatrix (order J) id
  let Y := A.conjTranspose.submatrix id (order K)
  have e := sorted_binet X Y
  have cy (L : Face s p) : (rightMinor Y (order L)).det =
      conj ((A.submatrix (order K) (order L)).det) := Matrix.det_conjTranspose _
  have cx (L : Face s p) : (leftMinor X (order L)).det=(A.submatrix (order J) (order L)).det := rfl
  have rhs : X*Y=(A*A.conjTranspose).submatrix (order J) (order K) := by ext; rfl
  simp only [cx,cy,rhs] at e
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,pull,Complex.star_def,starRingEnd_self_apply,
    Matrix.of_apply] using e

open ProjectiveInvariance ProjectiveCochainSections ProjectiveCurvature ProjectiveJacobianGram
def tangent (U V : Unitary s) : Matrix (Fin s) (Fin s) ℂ :=
  fun i k => fderiv ℂ (transitionMap U V) 0 (Pi.single k 1) i

theorem exterior_gram (p : ℕ) (U V : Unitary s) (h : (0 : Z s)∈overlapSet U V) :
    (pull p (tangent U V)).conjTranspose * pull p (tangent U V) =
      minorGram (transitionMap U V 0) := by
  have eq : tangent U V * (tangent U V).conjTranspose = ProjectiveOneForms.cotangent (transitionMap U V 0) := by
    ext i j; exact differential_gram U V h i j
  rw [pull_gram,eq]; rfl

#print axioms exterior_gram
#print axioms sorted_binet
end ADMath.CompoundJacobian
