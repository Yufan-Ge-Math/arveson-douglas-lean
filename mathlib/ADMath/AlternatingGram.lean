import ADMath.ProjectiveOneForms
import Mathlib.Data.Finset.Sort

/-! Ordered-tuple Cauchy–Binet and the induced Hermitian metric on
finite-dimensional alternating powers. -/
noncomputable section
open Matrix Equiv
open scoped ComplexConjugate ComplexOrder
namespace ADMath.AlternatingGram

section Binet
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def leftMinor (X : Matrix ι κ ℂ) (w : ι → κ) : Matrix ι ι ℂ := X.submatrix id w
def rightMinor (Y : Matrix κ ι ℂ) (w : ι → κ) : Matrix ι ι ℂ := Y.submatrix w id

omit [DecidableEq κ] in
theorem sum_half (X : Matrix ι κ ℂ) (Y : Matrix κ ι ℂ) :
    (∑ w : ι → κ, (leftMinor X w).det * ∏ i, Y (w i) i) = (X*Y).det := by
  simp only [leftMinor,Matrix.det_apply',Matrix.submatrix_apply,id_eq,Matrix.mul_apply,
    Fintype.prod_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib,mul_assoc]

/-- Each row-ordering contributes once. This identity works also when
the exterior degree is zero or exceeds the number of rows. -/
theorem ordered_binet (X : Matrix ι κ ℂ) (Y : Matrix κ ι ℂ) :
    (∑ w : ι → κ, (leftMinor X w).det * (rightMinor Y w).det) =
      (Fintype.card (Perm ι):ℂ) * (X*Y).det := by
  classical
  let T (w : ι → κ) := (leftMinor X w).det * ∏ i, Y (w i) i
  have perm (w : ι → κ) (σ : Perm ι) :
      (leftMinor X (w ∘ σ)).det = ((Perm.sign σ : ℤ):ℂ) * (leftMinor X w).det :=
    Matrix.det_permute' σ (leftMinor X w)
  have per (σ : Perm ι) :
      (∑ w : ι → κ, (leftMinor X w).det * (((Perm.sign σ : ℤ):ℂ) * ∏ i, Y (w (σ i)) i)) =
      (X*Y).det := by
    let e : (ι → κ) ≃ (ι → κ) := σ.symm.arrowCongr (Equiv.refl κ)
    calc
      _ = ∑ w : ι → κ, T (e w) := by
        apply Finset.sum_congr rfl
        intro w _
        change _ = (leftMinor X (w ∘ σ)).det * _
        rw [perm]
        change (leftMinor X w).det * (_ * ∏ i, Y (w (σ i)) i) =
          (_ * (leftMinor X w).det) * ∏ i, Y (w (σ i)) i
        ring
      _ = ∑ w, T w := e.sum_comp T
      _ = _ := sum_half X Y
  calc
    _ = ∑ w : ι → κ, ∑ σ : Perm ι, (leftMinor X w).det * (((Perm.sign σ : ℤ):ℂ) *
        ∏ i, Y (w (σ i)) i) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Matrix.det_apply' (rightMinor Y w),Finset.mul_sum]
      rfl
    _ = ∑ _ : Perm ι, (X*Y).det := by rw [Finset.sum_comm]; simp_rw [per]
    _ = _ := by simp

end Binet

section Cotangent

open ProjectiveCurvature ChartMetricGreen FubiniStudyChart ProjectiveOneForms
variable {s p : ℕ}

abbrev Face (s p : ℕ) := {J : Finset (Fin s) // J.card = p}

def order (J : Face s p) : Fin p ↪o Fin s := J.val.orderEmbOfFin J.property

def graph (z : Z s) : Matrix (Slot s) (Fin s) ℂ
  | none,j => conj (z j)
  | some i,j => if i=j then 1 else 0

def graphCols (z : Z s) (J : Face s p) : Matrix (Slot s) (Fin p) ℂ :=
  (graph z).submatrix id (order J)

def alternates (z : Z s) : Matrix (Fin p → Slot s) (Face s p) ℂ :=
  fun w J => (rightMinor (graphCols z J) w).det

/-- The induced Gram on the increasing p-forms is the determinant of
the corresponding p-by-p submatrix of the covector Gram. -/
def minorGram (z : Z s) : Matrix (Face s p) (Face s p) ℂ :=
  fun J K => ((cotangent z).submatrix (order J) (order K)).det

private theorem cot_graph (z : Z s) (J K : Face s p) :
    (cotangent z).submatrix (order J) (order K) =
      fsDen z • ((graphCols z J).conjTranspose * graphCols z K) := by
  ext i j
  simp only [Matrix.submatrix_apply,cotangent_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,Matrix.conjTranspose_apply,graphCols,id_eq,Fintype.sum_option,graph]
  simp [ite_mul,mul_ite, eq_comm, mul_comm, add_comm]

theorem minor_gram_formula (z : Z s) :
    minorGram (s := s) (p := p) z =
    ((fsDen z)^p / (Fintype.card (Perm (Fin p)):ℂ)) • ((alternates z).conjTranspose * alternates z) := by
  ext J K
  let X := graphCols z J
  let Y := graphCols z K
  have h := ordered_binet X.conjTranspose Y
  have tag (w : Fin p → Slot s) : (leftMinor X.conjTranspose w).det =
      conj ((rightMinor X w).det) :=
    Matrix.det_conjTranspose (rightMinor X w)
  simp_rw [tag] at h
  change ((cotangent z).submatrix (order J) (order K)).det =
    (fsDen z ^ p / (Fintype.card (Perm (Fin p)):ℂ)) *
    (∑ w, conj ((rightMinor X w).det) * (rightMinor Y w).det)
  rw [h,cot_graph,Matrix.det_smul,Fintype.card_fin]
  have n : (Fintype.card (Perm (Fin p)):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  dsimp only [X,Y]
  field_simp <;> ring

theorem ordered_row (z : Z s) (J K : Face s p) :
    alternates z (fun i => some (order J i)) K = if J=K then 1 else 0 := by
  let A : Matrix (Fin p) (Fin p) ℂ := rightMinor (graphCols z K) (fun i => some (order J i))
  have e (i j) : A i j = if order J i = order K j then 1 else 0 := rfl
  change A.det = _
  by_cases he : J=K
  · subst K
    have idM : A=1 := by
      ext i j
      simp only [e,Matrix.one_apply,(order J).injective.eq_iff]
    rw [idM,Matrix.det_one,if_pos rfl]
  · rw [if_neg he]
    have hn : ¬J.val ⊆ K.val := fun h => he (Subtype.ext (Finset.eq_of_subset_of_card_le h
      (le_of_eq (K.property.trans J.property.symm))))
    obtain ⟨b,bJ,bK⟩ := Finset.not_subset.mp hn
    let i := (J.val.orderIsoOfFin J.property).symm ⟨b,bJ⟩
    have hi : order J i = b := congrArg Subtype.val ((J.val.orderIsoOfFin J.property).apply_symm_apply _)
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    rw [e,hi,if_neg]
    intro hh
    exact bK (hh ▸ (K.val.orderIsoOfFin K.property j).property)

theorem alternates_injective (z : Z s) : Function.Injective (alternates z (p := p)).mulVec := by
  intro x y h
  funext J
  have eq := congrFun h (fun i => some (order J i))
  simpa [Matrix.mulVec,dotProduct,ordered_row,ite_mul] using eq

theorem minorGram_det (z : Z s) : IsUnit (minorGram (p := p) z).det := by
  rw [minor_gram_formula,Matrix.det_smul]
  apply IsUnit.mul
  · apply IsUnit.pow
    exact isUnit_iff_ne_zero.mpr (div_ne_zero (pow_ne_zero _ (denominator_ne z))
      (by exact_mod_cast Fintype.card_ne_zero))
  · rw [←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_injective_iff_isUnit]
    intro x y h
    apply sub_eq_zero.mp
    apply alternates_injective z
    rw [Matrix.mulVec_zero]
    apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero (alternates z) (x-y)).mp
    rw [Matrix.mulVec_sub,h,sub_self]

end Cotangent

#print axioms minorGram_det
#print axioms ordered_binet
end ADMath.AlternatingGram
