import ADMath.ResolutionParameter
import ADMath.TensorMetric

/-! Linear substitutions on the actual polynomial resolution, including the
transverse scaling used in the moving affine chart. -/
noncomputable section
open MvPolynomial
open scoped ComplexConjugate
namespace ADMath.ResolutionScaling
open IdealLimits ResolutionStep ResolutionFamily
variable {d : ℕ}

def linearForms (M : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) : Poly d :=
  ∑ i, C (M i j) * X i

def substitute (M : Matrix (Fin d) (Fin d) ℂ) : Poly d →ₐ[ℂ] Poly d :=
  aeval (linearForms M)

theorem substitute_degree (M : Matrix (Fin d) (Fin d) ℂ) {n} {f : Poly d}
    (hf : f.IsHomogeneous n) : (substitute M f).IsHomogeneous n := by
  simpa only [one_mul] using hf.aeval (linearForms M) (fun j =>
    IsHomogeneous.sum _ _ 1 (fun _ _ => isHomogeneous_C_mul_X _ _))

theorem substitute_mul (M N : Matrix (Fin d) (Fin d) ℂ) :
    (substitute M).comp (substitute N) = substitute (M * N) := by
  apply algHom_ext
  intro j
  simp only [AlgHom.comp_apply,substitute,aeval_X,linearForms,map_sum,map_mul,aeval_C,
    algebraMap_eq,Finset.mul_sum,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem substitute_one : substitute (1 : Matrix (Fin d) (Fin d) ℂ) = AlgHom.id ℂ _ := by
  apply algHom_ext
  intro j
  simp [substitute,linearForms,Matrix.one_apply,ite_mul]

def change (M N : Matrix (Fin d) (Fin d) ℂ) (hm : M*N=1) (hn : N*M=1) :
    Poly d ≃ₐ[ℂ] Poly d :=
  AlgEquiv.ofAlgHom (substitute M) (substitute N)
    (by rw [substitute_mul,hm,substitute_one]) (by rw [substitute_mul,hn,substitute_one])

def scaleMatrix (ell : Fin d → ℂ) (r : ℝ) : Matrix (Fin d) (Fin d) ℂ := Matrix.of (TensorMetric.transverse ell r)

/-- Matrix multiplication of two transverse scalings in the same chart. -/
theorem transverse_mul (ell : Fin d → ℂ) (h : ∑ i, ‖ell i‖^2=1) (r s : ℝ) :
    scaleMatrix ell r *
      scaleMatrix ell s = scaleMatrix ell (r*s) := by
  ext i j
  change TensorMetric.act (TensorMetric.transverse ell r)
    (fun k => TensorMetric.transverse ell s k j) i = _
  rw [TensorMetric.transverse_act]
  simp_rw [mul_comm (ell _) (TensorMetric.transverse ell s _ j)]
  rw [TensorMetric.transverse_fixes ell h s]
  simp only [scaleMatrix,Matrix.of_apply,TensorMetric.transverse,Complex.ofReal_mul]
  split <;> ring

theorem transverse_one (ell : Fin d → ℂ) :
    scaleMatrix ell 1 = 1 := by
  ext i j
  simp [scaleMatrix,TensorMetric.transverse,Matrix.one_apply]

def transverseChange (ell : Fin d → ℂ) (unit : ∑ i, ‖ell i‖^2=1) (r : ℝ) (hr : 0<r) :
    Poly d ≃ₐ[ℂ] Poly d :=
  change (scaleMatrix ell r) (scaleMatrix ell r⁻¹)
    (by rw [transverse_mul ell unit,mul_inv_cancel₀ hr.ne',transverse_one])
    (by rw [transverse_mul ell unit,inv_mul_cancel₀ hr.ne',transverse_one])

def PreservesDegree (e : Poly d ≃ₐ[ℂ] Poly d) : Prop :=
  ∀ {n} {f : Poly d}, f.IsHomogeneous n → (e f).IsHomogeneous n

theorem commutes_component (e : Poly d ≃ₐ[ℂ] Poly d) (he : PreservesDegree e)
    (n : ℕ) (f : Poly d) : homogeneousComponent n (e f) = e (homogeneousComponent n f) := by
  rw [← sum_homogeneousComponent f]
  simp only [map_sum]

  apply Finset.sum_congr rfl
  intro j _
  rw [homogeneousComponent_of_mem (he (homogeneousComponent_isHomogeneous j f)),
    homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous j f)]
  split <;> simp

/-- Pullback along the inverse gives the image ideal with a transparent
membership test, including in the degenerate ideals zero and one. -/
def imageIdeal (e : Poly d ≃ₐ[ℂ] Poly d) (I : Ideal (Poly d)) : Ideal (Poly d) :=
  Ideal.comap e.symm.toRingEquiv.toRingHom I

theorem image_graded (e : Poly d ≃ₐ[ℂ] Poly d) (he : PreservesDegree e.symm)
    {I : Ideal (Poly d)} (hI : GradedIdeal I) : GradedIdeal (imageIdeal e I) := by
  intro f hf n
  change e.symm (homogeneousComponent n f) ∈ I
  rw [← commutes_component _ he]
  exact hI _ hf n

def sliceEquiv (e : Poly d ≃ₐ[ℂ] Poly d) (he : PreservesDegree e)
    (hi : PreservesDegree e.symm) (I : Ideal (Poly d)) (n : ℕ) :
    idealSlice I n ≃ₗ[ℂ] idealSlice (imageIdeal e I) n where
  toFun x := ⟨⟨e x.val.val,he x.val.property⟩,by
    change e.symm (e x.val.val) ∈ I
    simpa only [AlgEquiv.symm_apply_apply] using x.property⟩
  invFun x := ⟨⟨e.symm x.val.val,hi x.val.property⟩,x.property⟩
  left_inv x := Subtype.ext (Subtype.ext (e.symm_apply_apply _))
  right_inv x := Subtype.ext (Subtype.ext (e.apply_symm_apply _))
  map_add' x y := Subtype.ext (Subtype.ext (map_add e _ _))
  map_smul' a x := Subtype.ext (Subtype.ext (map_smul e a _))

theorem image_hilbert (e : Poly d ≃ₐ[ℂ] Poly d) (he : PreservesDegree e)
    (hi : PreservesDegree e.symm) (I : Ideal (Poly d)) (n : ℕ) :
    hilbertValue (imageIdeal e I) n = hilbertValue I n := by
  have h₁ := Submodule.finrank_quotient_add_finrank (idealSlice I n)
  have h₂ := Submodule.finrank_quotient_add_finrank (idealSlice (imageIdeal e I) n)
  rw [← (sliceEquiv e he hi I n).finrank_eq] at h₂
  unfold hilbertValue
  omega

def row (e : Poly d ≃ₐ[ℂ] Poly d) {r} (x : Rows d r) : Rows d r := fun i => e (x i)

@[simp] theorem row_zero (e : Poly d ≃ₐ[ℂ] Poly d) {r} :
    row e (0 : Rows d r) = 0 := by funext i; exact map_zero e

@[simp] theorem row_cancel (e : Poly d ≃ₐ[ℂ] Poly d) {r} (x : Rows d r) :
    row e (row e.symm x) = x := funext fun i => e.apply_symm_apply (x i)

theorem row_injective (e : Poly d ≃ₐ[ℂ] Poly d) {r} :
    Function.Injective (row e : Rows d r → _) :=
  fun _ _ h => funext fun i => e.injective (congrFun h i)

theorem row_act (e : Poly d ≃ₐ[ℂ] Poly d) {r c} (g : Fin c → Rows d r) (x : Rows d c) :
    row e (act g x) = act (fun i => row e (g i)) (row e x) := by
  funext i
  simp [row,act,map_sum,map_mul]

theorem truncated_image (e : Poly d ≃ₐ[ℂ] Poly d) (hi : PreservesDegree e.symm)
    (I : Ideal (Poly d)) (D : ℕ) (p : Poly d) :
    truncated (imageIdeal e I) D p ↔ truncated I D (e.symm p) := by
  unfold truncated
  change (_ ∧ _) ↔ (e.symm p ∈ I ∧ _)
  simp only [commutes_component _ hi, EmbeddingLike.map_eq_zero_iff]
  rfl

theorem transport (e : Poly d ≃ₐ[ℂ] Poly d) (he : PreservesDegree e)
    (hi : PreservesDegree e.symm) {I : Ideal (Poly d)} {D n B} (hB : Resolves I D n B) :
    Resolves (imageIdeal e I) D n (fun j i => row e (B j i)) := by
  have eq_at (j) (x : Rows d (n (j+1))) :
      act (fun i => row e (B j i)) x = row e (act (B j) (row e.symm x)) := by
    rw [row_act,row_cancel]
  refine ⟨?_,fun j i l => he (hB.degrees j i l),?_,?_,?_⟩
  · intro h
    rw [truncated_image e hi,← hB.bottom]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨row e.symm x,?_⟩
      rw [eq_at] at hx
      funext i
      exact e.injective (by simpa only [AlgEquiv.apply_symm_apply] using congrFun hx i)
    · rintro ⟨x,hx⟩
      refine ⟨row e x,?_⟩
      rw [← row_act,hx]
      exact funext fun _ => e.apply_symm_apply h
  · intro j x
    rw [eq_at (j+1),← row_act,hB.comp_zero,row_zero]
  · intro j hj x hx
    rw [eq_at,← row_zero e] at hx
    obtain ⟨y,hy⟩ := hB.exact j hj _ (row_injective e hx)
    exact ⟨row e y,by rw [← row_act,hy,row_cancel]⟩
  · intro x y h
    rw [eq_at,eq_at] at h
    exact row_injective e.symm (hB.top_injective (row_injective e h))

theorem image_inverse (e : Poly d ≃ₐ[ℂ] Poly d) (I : Ideal (Poly d)) :
    imageIdeal e.symm (imageIdeal e I) = I := by
  ext p
  change e.symm (e p) ∈ I ↔ _
  rw [e.symm_apply_apply]

/-- A compact framed resolution for the rescaled ideal pulls back to an
actual resolution of the original ideal. Applying the same substitution
again recovers exactly the orthonormal columns of that compact parameter. -/
theorem compact_scaled_resolution (m : MonomialOrder (Fin d)) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (degreeSpace d k)) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ I : Ideal (Poly d), GradedIdeal I → (∀ k, hilbertValue I k = H k) →
      ∀ (ell : Fin d → ℂ) (unit : ∑ i, ‖ell i‖^2=1) (r : ℝ) (hr : 0<r),
      let e := transverseChange ell unit r hr
      ∃ p : ResolutionParameter.Param d D H,
        ResolutionParameter.ideal p = imageIdeal e I ∧
        Resolves I D (sizes d D H) (fun j i => row e.symm (ResolutionParameter.matrices p j i)) ∧
        ∀ j i, row e (row e.symm (ResolutionParameter.matrices p j i)) =
          ResolutionParameter.matrices p j i := by
  obtain ⟨D,hD,all,lift⟩ := ResolutionParameter.compact_resolution_family m H bound
  refine ⟨D,hD,?_⟩
  intro I gr hh ell unit r hr
  let e := transverseChange ell unit r hr
  have he : PreservesDegree e := fun hp => substitute_degree (scaleMatrix ell r) hp
  have hi : PreservesDegree e.symm := fun hp => substitute_degree (scaleMatrix ell r⁻¹) hp
  obtain ⟨p,hp⟩ := lift (imageIdeal e I) (image_graded e hi gr)
    (fun k => (image_hilbert e he hi I k).trans (hh k))
  have hB := (all p).2.2
  rw [hp] at hB
  refine ⟨p,hp,?_,fun j i => row_cancel e _⟩
  simpa only [image_inverse] using transport e.symm hi he hB

#print axioms transverseChange
#print axioms image_hilbert
#print axioms compact_scaled_resolution
end ADMath.ResolutionScaling
