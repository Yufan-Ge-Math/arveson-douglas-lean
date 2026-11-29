import ADMath.FreeEndpointSharpness
import Mathlib.Data.Fin.Tuple.Sort

/-! Finite-dimensional min-max lower bounds for the actual approximation
numbers of a Hilbert-space operator with an orthonormal eigenfamily. -/
noncomputable section
open Finset Set
open scoped InnerProductSpace ComplexConjugate
namespace ADMath.FreeEndpointObstruction
open CompletedQuotient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def synth {k : ℕ} (v : Fin k → E) : (Fin k → ℂ) →ₗ[ℂ] E where
  toFun x := ∑ j,x j • v j
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,smul_smul,Finset.smul_sum,RingHom.id_apply,smul_eq_mul]

theorem synth_norm {k : ℕ} {v : Fin k → E} (h : Orthonormal ℂ v) (x : Fin k → ℂ) :
    ‖synth v x‖^2 = ∑ j,‖x j‖^2 := by
  rw [@norm_sq_eq_re_inner ℂ]
  change RCLike.re (inner (𝕜:=ℂ) (∑ j,x j • v j) (∑ j,x j • v j))=_
  simp only [sum_inner,inner_smul_left,h.inner_right_fintype,Complex.conj_mul',Complex.normSq_eq_norm_sq,
    RCLike.re_to_complex,Complex.re_sum,←Complex.ofReal_pow,Complex.ofReal_re]

theorem minmax (T : E →L[ℂ] E) {k : ℕ} (v : Fin (k+1) → E) (h : Orthonormal ℂ v)
    (lam : Fin (k+1) → ℂ) (eig : ∀ i,T (v i)=lam i • v i) {c : ℝ} (c0 : 0≤c) (large : ∀ i,c≤‖lam i‖) :
    c ≤ approxNumber T k := by
  classical
  let S := synth v
  have injS : Function.Injective S := by
    intro x y e
    funext i
    calc
      x i = inner (𝕜:=ℂ) (v i) (S x) := (h.inner_right_fintype x i).symm
      _ = inner (𝕜:=ℂ) (v i) (S y) := congrArg _ e
      _ = y i := h.inner_right_fintype y i
  have lb (x : Fin (k+1) → ℂ) : c*‖S x‖≤‖T (S x)‖ := by
    have eq : T (S x)=S (fun i => x i*lam i) := by
      change T (∑ i,x i • v i)=_
      simp only [map_sum,map_smul,eig,smul_smul]; rfl
    apply (sq_le_sq₀ (mul_nonneg c0 (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow,eq,synth_norm h,synth_norm h,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [norm_mul,mul_pow,mul_comm (‖x i‖^2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c0 (large i) 2) (sq_nonneg _)
  apply le_csInf
  · refine ⟨‖T‖,0,?_,by simp⟩
    simp
  intro e he
  obtain ⟨A,rank,err⟩ := he
  let Y := LinearMap.range A.toLinearMap
  letI : FiniteDimensional ℂ Y := Module.rank_lt_aleph0_iff.mp (rank.trans_lt (Cardinal.nat_lt_aleph0 k))
  let R := A.toLinearMap.rangeRestrict.comp S
  have noninj : ¬Function.Injective R := by
    intro hi
    have dim := (LinearMap.finrank_le_finrank_of_injective hi).trans (Module.finrank_le_of_rank_le rank)
    simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Nat.not_succ_le_self] at dim
  obtain ⟨x,hx,hz⟩ : ∃ x, x≠0 ∧ R x=0 := by
    by_contra! no
    apply noninj
    intro x y he
    apply sub_eq_zero.mp
    by_contra hxy
    exact no _ hxy (by rw [map_sub,he,sub_self])
  have zero : A (S x)=0 := congrArg Subtype.val hz
  have pos : 0<‖S x‖ := norm_pos_iff.mpr (fun eq => hx (injS (eq.trans S.map_zero.symm)))
  have test := (T-A).le_opNorm (S x)
  rw [ContinuousLinearMap.sub_apply,zero,sub_zero] at test
  exact (le_of_mul_le_mul_right ((lb x).trans test) pos).trans err

/-- An orthonormal eigenfamily is dominated, including multiplicity, by
the decreasing sequence of approximation numbers in every finite subfamily. -/
theorem eigen_summable {ι : Type*} (T : E →L[ℂ] E) (v : ι → E) (h : Orthonormal ℂ v)
    (lam : ι → ℂ) (eig : ∀ i,T (v i)=lam i • v i) (p : ℕ)
    (hs : Summable (fun k => (approxNumber T k)^p)) : Summable (fun i => ‖lam i‖^p) := by
  classical
  apply summable_of_sum_le (c:=∑' k,(approxNumber T k)^p) (fun _ => by positivity)
  intro t
  let e := t.equivFin.symm
  let neg := fun i : Fin t.card => -‖lam (e i).val‖
  let perm := Tuple.sort neg
  let order : Fin t.card ≃ t := perm.trans e
  have decreasing : Antitone (fun i => ‖lam (order i).val‖) := by
    intro i j ij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort neg ij)
  have bound (k : Fin t.card) : ‖lam (order k).val‖≤approxNumber T k.val := by
    let inc := Fin.castLE (show k.val+1≤t.card from k.isLt)
    let f := fun i : Fin (k.val+1) => (order (inc i)).val
    have inj : Function.Injective f := Subtype.val_injective.comp (order.injective.comp (Fin.castLE_injective _))
    apply minmax T (v ∘ f) (h.comp f inj) (lam ∘ f) (fun i => eig (f i)) (norm_nonneg _)
    intro i
    exact decreasing (show inc i ≤ k from Nat.le_of_lt_succ i.isLt)
  calc
    (∑ a∈t, ‖lam a‖^p) = ∑ a : t,‖lam a.val‖^p := (Finset.sum_coe_sort t _).symm
    _ = ∑ k : Fin t.card, ‖lam (order k).val‖^p := (Equiv.sum_comp order _).symm
    _ ≤ ∑ k : Fin t.card, (approxNumber T k.val)^p := sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (bound k) p
    _ = ∑ k∈range t.card, (approxNumber T k)^p := Fin.sum_univ_eq_sum_range (fun k => (approxNumber T k)^p) t.card
    _ ≤ _ := hs.sum_le_tsum _ (fun k _ => pow_nonneg (approx_nonneg T k) _)

open FreeEndpointSharpness
open scoped ADMath.CompletedQuotient

/-- For the free Drury–Arveson module in d≥2 variables, the strong endpoint
fails in precisely the approximation-number convention of PaperTheorem. -/
theorem free_not_schatten (r : ℕ) {i j : Fin (r+1)} (ne : i≠j) :
    ¬Summable (fun k => (approxNumber (commutator (⊥ : Ideal (Poly (r+1))) i i) k)^((r+1:ℕ):ℝ)) := by
  intro hs
  have h := eigen_summable (commutator (⊥ : Ideal (Poly (r+1))) i i) (@unit (r+1)) orthonormal
    (fun a => (eigen a.2 i:ℂ)) (fun a => unit_eigen a i) (r+1) (by simpa only [Real.rpow_natCast] using hs)
  exact eigenvalue_divergence r ne (by simpa only [Complex.norm_real,Real.norm_eq_abs] using h)

#print axioms free_not_schatten
#print axioms minmax
end ADMath.FreeEndpointObstruction
