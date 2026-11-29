import ADMath.FreeEndpointObstruction
import ADMath.VerifiedAlgebraicQuotients

/-! Singular values expressed through the actual Hilbert adjoint. Each
orthonormal vector counts once, including vectors in the same eigenspace.
Indices of approximation numbers and ordered singular values start at zero. -/
noncomputable section
open Finset Set
open scoped InnerProductSpace ComplexConjugate
namespace ADMath.SingularValues
open CompletedQuotient FreeEndpointObstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The squared norm on a finite span of right singular vectors is diagonal. -/
theorem norm_synthesis {k : ℕ} (T : E →L[ℂ] E) (v : Fin k → E) (h : Orthonormal ℂ v)
    (σ : Fin k → ℝ) (eig : ∀ i, T.adjoint (T (v i)) = ((σ i : ℂ)^2) • v i)
    (x : Fin k → ℂ) :
    ‖T (synth v x)‖^2 = ∑ i, ‖x i‖^2 * (σ i)^2 := by
  have diag : T.adjoint (T (synth v x)) = synth v (fun i => x i * (σ i : ℂ)^2) := by
    change T.adjoint (T (∑ i,x i • v i))=_
    simp only [map_sum, map_smul, eig, smul_smul]; rfl
  rw [@norm_sq_eq_re_inner ℂ, ← ContinuousLinearMap.adjoint_inner_right, diag]
  change RCLike.re (inner (𝕜:=ℂ) (∑ i,x i • v i) (∑ i,(x i*(σ i:ℂ)^2) • v i))=_
  simp only [sum_inner, inner_smul_left, h.inner_right_fintype, ← mul_assoc,
    Complex.conj_mul', Complex.normSq_eq_norm_sq, RCLike.re_to_complex, Complex.re_sum,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- For k+1 orthonormal right singular vectors whose singular values are
at least c, every rank-at-most-k approximation has error at least c. -/
theorem finite_minmax (T : E →L[ℂ] E) {k : ℕ} (v : Fin (k+1) → E) (h : Orthonormal ℂ v)
    (σ : Fin (k+1) → ℝ) (eig : ∀ i,T.adjoint (T (v i))=((σ i:ℂ)^2) • v i)
    {c : ℝ} (c0 : 0≤c) (large : ∀ i,c≤σ i) : c≤approxNumber T k := by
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
    apply (sq_le_sq₀ (mul_nonneg c0 (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, norm_synthesis T v h σ eig, synth_norm h, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_comm (c^2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c0 (large i) 2) (sq_nonneg _)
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

/-- A decreasing sequence of actual singular values, with multiplicity,
is pointwise bounded by the corresponding approximation numbers. -/
theorem ordered_le (T : E →L[ℂ] E) (v : ℕ → E) (h : Orthonormal ℂ v)
    (σ : ℕ → ℝ) (pos : ∀ k,0≤σ k) (decr : Antitone σ)
    (eig : ∀ i,T.adjoint (T (v i))=((σ i:ℂ)^2) • v i) (k : ℕ) :
    σ k ≤ approxNumber T k := by
  exact finite_minmax T (v ∘ Fin.val) (h.comp Fin.val Fin.val_injective)
    (σ ∘ Fin.val) (fun i => eig i.val) (pos k) (fun i => decr (Nat.le_of_lt_succ i.isLt))

/-- Summability for every orthonormal right singular family, including
finite families and every real exponent p>0. No ordering is required. -/
theorem summable_family {ι : Type*} (T : E →L[ℂ] E) (v : ι → E) (h : Orthonormal ℂ v)
    (σ : ι → ℝ) (pos : ∀ i,0≤σ i) (eig : ∀ i,T.adjoint (T (v i))=((σ i:ℂ)^2) • v i)
    {p : ℝ} (hp : 0<p) (hs : Summable fun k => (approxNumber T k)^p) :
    Summable fun i => (σ i)^p := by
  classical
  apply summable_of_sum_le (c:=∑' k,(approxNumber T k)^p) (fun i => Real.rpow_nonneg (pos i) _)
  intro t
  let e := t.equivFin.symm
  let neg := fun i : Fin t.card => -σ (e i).val
  let order : Fin t.card ≃ t := (Tuple.sort neg).trans e
  have decreasing : Antitone (fun i => σ (order i).val) := by
    intro i j ij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort neg ij)
  have bound (k : Fin t.card) : σ (order k).val≤approxNumber T k.val := by
    let inc := Fin.castLE (show k.val+1≤t.card from k.isLt)
    let f := fun i : Fin (k.val+1) => (order (inc i)).val
    have inj : Function.Injective f := Subtype.val_injective.comp (order.injective.comp (Fin.castLE_injective _))
    exact finite_minmax T (v ∘ f) (h.comp f inj) (σ ∘ f) (fun i => eig (f i))
      (pos _) (fun i => decreasing (show inc i ≤ k from Nat.le_of_lt_succ i.isLt))
  calc
    (∑ a∈t,(σ a)^p) = ∑ a:t,(σ a.val)^p := (Finset.sum_coe_sort t _).symm
    _ = ∑ k:Fin t.card,(σ (order k).val)^p := (Equiv.sum_comp order _).symm
    _ ≤ ∑ k:Fin t.card,(approxNumber T k.val)^p :=
      sum_le_sum fun k _ => Real.rpow_le_rpow (pos _) (bound k) hp.le
    _ = ∑ k∈range t.card,(approxNumber T k)^p := Fin.sum_univ_eq_sum_range (fun k => (approxNumber T k)^p) t.card
    _ ≤ _ := hs.sum_le_tsum _ (fun k _ => Real.rpow_nonneg (approx_nonneg T k) _)

open scoped ADMath.CompletedQuotient

theorem commutator_ordered {d m : ℕ} {I : Ideal (Poly d)} (proper : I≠⊤)
    (graded : GradedIdeal I) (dimI : HasDimension I m) (hm : 0<m)
    (i j : Fin d) (v : ℕ → quotient I) (h : Orthonormal ℂ v)
    (σ : ℕ → ℝ) (pos : ∀ k,0≤σ k) (decr : Antitone σ)
    (eig : ∀ k,(commutator I i j).adjoint (commutator I i j (v k))=((σ k:ℂ)^2) • v k) :
    (∃ C:ℝ,0≤C ∧ ∀ k:ℕ,σ k ≤ C*((k:ℝ)+1)^(-1/(m:ℝ))) ∧
      ∀ p:ℝ,(m:ℝ)<p → Summable (fun k => (σ k)^p) := by
  obtain ⟨⟨C,hC,weak⟩,strong⟩ := (VerifiedHomogeneous.paper d I proper graded).2 m hm dimI i j
  exact ⟨⟨C,hC,fun k => (ordered_le _ v h σ pos decr eig k).trans (weak k)⟩,
    fun p hp => summable_family _ v h σ pos eig ((Nat.cast_pos.mpr hm).trans hp) (strong p hp)⟩

#print axioms finite_minmax
#print axioms ordered_le
#print axioms summable_family
#print axioms commutator_ordered
end ADMath.SingularValues

