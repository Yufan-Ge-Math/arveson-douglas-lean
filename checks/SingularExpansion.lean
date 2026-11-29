import SingularValues

/-! The approximation numbers of a Hilbert-space operator agree with an
ordered complete right singular expansion. Only strictly positive modes
need vectors. A finite list is extended by zero and the kernel may have
arbitrary dimension. No rate of decay, compactness or estimate for the
approximation numbers enters the hypotheses. -/
noncomputable section
open Finset Submodule
open scoped InnerProductSpace
namespace ADMath.SingularExpansion
open CompletedQuotient SingularValues
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The completeness condition is Parseval's identity for the quadratic
form of T†T. The ordering distinguishes individual vectors even when
several eigenvalues coincide. -/
theorem approx_eq (T : E →L[ℂ] E) (σ : ℕ → ℝ) (pos : ∀ n,0≤σ n) (decr : Antitone σ)
    (v : ℕ → E) (on : Orthonormal ℂ (fun i : {n : ℕ // 0<σ n} => v i.val))
    (eig : ∀ n,0<σ n → T.adjoint (T (v n)) = ((σ n : ℂ)^2) • v n)
    (complete : ∀ x:E, HasSum (fun i : {n : ℕ // 0<σ n} =>
      (σ i.val)^2 * ‖inner (𝕜:=ℂ) (v i.val) x‖^2) (‖T x‖^2)) (k : ℕ) :
    approxNumber T k = σ k := by
  classical
  apply le_antisymm
  · let F := (range k).image v
    let W := span ℂ (F : Set E)
    have dimW : Module.rank ℂ W ≤ k :=
      (rank_span_finset_le (R:=ℂ) F).trans (by exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range k))
    letI : FiniteDimensional ℂ W := Module.rank_lt_aleph0_iff.mp (dimW.trans_lt (Cardinal.nat_lt_aleph0 k))
    let A := (T.comp W.subtypeL).comp W.orthogonalProjection
    apply approx_le T A
    · exact (LinearMap.rank_comp_le_left _ _).trans ((rank_range_le _).trans dimW)
    · apply (T-A).opNorm_le_bound (pos k)
      intro x
      let y := x-(W.orthogonalProjection x:E)
      have normy : ‖y‖≤‖x‖ := by
        have hh := Wᗮ.orthogonalProjection.le_opNorm x
        have hle := Wᗮ.orthogonalProjection_norm_le
        change ‖x-(W.orthogonalProjection x:E)‖≤‖x‖
        rw [← Submodule.orthogonalProjection_orthogonal_val]
        exact hh.trans ((mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_eq (one_mul _))
      have term (i : {n:ℕ // 0<σ n}) :
          (σ i.val)^2 * ‖inner (𝕜:=ℂ) (v i.val) y‖^2 ≤
          (σ k)^2 * ‖inner (𝕜:=ℂ) (v i.val) y‖^2 := by
        by_cases hi : i.val < k
        · have memW : v i.val ∈ W := subset_span (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
          have zero := (Submodule.sub_orthogonalProjection_mem_orthogonal (K:=W) x) (v i.val) memW
          change inner (𝕜:=ℂ) (v i.val) y=0 at zero
          simp [zero]
        · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pos i.val) (decr (Nat.le_of_not_gt hi)) 2)
            (sq_nonneg _)
      have le := hasSum_le term (complete y) (((on.inner_products_summable y).hasSum).mul_left ((σ k)^2))
      have bound : ‖T y‖^2 ≤ ((σ k)*‖x‖)^2 := by
        rw [mul_pow]
        exact le.trans (mul_le_mul_of_nonneg_left
          ((on.tsum_inner_products_le y).trans (pow_le_pow_left₀ (norm_nonneg _) normy 2)) (sq_nonneg _))
      change ‖T x - T (W.orthogonalProjection x : E)‖ ≤ _
      rw [← map_sub]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pos k) (norm_nonneg _))).mp bound
  · by_cases hk : 0<σ k
    · let incl (i:Fin (k+1)) : {n:ℕ // 0<σ n} := ⟨i.val,hk.trans_le (decr (Nat.le_of_lt_succ i.isLt))⟩
      have inj : Function.Injective incl := fun i j eq => Fin.ext (congrArg Subtype.val eq)
      exact finite_minmax T (fun i:Fin (k+1) => v i.val) (on.comp incl inj)
        (fun i => σ i.val) (fun i => eig i.val (incl i).property) (pos k)
        (fun i => decr (Nat.le_of_lt_succ i.isLt))
    · exact (le_of_not_gt hk).trans (approx_nonneg T k)


/-- For an actual full right spectral expansion of T†T, the quadratic
Parseval identity follows by pairing with x. All zero modes are omitted. -/
theorem energy_of_expansion {ι : Type*} (T : E →L[ℂ] E) (v : ι → E) (σ : ι → ℝ)
    (expansion : ∀ x:E, HasSum (fun i => ((σ i:ℂ)^2 * inner (𝕜:=ℂ) (v i) x) • v i)
      (T.adjoint (T x))) (x:E) :
    HasSum (fun i => (σ i)^2 * ‖inner (𝕜:=ℂ) (v i) x‖^2) (‖T x‖^2) := by
  apply Complex.hasSum_ofReal.mp
  have h := (expansion x).mapL (innerSL ℂ x)
  have term (i:ι) : inner (𝕜:=ℂ) x (((σ i:ℂ)^2 * inner (𝕜:=ℂ) (v i) x) • v i) =
      (((σ i)^2 * ‖inner (𝕜:=ℂ) (v i) x‖^2:ℝ):ℂ) := by
    rw [inner_smul_right, mul_assoc, ← inner_conj_symm x (v i), Complex.mul_conj']
    push_cast
    rfl
  simpa only [innerSL_apply,term,ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K,Complex.ofReal_pow] using h

/-- For a complete ordered spectral expansion of the positive operator
T†T, its square-root eigenvalues counted with multiplicities coincide
with approximation numbers. The hypotheses refer only to the Hilbert
space expansion and its orthonormal vectors. -/
theorem approx_eq_of_expansion (T : E →L[ℂ] E) (σ : ℕ → ℝ) (pos : ∀ n,0≤σ n)
    (decr : Antitone σ) (v : ℕ → E)
    (on : Orthonormal ℂ (fun i : {n : ℕ // 0<σ n} => v i.val))
    (expansion : ∀ x:E, HasSum (fun i : {n : ℕ // 0<σ n} =>
      ((σ i.val:ℂ)^2 * inner (𝕜:=ℂ) (v i.val) x) • v i.val) (T.adjoint (T x))) (k : ℕ) :
    approxNumber T k = σ k := by
  classical
  apply approx_eq T σ pos decr v on _ (energy_of_expansion T _ _ expansion) k
  intro n hn
  let a : {n:ℕ // 0<σ n} := ⟨n,hn⟩
  have h := expansion (v a.val)
  have term (j : {n:ℕ // 0<σ n}) :
      ((σ j.val:ℂ)^2 * inner (𝕜:=ℂ) (v j.val) (v a.val)) • v j.val =
      if j=a then ((σ n:ℂ)^2) • v n else 0 := by
    have δ := orthonormal_iff_ite.mp on j a
    change inner (𝕜:=ℂ) (v j.val) (v a.val) = _ at δ
    rw [δ]
    split_ifs with e
    · subst j; simp [a]
    · simp
  simp only [term] at h
  exact h.unique (hasSum_ite_eq a _)

#print axioms energy_of_expansion
#print axioms approx_eq_of_expansion

#print axioms approx_eq
end ADMath.SingularExpansion

