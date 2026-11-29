import ADMath.Orthogonality
import ADMath.Truncation

/-!
# The full one-variable quotient for the zero ideal

In one variable all Drury--Arveson monomials have squared norm one.
The backward formula deletes the constant coefficient. The compressed
commutator on the full space is the negative constant-mode projection.
-/

noncomputable section
open scoped BigOperators
open MvPolynomial
namespace ADMath.Hardy

abbrev P := Poly 1
abbrev Exp := Exponent 1

def shift (i : Fin 1) (f : P) : P := f * X i

theorem weight (a : Exp) : daWeight a = 1 := by
  simp [daWeight, multiFactorial, Fin.prod_univ_one, Fin.sum_univ_one,
    Nat.factorial_ne_zero]

private theorem minusPlus (a : Exp) {i : Fin 1} (h : a i ≠ 0) :
    a - Finsupp.single i 1 + Finsupp.single i 1 = a := by
  apply tsub_add_cancel_of_le
  exact Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h)

theorem coeff_backward (f : P) (i : Fin 1) (a : Exp) :
    coeff a (backward i f) = coeff (a + Finsupp.single i 1) f := by
  classical
  have hs (b : Exp) : (∑ j : Fin 1, (b j : ℂ)) = b i := by
    rw [Fin.sum_univ_one, Subsingleton.elim (0:Fin 1) i]
  unfold backward
  rw [coeff_sum]
  simp only [coeff_monomial, hs]
  rw [Finset.sum_eq_single (a + Finsupp.single i 1)]
  · have hC : (a i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a i)
    simp [Finsupp.add_apply, Finsupp.single_eq_same, add_tsub_cancel_right, hC]
  · intro b _ hb
    by_cases zero : b i = 0
    · simp [zero]
    · have hne : b - Finsupp.single i 1 ≠ a := by
        intro eq
        exact hb ((minusPlus b zero).symm.trans (congrArg (· + Finsupp.single i 1) eq))
      simp [hne]
  · intro ha
    simp [not_mem_support_iff.mp ha]

theorem back_then_shift (f : P) (i : Fin 1) :
    shift i (backward i f) = f - C (coeff 0 f) := by
  ext a
  rw [shift, coeff_mul_X', coeff_sub, coeff_C]
  by_cases h : a i = 0
  · have h0 : a = 0 := by
      apply Finsupp.ext
      intro j
      simpa only [Subsingleton.elim j i, Finsupp.zero_apply] using h
    simp [h0]
  · have hn : a ≠ 0 := by intro hz; simp [hz] at h
    simp [Finsupp.mem_support_iff, h, Ne.symm hn, coeff_backward, minusPlus a h]

theorem pair_shift_adjoint (f g : P) (i : Fin 1) :
    daPair (shift i f) g = daPair f (backward i g) := by
  classical
  simp [shift, daPair, support_mul_X, Finset.sum_map, addRightEmbedding_apply,
    coeff_mul_X, coeff_backward, weight]

theorem pair_shift_isometry (f g : P) (i : Fin 1) :
    daPair (shift i f) (shift i g) = daPair f g := by
  classical
  simp [shift, daPair, support_mul_X, Finset.sum_map, addRightEmbedding_apply,
    coeff_mul_X, weight]

theorem pair_constant_left (c : ℂ) (g : P) :
    daPair (C c) g = c * star (coeff 0 g) := by
  classical
  unfold daPair
  rw [Finset.sum_eq_single 0]
  · simp [weight]
  · intro a _ ha
    simp [coeff_C, Ne.symm ha]
  · intro ha
    have h0 := not_mem_support_iff.mp ha
    simp only [coeff_zero_C] at h0
    simp [h0]

theorem pair_one_right (f : P) : daPair f 1 = coeff 0 f := by
  classical
  unfold daPair
  rw [Finset.sum_eq_single 0]
  · simp [weight]
  · intro a _ ha
    simp [coeff_one, Ne.symm ha]
  · intro ha
    simp [not_mem_support_iff.mp ha]

theorem commutator_is_negative_constant (i j : Fin 1) (f g : P) :
    commutatorForm shift i j f g = -(coeff 0 f * star (coeff 0 g)) := by
  have hji : j = i := Subsingleton.elim _ _
  subst j
  unfold commutatorForm
  rw [← pair_shift_adjoint, back_then_shift, daPair_sub_left, pair_constant_left,
      pair_shift_isometry]
  abel

private theorem core_all (f : P) : InQuotientCore (⊥ : Ideal P) f := by
  intro g hg
  have hz : g = 0 := hg
  simp [hz, daPair]

theorem shift_represents : RepresentsCompression (⊥ : Ideal P) shift := by
  intro i f _
  exact ⟨core_all _, by simp [shift, mul_comm]⟩

theorem coefficient_constant_bound (f : P) : ‖coeff 0 f‖ ≤ daNorm f := by
  classical
  calc
    ‖coeff 0 f‖ = Real.sqrt (Complex.normSq (coeff 0 f)) := by
      rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ daNorm f := by
      unfold daNorm
      simp only [weight, mul_one]
      apply Real.sqrt_le_sqrt
      by_cases h : (0 : Exp) ∈ f.support
      · exact Finset.single_le_sum (fun a _ => Complex.normSq_nonneg (coeff a f)) h
      · rw [not_mem_support_iff.mp h, Complex.normSq_zero]
        exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem rank_zero_bound (i j : Fin 1) : HasApprox (⊥ : Ideal P) shift i j 0 1 := by
  refine ⟨Fin.elim0, Fin.elim0, (fun l => Fin.elim0 l), ?_⟩
  intro f g _ _
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
    commutator_is_negative_constant, norm_neg, norm_mul, norm_star, one_mul]
  exact mul_le_mul (coefficient_constant_bound f) (coefficient_constant_bound g)
    (norm_nonneg _) (Real.sqrt_nonneg _)

/-- One rank-one summand, with u = −1 and v = 1, represents the form exactly. -/
theorem rank_one_exact (i j : Fin 1) : HasApprox (⊥ : Ideal P) shift i j 1 0 := by
  refine ⟨fun _ => C (-1), fun _ => 1, fun _ => ⟨core_all _, core_all _⟩, ?_⟩
  intro f g _ _
  simp only [Fin.sum_univ_one, commutator_is_negative_constant, pair_one_right,
    pair_constant_left, neg_one_mul, mul_neg, sub_self, norm_zero, zero_mul]
  exact le_rfl

theorem weak_endpoint : WeakEndpoint 1 (⊥ : Ideal P) shift := by
  intro i j
  refine ⟨1, zero_le_one, ?_⟩
  intro k
  cases k with
  | zero => simpa using rank_zero_bound i j
  | succ k =>
    apply ((rank_one_exact i j).largerRank (Nat.succ_le_succ (Nat.zero_le k))).largerError
    positivity

theorem strong_schatten {p : ℝ} (hp : 0 < p) : StrongSchatten p (⊥ : Ideal P) shift := by
  intro i j
  let e := fun k : ℕ => if k = 0 then (1 : ℝ) else 0
  refine ⟨e, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k = 0 <;> simp [e,hk]
  · apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    have h : k ≠ 0 := by simpa using hk
    simp [e, h, Real.zero_rpow hp.ne']
  · intro k
    cases k with
    | zero => simpa [e] using rank_zero_bound i j
    | succ k =>
      simpa [e] using (rank_one_exact i j).largerRank (Nat.succ_le_succ (Nat.zero_le k))

end ADMath.Hardy
