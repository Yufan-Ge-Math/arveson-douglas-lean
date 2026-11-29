import ADMath.Orthogonality

/-! The DA backward shift, its quotient-core adjoint identity and the explicit commutator. -/

noncomputable section
open scoped BigOperators
open MvPolynomial
namespace ADMath

def stepRatio {d : ℕ} (i : Fin d) (a : Exponent d) : ℝ :=
  ((a i : ℝ) + 1) / ((∑ j : Fin d, a j : ℕ) + 1 : ℝ)

theorem step_degree {d : ℕ} (i : Fin d) (a : Exponent d) :
    (∑ j : Fin d, (Finsupp.single i 1 + a : Exponent d) j) = (∑ j : Fin d, a j) + 1 := by
  classical
  simp [Finsupp.single_apply, Finset.sum_add_distrib, add_comm]

private theorem step_factorial {d : ℕ} (i : Fin d) (a : Exponent d) :
    multiFactorial (Finsupp.single i 1 + a) = (a i + 1) * multiFactorial a := by
  classical
  unfold multiFactorial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => (a j).factorial) (Finset.mem_univ i)]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  rw [Nat.add_comm 1, Nat.factorial_succ, Nat.mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  simp [Finsupp.single_apply, Ne.symm hji]

theorem step_weight {d : ℕ} (i : Fin d) (a : Exponent d) :
    daWeight (Finsupp.single i 1 + a) = daWeight a * stepRatio i a := by
  unfold daWeight stepRatio
  rw [step_factorial, step_degree, Nat.factorial_succ]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem backward_coeff {d : ℕ} (i : Fin d) (g : Poly d) (a : Exponent d) :
    coeff a (backward i g) = coeff (Finsupp.single i 1 + a) g * (stepRatio i a : ℂ) := by
  classical
  rw [backward, coeff_sum, Finset.sum_eq_single (Finsupp.single i 1 + a)]
  · simp only [coeff_monomial, add_tsub_cancel_left, if_true]
    have hden : (∑ j : Fin d, (((Finsupp.single i 1 + a : Exponent d) j : ℕ) : ℂ)) =
        ((∑ j : Fin d, a j : ℕ) : ℂ) + 1 := by
      exact_mod_cast step_degree i a
    rw [hden, stepRatio]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
    push_cast
    ring
  · intro t _ hne
    rw [coeff_monomial]
    split
    next h =>
      by_cases hi : t i = 0
      · simp [hi]
      · have ht : t = Finsupp.single i 1 + a := by
          rw [add_comm, ← h, Finsupp.sub_add_single_one_cancel hi]
        exact (hne ht).elim
    next => rfl
  · intro h
    simp [not_mem_support_iff.mp h]

/-- Multiplication by a coordinate and the given backward polynomial shift
are adjoint for all polynomials and every ambient dimension. -/
theorem daPair_coordinate_backward {d : ℕ} (i : Fin d) (f g : Poly d) :
    daPair (MvPolynomial.X i * f) g = daPair f (backward i g) := by
  classical
  simp only [daPair, support_X_mul, Finset.sum_map, addLeftEmbedding_apply, coeff_X_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [backward_coeff, step_weight, Complex.ofReal_mul, star_mul]
  have hr : star (stepRatio i a : ℂ) = (stepRatio i a : ℂ) := Complex.conj_ofReal _
  rw [hr]
  ring

private theorem pair_on' {d : ℕ} (f g : Poly d) (s : Finset (Exponent d))
    (hs : f.support ⊆ s) :
    daPair f g = ∑ a ∈ s, coeff a f * star (coeff a g) * (daWeight a : ℂ) := by
  classical
  apply Finset.sum_subset hs
  intro a _ ha
  simp [not_mem_support_iff.mp ha]

theorem daPair_conj_swap {d : ℕ} (f g : Poly d) :
    (starRingEnd ℂ) (daPair f g) = daPair g f := by
  classical
  let s := f.support ∪ g.support
  rw [pair_on' f g s (by intro a ha; simp [s, ha]),
      pair_on' g f s (by intro a ha; simp [s, ha]), map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul, map_mul]
  change star (coeff a f) * star (star (coeff a g)) * star (↑(daWeight a) : ℂ) =
    coeff a g * star (coeff a f) * (daWeight a : ℂ)
  have hr : star (↑(daWeight a) : ℂ) = (daWeight a : ℂ) := Complex.conj_ofReal _
  rw [star_star, hr]
  ac_rfl

/-- Coinvariance follows from the ideal property and the free adjoint identity. -/
theorem backward_mem_core {d : ℕ} {I : Ideal (Poly d)} {f : Poly d}
    (hf : InQuotientCore I f) (i : Fin d) : InQuotientCore I (backward i f) := by
  intro g hg
  rw [← daPair_conj_swap, ← daPair_coordinate_backward,
      ← daPair_conj_swap f, hf _ (I.mul_mem_left _ hg), map_zero, map_zero]

theorem compressed_coordinate_adjoint {d : ℕ} {I : Ideal (Poly d)}
    {R : Fin d → Poly d → Poly d} (hR : RepresentsCompression I R)
    (i : Fin d) {f g : Poly d} (hf : InQuotientCore I f) (hg : InQuotientCore I g) :
    daPair (R i f) g = daPair f (backward i g) := by
  rw [← daPair_coordinate_backward]
  have hdiff := hg _ (hR i f hf).2
  have hz : daPair (MvPolynomial.X i * f - R i f) g = 0 := by
    rw [← daPair_conj_swap, hdiff, map_zero]
  rw [daPair_sub_left, sub_eq_zero] at hz
  exact hz.symm

theorem commutatorForm_is_commutator {d : ℕ} {I : Ideal (Poly d)}
    {R : Fin d → Poly d → Poly d} (hR : RepresentsCompression I R)
    (i j : Fin d) {f g : Poly d} (hf : InQuotientCore I f) (hg : InQuotientCore I g) :
    commutatorForm R i j f g =
      daPair (R i (backward j f) - backward j (R i f)) g := by
  unfold commutatorForm
  rw [daPair_sub_left, compressed_coordinate_adjoint hR i (backward_mem_core hf j) hg]
  congr 1
  rw [← daPair_conj_swap (R j g), compressed_coordinate_adjoint hR j hg (hR i f hf).1,
      daPair_conj_swap]

#print axioms daPair_coordinate_backward
#print axioms backward_mem_core
#print axioms compressed_coordinate_adjoint
#print axioms commutatorForm_is_commutator

end ADMath
