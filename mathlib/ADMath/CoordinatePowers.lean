import ADMath.Examples

/-! # Projected Fischer gradient of a thickened coordinate hyperplane

For h = f Xₖ^(s+1), correcting by (∂ᵢ f) Xₖ^(s+1) leaves
(s+1) f Xₖ^s in direction k. An exponent a of f receives the extra
factor aₖ+s+1 when Xₖ is applied to f Xₖ^s. This proves the estimate
with constant s+1 for complex polynomials in every dimension.
-/
noncomputable section
open scoped BigOperators
open MvPolynomial

namespace ADMath

private def weightedSq {d : ℕ} (f : Poly d) (w : Exponent d → ℝ) : ℝ :=
  ∑ a ∈ f.support, Complex.normSq (coeff a f) * w a

private theorem weightedSq_mul_X {d : ℕ} (f : Poly d) (k : Fin d) (w : Exponent d → ℝ) :
    weightedSq (f * X k) w = weightedSq f (fun a => w (a + Finsupp.single k 1)) := by
  classical
  simp [weightedSq, Finset.sum_map, addRightEmbedding_apply]

private theorem weightedSq_mul_X_pow {d : ℕ} (f : Poly d) (k : Fin d) (s : ℕ)
    (w : Exponent d → ℝ) :
    weightedSq (f * X k ^ s) w = weightedSq f (fun a => w (a + Finsupp.single k s)) := by
  induction s generalizing w with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ← mul_assoc, weightedSq_mul_X, ih]
    simp [Finsupp.single_add, add_assoc]

theorem multiFactorial_succ {d : ℕ} (a : Exponent d) (k : Fin d) :
    multiFactorial (a + Finsupp.single k 1) = (a k + 1) * multiFactorial a := by
  classical
  have hj (j : Fin d) : ((a + Finsupp.single k 1 : Exponent d) j).factorial =
      (if j = k then a k + 1 else 1) * (a j).factorial := by
    by_cases h : j = k
    · subst j
      simp [Nat.factorial_succ]
    · simp [Finsupp.single_eq_of_ne (Ne.symm h), h]
  simp only [multiFactorial, hj, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

/-- Multiplication by Xₖ on the range of its s-th power increases the
squared Fischer norm by at least s+1. -/
theorem fischerSq_coordinate_gain {d : ℕ} (f : Poly d) (k : Fin d) (s : ℕ) :
    ((s + 1 : ℕ) : ℝ) * fischerSq (f * X k ^ s) ≤ fischerSq (f * X k ^ (s+1)) := by
  classical
  change _ * weightedSq _ (fun a => (multiFactorial a : ℝ)) ≤ weightedSq _ _
  rw [weightedSq_mul_X_pow, weightedSq_mul_X_pow]
  unfold weightedSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have he : a + Finsupp.single k (s+1) = (a + Finsupp.single k s) + Finsupp.single k 1 := by
    rw [Finsupp.single_add, add_assoc]
  dsimp only
  rw [he, multiFactorial_succ, Nat.cast_mul]
  have hh : ((s+1 : ℕ) : ℝ) ≤ (((a + Finsupp.single k s : Exponent d) k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show s + 1 ≤ (a + Finsupp.single k s : Exponent d) k + 1 by simp)
  have hc := Complex.normSq_nonneg (coeff a f)
  have hf : (0 : ℝ) ≤ multiFactorial (a + Finsupp.single k s) := Nat.cast_nonneg _
  calc
    _ = Complex.normSq (coeff a f) * (((s+1:ℕ):ℝ) * (multiFactorial (a + Finsupp.single k s) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hf) hc

theorem fischerSq_C_mul {d : ℕ} (c : ℂ) (f : Poly d) :
    fischerSq (C c * f) = Complex.normSq c * fischerSq f := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  rw [C_mul']
  have hs : (c • f).support = f.support := Finsupp.support_smul_eq hc
  simp only [fischerSq, hs, coeff_smul, smul_eq_mul, Complex.normSq_mul, Finset.mul_sum, mul_assoc]

private theorem homogeneous_factor_X {d n : ℕ} {k : Fin d} {q : Poly d}
    (h : (q * X k).IsHomogeneous (n+1)) : q.IsHomogeneous n := by
  intro a ha
  have hm : coeff (a + Finsupp.single k 1) (q * X k) ≠ 0 := by simpa using ha
  have hw := h hm
  simpa only [map_add, Finsupp.weight_single, Pi.one_apply, one_smul, Nat.add_right_cancel_iff] using hw

theorem gradientEstimate_coordinate_power {d : ℕ} (k : Fin d) (s : ℕ) :
    GradientEstimate (Ideal.span ({X k ^ (s+1)} : Set (Poly d))) := by
  classical
  refine ⟨((s+1:ℕ):ℝ), Nat.cast_nonneg _, ?_⟩
  intro n h hh hhom
  obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton'.mp hh
  let q : Poly d := f * X k ^ s
  let rem : Poly d := C ((s+1:ℕ):ℂ) * q
  let v : Fin d → Poly d := fun i => pderiv i f * X k ^ (s+1)
  have hq : q.IsHomogeneous n := by
    apply homogeneous_factor_X (k := k)
    simpa [q, pow_succ, mul_assoc] using hhom
  have herr (i : Fin d) : pderiv i (f * X k ^ (s+1)) - v i = if i = k then rem else 0 := by
    rw [pderiv_mul, pderiv_pow]
    by_cases h : i = k
    · subst i
      simp [v, rem, q, pderiv_X_self, map_natCast]
      ring
    · simp [v, h, pderiv_X_of_ne (Ne.symm h)]
  refine ⟨v, ?_, ?_⟩
  · intro i
    refine ⟨Ideal.mem_span_singleton'.mpr ⟨pderiv i f, rfl⟩, ?_⟩
    have hd : (pderiv i (f * X k ^ (s+1))).IsHomogeneous n := by
      simpa using (hhom.pderiv (i := i))
    have hr : (if i = k then rem else 0).IsHomogeneous n := by
      split
      · exact hq.C_mul _
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    have hv : v i = pderiv i (f * X k ^ (s+1)) - (if i = k then rem else 0) := by
      rw [← herr i, sub_sub_cancel]
    rw [hv]
    exact hd.sub hr
  · simp_rw [herr]
    simp only [apply_ite fischerSq, fischerSq_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, rem, q, fischerSq_C_mul, Complex.normSq_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (fischerSq_coordinate_gain f k s) (Nat.cast_nonneg _)

end ADMath

#print axioms ADMath.fischerSq_coordinate_gain
#print axioms ADMath.gradientEstimate_coordinate_power
