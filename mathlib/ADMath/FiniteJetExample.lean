import ADMath.PrincipalIdeal

/-! The finite-jet illustration in Section 3. A lift of one through
X-ε has forced constant coefficient -1/ε at every truncation order. -/
noncomputable section
open Polynomial
namespace ADMath.FiniteJetExample

theorem lift (ε : ℂ) (ne : ε ≠ 0) (k : ℕ) : ∃ f g : ℂ[X],
    (X-C ε)*f = 1 + X^(k+1)*g := by
  have id : C ε * C ε⁻¹ = (1 : ℂ[X]) := by rw [←C_mul,mul_inv_cancel₀ ne,C_1]
  induction k with
  | zero =>
    refine ⟨-C ε⁻¹,-C ε⁻¹,?_⟩
    simp only [zero_add,pow_one,mul_neg,sub_mul,id]; ring
  | succ k ih =>
    obtain ⟨f,g,he⟩ := ih
    refine ⟨f+X^(k+1)*g*C ε⁻¹,g*C ε⁻¹,?_⟩
    rw [mul_add,he,pow_succ X (k+1)]
    linear_combination -(X^(k+1)*g)*id

theorem forced_constant (ε : ℂ) (ne : ε ≠ 0) {k : ℕ} {f g : ℂ[X]}
    (he : (X-C ε)*f = 1 + X^(k+1)*g) : f.coeff 0 = -ε⁻¹ := by
  have h := congrArg (Polynomial.eval (0:ℂ)) he
  simp [eval_mul,eval_add,eval_sub,eval_pow,eval_X,eval_C] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  field_simp [ne]
  linear_combination -h

theorem vanishes_at_root (ε : ℂ) (u : ℂ → ℂ) : (ε-ε)*u ε=0 := by simp

#print axioms lift
#print axioms forced_constant
end ADMath.FiniteJetExample
