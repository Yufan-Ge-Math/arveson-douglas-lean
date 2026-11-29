import ADMath.GradientTail
import ADMath.MonomialIdeals
import ADMath.Differentiation

/-! The canonical symmetric tensor of a homogeneous polynomial. Entries of
a tensor are indexed by ordered words in the coordinates. -/
noncomputable section
open MvPolynomial
namespace ADMath.TensorDerivative
variable {d D k : ℕ}

abbrev Word (d D : ℕ) := Fin D → Fin d

def exponent (w : Word d D) : Exponent d := ∑ j, Finsupp.single (w j) 1

/-- The coefficient of the ordered symmetric tensor, including its
multinomial denominator; its value is constant on permutations of a word. -/
def tensor (D : ℕ) (f : Poly d) (w : Word d D) : ℂ :=
  (multiFactorial (exponent w) : ℂ) * coeff (exponent w) f / (D.factorial : ℂ)

theorem tensor_symmetric (f : Poly d) (w : Word d D) (σ : Equiv.Perm (Fin D)) :
    tensor D f (w ∘ σ) = tensor D f w := by
  have h : exponent (w ∘ σ) = exponent w := Equiv.sum_comp σ (fun j => Finsupp.single (w j) 1)
  simp only [tensor,h]

theorem exponent_cons (i : Fin d) (b : Word d D) :
    exponent (Fin.cons i b) = exponent b + Finsupp.single i 1 := by
  unfold exponent
  rw [Fin.sum_univ_succ]
  simp [add_comm]

theorem tensor_cons (i : Fin d) (f : Poly d) (b : Word d D) :
    tensor (D+1) f (Fin.cons i b) = tensor D (pderiv i f) b / ((D:ℂ)+1) := by
  rw [tensor,tensor,exponent_cons,multiFactorial_succ,MonomialIdeals.coeff_derivative,Nat.factorial_succ]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem sum_cons {M : Type*} [AddCommMonoid M] (F : Word d (D+1) → M) :
    ∑ w, F w = ∑ i, ∑ b : Word d D, F (Fin.cons i b) := by
  rw [← (Fin.consEquiv (fun _ : Fin (D+1) => Fin d)).sum_comp F,Fintype.sum_prod_type]
  rfl

def monomialValue (z : Fin d → ℂ) (w : Word d D) : ℂ := ∏ j, z (w j)

theorem monomialValue_cons (z : Fin d → ℂ) (i : Fin d) (w : Word d D) :
    monomialValue z (Fin.cons i w) = z i * monomialValue z w := by
  unfold monomialValue; rw [Fin.prod_univ_succ]; simp

theorem evaluate_tensor (z : Fin d → ℂ) {f : Poly d} (hf : f.IsHomogeneous D) :
    (∑ w : Word d D, tensor D f w * monomialValue z w) = eval z f := by
  induction D generalizing f with
  | zero =>
    have he := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr hf)
    conv_rhs => rw [he]
    simp [tensor,exponent,monomialValue,multiFactorial]
  | succ D ih =>
    rw [sum_cons]
    have deriv (i : Fin d) : (pderiv i f).IsHomogeneous D := by simpa using hf.pderiv (i := i)
    have nz : (D:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero D)
    have each (i : Fin d) :
        (∑ w : Word d D, tensor (D+1) f (Fin.cons i w) * monomialValue z (Fin.cons i w)) =
        z i * eval z (pderiv i f) / ((D:ℂ)+1) := by
      rw [← ih (deriv i),Finset.mul_sum,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro b _
      rw [tensor_cons,monomialValue_cons]
      ring
    simp_rw [each]
    rw [← Finset.sum_div,div_eq_iff nz]
    have H := congrArg (eval z) hf.sum_X_mul_pderiv
    simpa [nsmul_eq_mul,mul_comm] using H

/-- Partially evaluate all but the first slot of an ordered tensor. -/
def contract (z : Fin d → ℂ) (u : Word d (D+1) → ℂ) (i : Fin d) : ℂ :=
  ∑ b : Word d D, u (Fin.cons i b) * monomialValue z b

theorem eval_derivative (z : Fin d → ℂ) {f : Poly d} (hf : f.IsHomogeneous (D+1)) (i : Fin d) :
    eval z (pderiv i f) = ((D:ℂ)+1) * contract z (tensor (D+1) f) i := by
  have deriv : (pderiv i f).IsHomogeneous D := by simpa using hf.pderiv (i := i)
  rw [← evaluate_tensor z deriv,contract,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [tensor_cons]
  have nz : (D:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero D)
  field_simp [nz]

/-- The tensor obtained by freezing the holomorphic lift coefficients at z. -/
def frozen (D : ℕ) (f a : Fin k → Poly d) (z : Fin d → ℂ) (w : Word d D) : ℂ :=
  ∑ l, eval z (a l) * tensor D (f l) w

theorem eval_generatorDerivative (z : Fin d → ℂ) (f a : Fin k → Poly d)
    (hf : ∀ l, (f l).IsHomogeneous (D+1)) (i : Fin d) :
    eval z (generatorDerivative f a i) = ((D:ℂ)+1) * contract z (frozen (D+1) f a z) i := by
  simp only [generatorDerivative,map_sum,map_mul,eval_derivative z (hf _),contract,frozen,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro l _
  ring

#print axioms tensor_symmetric
#print axioms evaluate_tensor
#print axioms eval_generatorDerivative
/-- The symmetric tensor has squared Hilbert norm equal to the Fischer
energy divided by the homogeneous degree factorial. -/
theorem tensor_energy {f : Poly d} (hf : f.IsHomogeneous D) :
    (∑ w : Word d D, ‖tensor D f w‖^2) = fischerSq f / (D.factorial : ℝ) := by
  classical
  induction D generalizing f with
  | zero =>
    have he := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr hf)
    calc
      _ = ‖coeff 0 f‖^2 := by simp [tensor,exponent,multiFactorial]
      _ = _ := by
        rw [show fischerSq f = fischerSq (C (coeff 0 f)) from congrArg fischerSq he]
        by_cases hz : coeff 0 f = 0
        · simp [hz,fischerSq]
        · have H : fischerSq (C (coeff 0 f) : Poly d) = ‖coeff 0 f‖^2 := by
            unfold fischerSq
            rw [C_apply,support_monomial,if_neg hz,Finset.sum_singleton,coeff_monomial]
            simp [multiFactorial,Complex.sq_norm]
          simp only [H,Nat.factorial_zero,Nat.cast_one,div_one]
  | succ D ih =>
    have deriv (i : Fin d) : (pderiv i f).IsHomogeneous D := by simpa using hf.pderiv (i := i)
    have hn : ‖(D:ℂ)+1‖ = (D:ℝ)+1 := by
      simpa only [Nat.cast_add,Nat.cast_one] using (Complex.norm_natCast (D+1))
    rw [sum_cons]
    simp_rw [tensor_cons,norm_div,div_pow,hn]
    simp_rw [← Finset.sum_div,ih (deriv _)]
    rw [← Finset.sum_div,GradientTail.fischer_gradient_identity hf,Nat.factorial_succ]
    push_cast
    have nz : (D:ℝ)+1 ≠ 0 := by positivity
    have fac : (D.factorial:ℝ) ≠ 0 := by positivity
    field_simp [nz,fac]
    ring

#print axioms tensor_energy
end ADMath.TensorDerivative
