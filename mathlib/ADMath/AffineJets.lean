import ADMath.FormalInitial
import Mathlib.RingTheory.Ideal.Operations

/-! Total-degree jets in the coordinate ring of a finite-dimensional affine chart. -/
noncomputable section
namespace ADMath.AffineJets
open MvPolynomial
variable {s : ℕ}

/-- The ideal of the origin in translated chart coordinates. -/
def origin (s : ℕ) : Ideal (Poly s) := RingHom.ker constantCoeff

theorem monomial_mem_pow (a : Exponent s) (c : ℂ) :
    monomial a c ∈ origin s ^ a.degree := by
  classical
  rw [monomial_eq]
  apply Ideal.mul_mem_left
  change (∏ i ∈ a.support, X i ^ a i) ∈ origin s ^ (∑ i ∈ a.support, a i)
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Ideal.prod_mem_prod
  intro i _
  apply Ideal.pow_mem_pow
  change constantCoeff (X i : Poly s) = 0
  simp

private theorem low_of_mem {n : ℕ} {p : Poly s} (hp : p ∈ origin s ^ n)
    (a : Exponent s) (ha : a.degree < n) : coeff a p = 0 := by
  classical
  induction n generalizing p a with
  | zero => omega
  | succ n ih =>
    rw [pow_succ] at hp
    induction hp using Submodule.mul_induction_on' with
    | mem_mul_mem f hf g hg =>
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨b,k⟩ hbk
      have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hbk)
      simp only [Finsupp.degree_add] at hdeg
      by_cases h : b.degree < n
      · simp [ih hf b h]
      · have hk : k = 0 := (Finsupp.degree_eq_zero_iff k).mp (by omega)
        subst k
        change constantCoeff g = 0 at hg
        change coeff b f * constantCoeff g = 0
        rw [hg, mul_zero]
    | add p _ q _ h₁ h₂ => simp [coeff_add,h₁,h₂]

/-- Two polynomials have identical order-`n` jets exactly when their difference
belongs to the `n`th power of the maximal ideal. -/
theorem mem_pow_iff {p : Poly s} {n : ℕ} :
    p ∈ origin s ^ n ↔ ∀ a : Exponent s, a.degree < n → coeff a p = 0 := by
  classical
  refine ⟨low_of_mem, fun h => ?_⟩
  rw [p.as_sum]
  apply Submodule.sum_mem
  intro a ha
  have hn : n ≤ a.degree := le_of_not_gt (fun hlt => mem_support_iff.mp ha (h a hlt))
  exact Ideal.pow_le_pow_right hn (monomial_mem_pow a _)

/-- A finite rectangular truncation containing every monomial of degree below `n`. -/
def trunc (n : ℕ) (u : FormalInitial.Series s) : Poly s :=
  MvPowerSeries.trunc' ℂ (Finsupp.equivFunOnFinite.symm fun _ => n) u

theorem coeff_trunc {n : ℕ} (u : FormalInitial.Series s) (a : Exponent s) (ha : a.degree < n) :
    coeff a (trunc n u) = MvPowerSeries.coeff ℂ a u := by
  rw [trunc, MvPowerSeries.coeff_trunc', if_pos]
  exact fun i => (Finsupp.le_degree i a).trans ha.le

#print axioms mem_pow_iff
end ADMath.AffineJets
