import ADMath.PrincipalFock
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The one-variable polynomial slice estimate for a general principal ideal.
The constants are independent of the locations and multiplicities of the roots. -/
noncomputable section
open MeasureTheory Polynomial
open scoped ComplexConjugate BigOperators
namespace ADMath.PrincipalSlice
open GaussianFischer PrincipalFock

def factors (c : ℂ) (S : Multiset ℂ) : ScalarPoly :=
  C c * (S.map (fun a => (X - C a : ScalarPoly))).prod

private theorem factors_cons (a c : ℂ) (S : Multiset ℂ) :
    factors c (a ::ₘ S) = (X-C a)*factors c S := by
  simp only [factors,Multiset.map_cons,Multiset.prod_cons]; ring

theorem derivative_factors (c : ℂ) (S : Multiset ℂ) (g : ScalarPoly) :
    size ((factors c S).derivative*g) ≤ (S.card:ℝ) * size (factors c S*g) := by
  induction S using Multiset.induction_on generalizing g with
  | empty => simp [factors,size_zero]
  | cons a S ih =>
    let f := factors c S
    let H := (X-C a : ScalarPoly)
    have eq : ((H*f).derivative)*g = f*g + f.derivative*(H*g) := by
      simp only [H,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul]
      ring
    have hl : size (f*g) ≤ size ((H*f)*g) := by
      simpa only [creation,H,mul_assoc] using creation_lower a (f*g)
    have hi : size (f.derivative*(H*g)) ≤ (S.card:ℝ) * size ((H*f)*g) := by
      simpa only [f, mul_assoc, mul_left_comm, mul_comm] using ih (H*g)
    rw [factors_cons]
    change size ((H*f).derivative*g) ≤ ((a ::ₘ S).card:ℝ)*size ((H*f)*g)
    rw [eq,Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (size_add _ _).trans ((add_le_add hl hi).trans_eq (add_comm ..))

theorem derivative_size_bound (p g : ScalarPoly) :
    size (p.derivative*g) ≤ (p.natDegree:ℝ) * size (p*g) := by
  have fac : p = factors p.leadingCoeff p.roots := eq_prod_roots_of_splits_id (IsAlgClosed.splits p)
  have H := derivative_factors p.leadingCoeff p.roots g
  have degree : p.natDegree = p.roots.card := by simpa using natDegree_eq_card_roots (IsAlgClosed.splits p)
  rw [← fac, ← degree] at H
  exact H

private def monomialPair (p q : ScalarPoly) (i j : ℕ) (z : ℂ) : ℂ :=
  (p.coeff i * conj (q.coeff j)) * mixed i j z

private theorem mixed_expansion (p q : ScalarPoly) (z : ℂ) :
    p.eval z * conj (q.eval z) * (Real.exp (-‖z‖^2) : ℝ) =
      ∑ i ∈ p.support, ∑ j ∈ q.support, monomialPair p q i j z := by
  rw [eval_eq_sum,eval_eq_sum]
  simp only [Polynomial.sum,map_sum,Finset.sum_mul,Finset.mul_sum,map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold monomialPair mixed; ring

theorem gaussian_pair (p q : ScalarPoly) :
    (∫ z : ℂ, p.eval z * conj (q.eval z) * (Real.exp (-‖z‖^2) : ℝ)) = (discArea:ℂ) * pair p q := by
  have intg (i j : ℕ) : Integrable (monomialPair p q i j) := (mixed_integrable i j).const_mul _
  have total (i j : ℕ) : (∫ z : ℂ, monomialPair p q i j z) =
      if i=j then p.coeff i * conj (q.coeff i) * ((discArea*i.factorial:ℝ):ℂ) else 0 := by
    unfold monomialPair
    rw [integral_const_mul,scalar_mixed]
    split_ifs with h
    · subst j; rfl
    · ring
  simp_rw [mixed_expansion]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => intg i j))]
  simp_rw [integral_finset_sum _ (fun j _ => intg _ j),total]
  simp only [Finset.sum_ite_eq, pair,Polynomial.sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈q.support
  · rw [if_pos hi]; push_cast; ring
  · have hzero : q.coeff i = 0 := by
      by_contra hn
      exact hi (Polynomial.mem_support_iff.mpr hn)
    simp [hi,hzero]

theorem gaussian_sq (p : ScalarPoly) :
    (∫ z : ℂ, ‖p.eval z‖^2 * Real.exp (-‖z‖^2)) = discArea * (size p)^2 := by
  have H := congrArg Complex.re (gaussian_pair p p)
  have point (z : ℂ) : p.eval z * conj (p.eval z) * (Real.exp (-‖z‖^2) : ℝ) =
      ((‖p.eval z‖^2 * Real.exp (-‖z‖^2) : ℝ) : ℂ) := by
    rw [Complex.mul_conj,← Complex.sq_norm,Complex.ofReal_mul]
  simp_rw [point] at H
  have hc : (∫ z : ℂ, ((‖p.eval z‖^2 * Real.exp (-‖z‖^2) : ℝ) : ℂ)) =
      ((∫ z : ℂ, ‖p.eval z‖^2 * Real.exp (-‖z‖^2) : ℝ) : ℂ) :=
    integral_ofReal (f := fun z : ℂ => ‖p.eval z‖^2 * Real.exp (-‖z‖^2))
  rw [hc,Complex.ofReal_re,Complex.re_ofReal_mul] at H
  simpa only [size_sq] using H

theorem derivative_gaussian_bound (p g : Polynomial ℂ) :
    (∫ z : ℂ, ‖p.derivative.eval z * g.eval z‖^2 * Real.exp (-‖z‖^2)) ≤
      (p.natDegree:ℝ)^2 * ∫ z : ℂ, ‖p.eval z * g.eval z‖^2 * Real.exp (-‖z‖^2) := by
  simp_rw [← Polynomial.eval_mul,gaussian_sq]
  have h := derivative_size_bound p g
  have hn := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans h)).mpr h
  rw [mul_pow] at hn
  exact (mul_le_mul_of_nonneg_left hn discArea_pos.le).trans_eq (by ring)

#print axioms derivative_size_bound
#print axioms gaussian_sq
#print axioms derivative_gaussian_bound
end ADMath.PrincipalSlice
