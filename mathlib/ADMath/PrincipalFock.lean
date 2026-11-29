import ADMath.GaussianFischer
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Scalar Fischer norm and the creation/annihilation identity for an
affine factor in one complex variable. -/
noncomputable section
open MeasureTheory Polynomial
open scoped ComplexConjugate BigOperators
namespace ADMath.PrincipalFock
open GaussianFischer
abbrev ScalarPoly := Polynomial ℂ

def pair (p q : ScalarPoly) : ℂ :=
  p.sum fun i a => a * conj (q.coeff i) * i.factorial

theorem pair_range (p q : ScalarPoly) (n : ℕ) (h : p.natDegree < n) :
    pair p q = ∑ i ∈ Finset.range n, p.coeff i * conj (q.coeff i) * i.factorial :=
  p.sum_over_range' (fun _ => by simp) _ h

theorem pair_add_left (p q w : ScalarPoly) : pair (p+q) w = pair p w + pair q w := by
  unfold pair
  apply Polynomial.sum_add_index
  · intro i; simp
  · intro i a b; ring

theorem pair_neg_left (p q : ScalarPoly) : pair (-p) q = -pair p q := by
  let n := max (-p).natDegree p.natDegree + 1
  rw [pair_range _ _ n (by dsimp [n]; omega),pair_range _ _ n (by dsimp [n]; omega)]
  simp [Finset.sum_neg_distrib]

theorem pair_sub_left (p q v : ScalarPoly) : pair (p-q) v = pair p v - pair q v := by
  rw [sub_eq_add_neg,pair_add_left,pair_neg_left,sub_eq_add_neg]

theorem hermitian (p q : ScalarPoly) : conj (pair p q) = pair q p := by
  let n := max p.natDegree q.natDegree + 1
  rw [pair_range _ _ n (by dsimp [n]; omega),pair_range _ _ n (by dsimp [n]; omega)]
  simp only [map_sum,map_mul,map_natCast,starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem adj_X (p q : ScalarPoly) : pair (X*p) q = pair p q.derivative := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [mul_add,pair_add_left,pair_add_left,hp,hr]
  | monomial n c =>
    rw [X_mul_monomial]
    unfold pair
    rw [sum_monomial_index _ _ (by simp),sum_monomial_index _ _ (by simp),coeff_derivative,
      Nat.factorial_succ]
    push_cast
    simp only [map_mul,map_add,map_natCast,map_one]
    ring

theorem adj_C (a : ℂ) (p q : ScalarPoly) : pair (C a*p) q = pair p (C (conj a)*q) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [mul_add,pair_add_left,pair_add_left,hp,hr]
  | monomial n c =>
    rw [C_mul_monomial]; unfold pair
    rw [sum_monomial_index _ _ (by simp),sum_monomial_index _ _ (by simp),coeff_C_mul]
    simp only [map_mul,starRingEnd_self_apply]; ring

def creation (a : ℂ) (p : ScalarPoly) := (X-C a)*p
def annihilation (a : ℂ) (p : ScalarPoly) := p.derivative-C (conj a)*p

theorem adjoint (a : ℂ) (p q : ScalarPoly) : pair (creation a p) q = pair p (annihilation a q) := by
  rw [creation,sub_mul,pair_sub_left,adj_X,adj_C]
  simp only [annihilation,pair,Polynomial.sum, coeff_sub,map_sub,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem adjoint_right (a : ℂ) (p q : ScalarPoly) : pair p (creation a q) = pair (annihilation a p) q := by
  rw [← hermitian, adjoint, hermitian]

theorem commutation (a : ℂ) (p : ScalarPoly) : annihilation a (creation a p) =
    p + creation a (annihilation a p) := by
  unfold creation annihilation
  rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  ring

theorem norm_identity (a : ℂ) (p : ScalarPoly) :
    pair (creation a p) (creation a p) = pair p p + pair (annihilation a p) (annihilation a p) := by
  rw [adjoint,commutation,← hermitian,pair_add_left,map_add,hermitian,hermitian,adjoint_right]

def vec (n : ℕ) (p : ScalarPoly) : EuclideanSpace ℂ (Fin n) :=
  (WithLp.equiv 2 _).symm fun i => p.coeff i * (Real.sqrt (i.val.factorial : ℝ) : ℂ)

def size (p : ScalarPoly) : ℝ := Real.sqrt (pair p p).re

theorem diagonal (p : ScalarPoly) (n : ℕ) (hn : p.natDegree < n) :
    (pair p p).re = ∑ i : Fin n, ‖p.coeff i‖^2 * i.val.factorial := by
  rw [pair_range p p n hn,Complex.re_sum,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => ‖p.coeff i‖^2*(i.factorial:ℝ))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.mul_conj, ← Complex.sq_norm]
  norm_cast

theorem vec_sq (p : ScalarPoly) (n : ℕ) (hn : p.natDegree < n) : ‖vec n p‖^2 = (pair p p).re := by
  rw [PiLp.norm_sq_eq_of_L2,diagonal p n hn]
  apply Finset.sum_congr rfl
  intro i _
  change ‖p.coeff i * (Real.sqrt (i.val.factorial : ℝ) : ℂ)‖^2 = _
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]

theorem size_eq (p : ScalarPoly) (n : ℕ) (hn : p.natDegree < n) : size p = ‖vec n p‖ := by
  rw [size,← vec_sq p n hn,Real.sqrt_sq (norm_nonneg _)]

theorem diag_nonneg (p : ScalarPoly) : 0 ≤ (pair p p).re :=
  (vec_sq p (p.natDegree+1) (by omega)) ▸ sq_nonneg ‖vec (p.natDegree+1) p‖

theorem size_sq (p : ScalarPoly) : (size p)^2 = (pair p p).re := Real.sq_sqrt (diag_nonneg p)

theorem size_add (p q : ScalarPoly) : size (p+q) ≤ size p + size q := by
  let n := max (p+q).natDegree (max p.natDegree q.natDegree) + 1
  rw [size_eq _ n (by dsimp [n]; omega),size_eq _ n (by dsimp [n]; omega),
    size_eq _ n (by dsimp [n]; omega)]
  have h : vec n (p+q) = vec n p + vec n q := by
    ext i
    change (p+q).coeff i * (Real.sqrt (i.val.factorial : ℝ) : ℂ) = _ + _
    rw [coeff_add,add_mul]; rfl
  rw [h]; exact norm_add_le _ _

theorem size_zero : size 0 = 0 := by simp [size,pair]

theorem creation_lower (a : ℂ) (p : ScalarPoly) : size p ≤ size (creation a p) := by
  apply Real.sqrt_le_sqrt
  rw [norm_identity,Complex.add_re]
  exact le_add_of_nonneg_right (diag_nonneg _)

#print axioms norm_identity
#print axioms creation_lower
end ADMath.PrincipalFock
