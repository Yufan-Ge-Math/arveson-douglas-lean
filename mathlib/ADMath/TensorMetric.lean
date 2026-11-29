import ADMath.Scaling
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Contraction and the transverse tensor metric in Proposition 5.1.
An ordered coordinate tensor has entries indexed by all words of fixed length.
A unit covector has complex-linear (unconjugated) evaluation coefficients. -/
noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace
namespace ADMath.TensorMetric

variable {d D : ℕ}
abbrev Word (d D : ℕ) := Fin D → Fin d
abbrev Tensor (d D : ℕ) := Word d D → ℂ
abbrev Vector (d : ℕ) := Fin d → ℂ
abbrev VMatrix (d : ℕ) := Fin d → Fin d → ℂ

def act (M : VMatrix d) (x : Vector d) (i : Fin d) : ℂ := ∑ j, M i j * x j

def power (M : VMatrix d) (u : Tensor d D) (a : Word d D) : ℂ :=
  ∑ b, u b * ∏ k, M (a k) (b k)

/-- Contract all slots except the first against a single covector. -/
def contract (ell : Vector d) (u : Tensor d (D+1)) (i : Fin d) : ℂ :=
  ∑ b : Word d D, u (Fin.cons i b) * ∏ k, ell (b k)

def transverse (ell : Vector d) (r : ℝ) (i j : Fin d) : ℂ :=
  (if i=j then (r:ℂ) else 0) + (1-(r:ℂ)) * conj (ell i) * ell j

theorem sum_cons {α : Type*} [AddCommMonoid α] (f : Word d (D+1) → α) :
    (∑ a, f a) = ∑ i, ∑ b : Word d D, f (Fin.cons i b) := by
  classical
  rw [← (Fin.consEquiv fun _ : Fin (D+1) => Fin d).sum_comp f, Fintype.sum_prod_type]
  rfl

theorem power_intertwines (ell : Vector d) (M : VMatrix d)
    (fixedCovector : ∀ j, ∑ i, M i j * ell i = ell j) (u : Tensor d (D+1)) :
    contract ell (power M u) = act M (contract ell u) := by
  classical
  funext i
  unfold contract power act
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have H (b : Word d (D+1)) :
      (∑ a : Word d D, (u b * ∏ k, M ((Fin.cons i a : Word d (D+1)) k) (b k)) * ∏ k, ell (a k)) =
      (u b * M i (b 0)) * ∏ k : Fin D, ell (b k.succ) := by
    calc
      _ = (u b * M i (b 0)) * ∑ a : Word d D, ∏ k, (M (a k) (b k.succ) * ell (a k)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_mul_distrib]
        ring
      _ = _ := by
        rw [← Fintype.prod_sum (fun (k : Fin D) (a : Fin d) => M a (b k.succ) * ell a)]
        simp only [fixedCovector]
  simp_rw [H]
  rw [sum_cons]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Fin.cons_zero,Fin.cons_succ]; ring

theorem unit_contraction (ell : Vector d) (unit : ∑ i, ‖ell i‖^2 = 1)
    (u : Tensor d (D+1)) : (∑ i, ‖contract ell u i‖^2) ≤ ∑ a, ‖u a‖^2 := by
  classical
  have weight : ∑ a : Word d D, ‖∏ k, ell (a k)‖ ^ 2 = 1 := by
    simp only [norm_prod, ← Finset.prod_pow]
    calc
      _ = ∏ k : Fin D, ∑ j : Fin d, ‖ell j‖^2 := by
        exact (Fintype.prod_sum (fun (_ : Fin D) (j : Fin d) => ‖ell j‖^2)).symm
      _ = _ := by simp [unit]
  rw [sum_cons (fun a : Word d (D+1) => ‖u a‖^2)]
  apply Finset.sum_le_sum
  intro i _
  have hn : ‖contract ell u i‖ ≤ ∑ a : Word d D, ‖u (Fin.cons i a)‖ * ‖∏ k, ell (a k)‖ := by
    simpa only [contract,norm_mul] using norm_sum_le (Finset.univ : Finset (Word d D))
      (fun a => u (Fin.cons i a) * ∏ k, ell (a k))
  have H := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ
    (fun a : Word d D => ‖u (Fin.cons i a)‖) (fun a : Word d D => ‖∏ k, ell (a k)‖)
  rw [weight, mul_one] at H
  exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hn)).mpr hn |>.trans H

private theorem sum_conj (ell : Vector d) (unit : ∑ i, ‖ell i‖^2=1) :
    (∑ i, conj (ell i) * ell i) = 1 := by
  have h := congrArg Complex.ofReal unit
  simpa only [Complex.ofReal_sum,Complex.ofReal_one, mul_comm _ (ell _),
    Complex.mul_conj, Complex.sq_norm] using h

theorem transverse_fixes (ell : Vector d) (unit : ∑ i, ‖ell i‖^2=1) (r : ℝ) (j : Fin d) :
    ∑ i, transverse ell r i j * ell i = ell j := by
  classical
  calc
    _ = (r:ℂ)*ell j + ((1-(r:ℂ))*ell j) * ∑ i, conj (ell i) * ell i := by
      simp only [transverse,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
        Finset.sum_ite_eq',Finset.mem_univ,if_true, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [sum_conj ell unit]; ring

theorem transverse_act (ell x : Vector d) (r : ℝ) (i : Fin d) :
    act (transverse ell r) x i =
    (r:ℂ)*x i + ((1-(r:ℂ))*conj (ell i)) * ∑ j, ell j*x j := by
  classical
  simp only [act, transverse,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

abbrev hilb (x : Vector d) : EuclideanSpace ℂ (Fin d) := (WithLp.equiv 2 _).symm x

/-- The matrix above acts by the orthogonal projection formula in the actual Hilbert space. -/
theorem transverse_hilbert (ell x : Vector d) (unit : ∑ i, ‖ell i‖^2=1) (r : ℝ) :
    hilb (act (transverse ell r) x) =
      Scaling.transverse (ℂ ∙ hilb (fun i => conj (ell i))) r (hilb x) := by
  let v := hilb (fun i => conj (ell i))
  have vn : ‖v‖^2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    change ∑ i, ‖conj (ell i)‖^2 = 1
    simpa only [RCLike.norm_conj] using unit
  have vi : inner (𝕜 := ℂ) v (hilb x) = ∑ j, ell j*x j := by
    change (∑ i, x i * conj (conj (ell i))) = _
    simp only [starRingEnd_self_apply, mul_comm]
  have proj : Scaling.proj (ℂ ∙ v) (hilb x) = (∑ j, ell j*x j) • v := by
    rw [Scaling.proj,Submodule.orthogonalProjection_singleton,vi,vn]
    simp
  change _ = Scaling.transverse (ℂ ∙ v) r (hilb x)
  rw [Scaling.transverse,proj]
  ext i
  change act (transverse ell r) x i =
    (r:ℂ) * (x i - (∑ j, ell j*x j) * conj (ell i)) + (∑ j, ell j*x j) * conj (ell i)
  rw [transverse_act]; ring

theorem transverse_lower (ell x : Vector d) (unit : ∑ i, ‖ell i‖^2=1) {r : ℝ}
    (hr : 0 ≤ r) (h1 : r ≤ 1) :
    r^2 * ∑ i, ‖x i‖^2 ≤ ∑ i, ‖act (transverse ell r) x i‖^2 := by
  have H := (Scaling.scale_bounds (ℂ ∙ hilb (fun i => conj (ell i))) hr h1 (hilb x)).1
  rw [← transverse_hilbert ell x unit r] at H
  have S := (sq_le_sq₀ (mul_nonneg hr (norm_nonneg _)) (norm_nonneg _)).mpr H
  simpa only [mul_pow,PiLp.norm_sq_eq_of_L2] using S

/-- Only one power of the inverse scale is lost in norm even for tensors of arbitrary order. -/
theorem contraction_bound (ell : Vector d) (unit : ∑ i, ‖ell i‖^2=1) {r : ℝ}
    (hr : 0 < r) (h1 : r ≤ 1) (u : Tensor d (D+1)) :
    (∑ i, ‖contract ell u i‖^2) ≤ (1/r^2) * ∑ a, ‖power (transverse ell r) u a‖^2 := by
  have h := transverse_lower ell (contract ell u) unit hr.le h1
  rw [← power_intertwines ell _ (transverse_fixes ell unit r)] at h
  have finalBound := h.trans (unit_contraction ell unit _)
  rwa [one_div, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hr), mul_comm]

#print axioms power_intertwines
#print axioms unit_contraction
#print axioms transverse_hilbert
#print axioms contraction_bound
end ADMath.TensorMetric
