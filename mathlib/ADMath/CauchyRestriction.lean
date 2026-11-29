import ADMath.WienerCones
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Iterating the one-variable Cauchy coefficient integral supplies an
actual weighted Wiener vector on a half-sized polydisc. -/
noncomputable section
open Complex Metric Set MeasureTheory
open scoped BigOperators Real
namespace ADMath.CauchyRestriction
open ADMath.WienerCones

def coefficient₁ (R : ℝ) (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  (2 * Real.pi * I : ℂ)⁻¹ • circleIntegral (fun z => (z ^ (n+1))⁻¹ • f z) 0 R

theorem coefficient₁_bound {R M : ℝ} (hR : 0 < R) (n : ℕ) (f : ℂ → ℂ)
    (hf : ∀ z, ‖z‖ = R → ‖f z‖ ≤ M) : ‖coefficient₁ R n f‖ ≤ M / R^n := by
  have major (z : ℂ) (hz : z ∈ sphere 0 R) :
      ‖(z ^ (n+1))⁻¹ • f z‖ ≤ (R ^ (n+1))⁻¹ * M := by
    have hnorm : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right] using hz
    rw [norm_smul, norm_inv, norm_pow, hnorm]
    exact mul_le_mul_of_nonneg_left (hf z hnorm) (by positivity)
  apply (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le major).trans_eq
  rw [pow_succ]; field_simp; ring

def coefficient : {s : ℕ} → (Fin s → ℝ) → Exp s → ((Fin s → ℂ) → ℂ) → ℂ
  | 0, _, _, f => f Fin.elim0
  | s+1, R, a, f => coefficient₁ (R 0) (a 0) (fun w =>
      coefficient (s := s) (fun j => R j.succ) (fun j => a j.succ) (fun z => f (Fin.cons w z)))

theorem coefficient_bound {s : ℕ} (R : Fin s → ℝ) (hR : ∀ j, 0 < R j)
    (a : Exp s) (f : (Fin s → ℂ) → ℂ) {M : ℝ}
    (hf : ∀ z, (∀ j, ‖z j‖ = R j) → ‖f z‖ ≤ M) :
    ‖coefficient R a f‖ ≤ M / ∏ j, R j ^ a j := by
  induction s with
  | zero => simpa [coefficient] using hf Fin.elim0 (fun i => Fin.elim0 i)
  | succ s ih =>
    have hm (w : ℂ) (hw : ‖w‖ = R 0) :=
      ih (fun j => R j.succ) (fun j => hR j.succ) (fun j => a j.succ)
        (fun z => f (Fin.cons w z)) (fun z hz => hf _ (Fin.forall_fin_succ.mpr
          ⟨by simpa using hw, fun j => by simpa using hz j⟩))
    apply (coefficient₁_bound (hR 0) (a 0) _ hm).trans_eq
    rw [Fin.prod_univ_succ, div_div]; congr 1; exact mul_comm _ _

private def splitExp (s : ℕ) : Exp (s+1) ≃ ℕ × Exp s where
  toFun a := (a 0, fun j => a j.succ)
  invFun b := Fin.cons b.1 b.2
  left_inv a := by funext j; refine Fin.cases ?_ (fun l => ?_) j <;> simp
  right_inv a := by simp

def majorant {s : ℕ} (a : Exp s) : ℝ := ∏ j, (1/2 : ℝ)^a j

theorem geometric_mass (s : ℕ) : HasSum (majorant (s := s)) (2^s) := by
  induction s with
  | zero =>
    convert hasSum_fintype (majorant (s := 0)) using 1
    simp [majorant, Exp]
  | succ s ih =>
    have h₁ : HasSum (fun n : ℕ => (1/2:ℝ)^n) 2 := by
      convert hasSum_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num) using 1 <;> norm_num
    have both := h₁.mul ih (h₁.summable.mul_of_nonneg ih.summable (fun _ => by positivity)
      (fun a => Finset.prod_nonneg fun i _ => by positivity))
    have h := (Equiv.hasSum_iff (splitExp s)).2 both
    convert h using 1
    · funext a; exact Fin.prod_univ_succ _
    · ring

theorem half_radius_bound {s : ℕ} (ρ : Fin s → ℝ) (positive : ∀ j, 0 < ρ j)
    (f : (Fin s → ℂ) → ℂ) {M : ℝ} (bound : ∀ z, (∀ j, ‖z j‖ = 2*ρ j) → ‖f z‖ ≤ M)
    (a : Exp s) : ‖coefficient (fun j => 2*ρ j) a f‖ * (∏ j, ρ j ^ a j) ≤ M * majorant a := by
  have hc := coefficient_bound (fun j => 2*ρ j) (fun j => mul_pos two_pos (positive j)) a f bound
  apply (mul_le_mul_of_nonneg_right hc (Finset.prod_nonneg (fun j _ => pow_nonneg (positive j).le _))).trans_eq
  simp only [mul_pow, Finset.prod_mul_distrib, majorant, div_pow, one_pow, one_div,
    inv_pow, Finset.prod_inv_distrib]
  have hp : (∏ j, ρ j ^ a j) ≠ 0 := (Finset.prod_pos (fun j _ => pow_pos (positive j) _)).ne'
  field_simp; ring

/-- A vector of genuine iterated Cauchy coefficients, multiplied by the
polyradius weights as in the splitting space. -/
theorem exists_wiener_coefficients {s : ℕ} (ρ : Fin s → ℝ) (positive : ∀ j, 0 < ρ j)
    (f : (Fin s → ℂ) → ℂ) {M : ℝ} (bound : ∀ z, (∀ j, ‖z j‖ = 2*ρ j) → ‖f z‖ ≤ M) :
    ∃ u : WienerCones.One (Exp s), (∀ a, u a = coefficient (fun j => 2*ρ j) a f * (∏ j, (ρ j : ℂ)^a j)) ∧
      ‖u‖ ≤ M * 2^s := by
  let v (a : Exp s) := coefficient (fun j => 2*ρ j) a f * ∏ j, (ρ j : ℂ)^a j
  have H (a : Exp s) : ‖v a‖ ≤ M * majorant a := by
    simpa only [v, norm_mul, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (positive _)] using half_radius_bound ρ positive f bound a
  have G := ((geometric_mass s).mul_left M)
  have hv := Summable.of_nonneg_of_le (fun a => norm_nonneg (v a)) H G.summable
  have mem : Memℓp v 1 := (memℓp_gen_iff (p := 1) (by simp)).2 (by simpa using hv)
  refine ⟨⟨v,mem⟩, fun a => rfl, ?_⟩
  rw [norm_one]
  exact (hv.tsum_le_tsum H G.summable).trans_eq G.tsum_eq

#print axioms coefficient_bound
#print axioms geometric_mass
#print axioms exists_wiener_coefficients
end ADMath.CauchyRestriction
