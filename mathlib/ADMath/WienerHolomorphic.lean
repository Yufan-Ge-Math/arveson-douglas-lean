import ADMath.WienerCones
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Evaluation of absolutely summable multivariate series. On a
polydisc we use normalized coordinates with the finite-product sup norm.
Holomorphy is complex Fréchet differentiability on its open interior. -/
noncomputable section
open Filter Topology Metric
open scoped BigOperators
namespace ADMath.WienerHolomorphic
open ADMath.WienerCones

variable {s r : ℕ}
abbrev Chart (s : ℕ) := Fin s → ℂ

def character (a : Exp s) (z : Chart s) : ℂ := ∏ l, z l ^ a l

theorem character_norm (a : Exp s) {z : Chart s} (hz : ‖z‖ ≤ 1) :
    ‖character a z‖ ≤ 1 := by
  unfold character
  rw [norm_prod]
  apply Finset.prod_le_one
  · intro l _; exact norm_nonneg _
  · intro l _; rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm z l).trans hz)

theorem character_holomorphic (a : Exp s) : Differentiable ℂ (character a) := by
  have H (T : Finset (Fin s)) : Differentiable ℂ (fun z : Chart s => ∏ l ∈ T, z l ^ a l) := by
    induction T using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (differentiable_const (c := (1:ℂ)) (𝕜 := ℂ) (E := Chart s))
    | insert b T hb ih =>
      simp only [Finset.prod_insert hb]
      exact ((differentiable_apply b).pow (a b)).mul ih
  exact H _

def term (f : WienerCones.One (Index s r)) (j : Fin r) (i : Index s r) (z : Chart s) : ℂ :=
  if i.2 = j then f i * character i.1 z else 0

theorem term_norm (f : WienerCones.One (Index s r)) (j : Fin r) (i : Index s r) {z : Chart s}
    (hz : ‖z‖ ≤ 1) : ‖term f j i z‖ ≤ ‖f i‖ := by
  unfold term
  split
  · rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left (character_norm i.1 hz) (norm_nonneg (f i))
  · simp

theorem term_holomorphic (f : WienerCones.One (Index s r)) (j : Fin r) (i : Index s r) :
    Differentiable ℂ (term f j i) := by
  change Differentiable ℂ (fun z : Chart s => if i.2 = j then f i * character i.1 z else 0)
  by_cases h : i.2 = j
  · simp only [h, if_true]; exact (differentiable_const (f i)).mul (character_holomorphic _)
  · simp only [h, if_false]; exact differentiable_const _

theorem summable_terms (f : WienerCones.One (Index s r)) (j : Fin r) {z : Chart s} (hz : ‖z‖ ≤ 1) :
    Summable (fun i => term f j i z) := by
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => term_norm f j i hz) (summable_norm f)

def unitEval (f : WienerCones.One (Index s r)) (j : Fin r) (z : Chart s) : ℂ := ∑' i, term f j i z

theorem norm_unitEval (f : WienerCones.One (Index s r)) (j : Fin r) {z : Chart s} (hz : ‖z‖ ≤ 1) :
    ‖unitEval f j z‖ ≤ ‖f‖ := by
  have hm : Summable (fun i => ‖term f j i z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => term_norm f j i hz) (summable_norm f)
  exact (norm_tsum_le_tsum_norm hm).trans ((hm.tsum_le_tsum (fun i => term_norm f j i hz)
    (summable_norm f)).trans_eq (norm_one f).symm)

/-- Cauchy's estimate on the complex affine line in direction v gives
a full Fréchet operator-norm estimate, independent of the monomial. -/
theorem interior_derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E → ℂ) (hd : Differentiable ℂ F) {M q : ℝ} (hM : 0 ≤ M) (hq : q < 1)
    (hbound : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ M) {x : E} (hx : ‖x‖ ≤ q) :
    ‖fderiv ℂ F x‖ ≤ M/(1-q) := by
  have hq' : 0 < 1-q := sub_pos.mpr hq
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM hq'.le)
  intro v
  by_cases hv : v=0
  · simp [hv]
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let R := (1-q)/‖v‖
  have hR : 0 < R := div_pos hq' hv'
  let line (z : ℂ) := x + z • v
  have dline : HasDerivAt line v 0 := by
    simpa [line] using (((hasDerivAt_id (0:ℂ)).smul_const v).const_add x)
  have hl0 : line 0 = x := by simp [line]
  have d : HasDerivAt (F ∘ line) ((fderiv ℂ F x) v) 0 := by
    apply HasFDerivAt.comp_hasDerivAt 0 _ dline
    simpa only [hl0] using (hd x).hasFDerivAt
  have hd' : Differentiable ℂ (F ∘ line) := hd.comp (by dsimp [line]; fun_prop)
  have cap : ∀ z ∈ sphere (0:ℂ) R, ‖(F ∘ line) z‖ ≤ M := by
    intro z hz
    have hz' : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right] using hz
    apply hbound
    calc
      ‖line z‖ ≤ ‖x‖ + ‖z • v‖ := norm_add_le _ _
      _ ≤ q + (1-q) := by rw [norm_smul, hz', show R*‖v‖ = 1-q by dsimp [R]; field_simp]; linarith
      _ = 1 := by ring
  have est := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd'.diffContOnCl cap
  rw [d.deriv] at est
  calc
    _ ≤ M/R := est
    _ = M/(1-q) * ‖v‖ := by dsimp [R]; field_simp

theorem unitEval_holomorphic (f : WienerCones.One (Index s r)) (j : Fin r) :
    DifferentiableOn ℂ (unitEval f j) (ball 0 1) := by
  intro x hx
  have hx1 : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
  obtain ⟨q,hxq,hq⟩ := exists_between hx1
  have hq0 : 0 < q := (norm_nonneg _).trans_lt hxq
  have inq : x ∈ ball (0 : Chart s) q := by simpa [mem_ball, dist_zero_right] using hxq
  have hu : Summable (fun i => ‖f i‖/(1-q)) := (summable_norm f).div_const _
  have H := hasFDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (f := term f j)
    (f' := fun i y => fderiv ℂ (term f j i) y) hu isOpen_ball (convex_ball (0 : Chart s) q).isPreconnected
    (fun i y _ => (term_holomorphic f j i y).hasFDerivAt)
    (fun i y hy => interior_derivative_bound _ (term_holomorphic f j i) (norm_nonneg _) hq
      (fun z hz => term_norm f j i hz) (by simpa [mem_ball, dist_zero_right] using (le_of_lt (show ‖y‖ < q by simpa [mem_ball,dist_zero_right] using hy))))
    (mem_ball_self hq0) (summable_terms f j (z := 0) (by simp)) inq
  exact H.differentiableAt.differentiableWithinAt

def normalize (ρ : Fin s → ℝ) (z : Chart s) : Chart s := fun l => z l / (ρ l : ℂ)

def openPolydisc (ρ : Fin s → ℝ) : Set (Chart s) := {z | ‖normalize ρ z‖ < 1}

def evaluate (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (f : WienerCones.One (Index s r))
    (z : Chart s) (j : Fin r) : ℂ := unitEval f j (normalize ρ z) / (κ j : ℂ)

theorem evaluate_holomorphic (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (f : WienerCones.One (Index s r)) :
    DifferentiableOn ℂ (evaluate ρ κ f) (openPolydisc ρ) := by
  apply differentiableOn_pi.2
  intro j
  have h : Differentiable ℂ (normalize ρ) := by
    apply differentiable_pi.2
    intro l
    change Differentiable ℂ (fun z : Chart s => z l / (ρ l : ℂ))
    simp only [div_eq_mul_inv]
    exact (differentiable_apply l).mul (differentiable_const _)
  have hm : Set.MapsTo (normalize ρ) (openPolydisc ρ) (ball 0 1) := by
    intro z hz
    simpa only [mem_ball, dist_zero_right] using hz
  change DifferentiableOn ℂ (fun z => unitEval f j (normalize ρ z) / (κ j : ℂ)) _
  simp only [div_eq_mul_inv]
  exact ((unitEval_holomorphic f j).comp h.differentiableOn hm).mul (differentiableOn_const _)

theorem eval_component_bound {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hκ : ∀ j, 0 < κ j) (f : WienerCones.One (Index s r)) {z : Chart s}
    (hz : ‖normalize ρ z‖ ≤ 1) (j : Fin r) :
    ‖evaluate ρ κ f z j‖ ≤ ‖f‖ / κ j := by
  unfold evaluate
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hκ _)]
  exact div_le_div_of_nonneg_right (norm_unitEval f j hz) (hκ _).le

theorem evaluate_as_power_series {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j)
    (f : WienerCones.One (Index s r)) (z : Chart s) (j : Fin r) :
    evaluate ρ κ f z j =
      ∑' i : Index s r, if i.2 = j then coeff ρ κ f i * character i.1 z else 0 := by
  unfold evaluate unitEval
  rw [← tsum_div_const]
  apply tsum_congr
  intro i
  by_cases hi : i.2 = j
  · simp only [term, hi, if_true]
    have hc (l : Fin s) : (ρ l : ℂ) ≠ 0 := by exact_mod_cast (hρ l).ne'
    have hc' : (κ j : ℂ) ≠ 0 := by exact_mod_cast (hκ j).ne'
    unfold coeff character normalize weight
    simp only [hi, div_pow, Finset.prod_div_distrib]
    push_cast
    have hp : (∏ l, (ρ l : ℂ)^i.1 l) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun l _ => pow_ne_zero _ (hc l))
    field_simp
  · simp [term, hi]

theorem eval_norm_bound {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hκ : ∀ j, 0 < κ j) (f : WienerCones.One (Index s r)) {z : Chart s}
    (hz : ‖normalize ρ z‖ ≤ 1) :
    ‖evaluate ρ κ f z‖ ≤ (∑ j, (κ j)⁻¹) * ‖f‖ := by
  have hc := Finset.sum_nonneg (s := Finset.univ) (fun j _ => inv_nonneg.mpr (hκ j).le)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg f))).2
  intro j
  apply (eval_component_bound hκ f hz j).trans
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ => inv_nonneg.mpr (hκ k).le) (Finset.mem_univ j))
    (norm_nonneg f)

def evalCLM (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (z : Chart s) (hz : ‖normalize ρ z‖ ≤ 1)
    (j : Fin r) : WienerCones.One (Index s r) →L[ℂ] ℂ :=
  ((κ j : ℂ)⁻¹) • columns (fun i : Index s r => if i.2 = j then character i.1 (normalize ρ z) else 0)
    (C := 1) (fun i => by
      dsimp only
      by_cases h : i.2 = j
      · simpa only [if_pos h] using character_norm i.1 hz
      · simp [h])

theorem evalCLM_apply (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (z : Chart s) (hz : ‖normalize ρ z‖ ≤ 1)
    (j : Fin r) (f : WienerCones.One (Index s r)) : evalCLM ρ κ z hz j f = evaluate ρ κ f z j := by
  unfold evalCLM evaluate unitEval
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]
  congr 1
  change (∑' i : Index s r, f i • (if i.2 = j then character i.1 (normalize ρ z) else 0)) =
    ∑' i, term f j i (normalize ρ z)
  apply tsum_congr
  intro i
  by_cases h : i.2 = j <;> simp [term,h]

theorem eval_monomial {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (i : Index s r) (c : ℂ)
    (z : Chart s) (j : Fin r) :
    evaluate ρ κ (monomial ρ κ i c) z j = if i.2 = j then c * character i.1 z else 0 := by
  rw [evaluate_as_power_series hρ hκ, tsum_eq_single i, coeff_monomial hρ hκ]
  · simp
  · intro k hk
    simp [coeff_monomial hρ hκ, hk]

theorem maps_ext_monomials {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ρ : Fin s → ℝ} {τ : Fin r → ℝ} (hρ : ∀ l, 0 < ρ l) (hτ : ∀ j, 0 < τ j)
    (A B : WienerCones.One (Index s r) →L[ℂ] F)
    (test : ∀ a c, A (monomial ρ τ a c) = B (monomial ρ τ a c)) : A = B := by
  apply maps_ext_single
  intro a c
  have hn : (weight ρ τ a : ℂ) ≠ 0 := by exact_mod_cast (weight_pos hρ hτ a).ne'
  simpa [monomial, hn] using test a (c / (weight ρ τ a : ℂ))

theorem character_add (a b : Exp s) (z : Chart s) :
    character (a+b) z = character a z * character b z := by
  simp [character, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

def polynomialValue {n : ℕ} (P : Fin n → Index s r →₀ ℂ) (j : Fin n) (l : Fin r)
    (z : Chart s) : ℂ :=
  ∑ b ∈ (P j).support, if b.2 = l then P j b * character b.1 z else 0

/-- On actual evaluated holomorphic functions, the coefficient-space
matrix multiplier is pointwise multiplication by the polynomial matrix. -/
theorem evaluate_polynomialMap {n : ℕ} {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin n → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (hτ : ∀ j, 0 < τ j)
    (P : Fin n → Index s r →₀ ℂ) (f : WienerCones.One (Index s n)) (z : Chart s)
    (hz : ‖normalize ρ z‖ ≤ 1) (l : Fin r) :
    evaluate ρ κ (polynomialMap hρ hκ hτ P f) z l =
      ∑ j, polynomialValue P j l z * evaluate ρ τ f z j := by
  let A := (evalCLM ρ κ z hz l).comp (polynomialMap hρ hκ hτ P)
  let B := ∑ j, polynomialValue P j l z • evalCLM ρ τ z hz j
  have HB (u : WienerCones.One (Index s n)) : B u =
      ∑ j, polynomialValue P j l z * evaluate ρ τ u z j := by
    simp [B, ContinuousLinearMap.sum_apply, evalCLM_apply]
  have heq : A = B := by
    apply maps_ext_monomials hρ hτ
    rintro ⟨δ,j⟩ c
    change evalCLM ρ κ z hz l (polynomialMap hρ hκ hτ P _) = _
    rw [polynomialMap_monomial, map_sum, HB]
    simp only [evalCLM_apply, eval_monomial hρ hκ, eval_monomial hρ hτ]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    unfold polynomialValue
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : b.2=l
    · simp [shift, h, character_add]; ring
    · simp [shift,h]
  simpa [A, HB, evalCLM_apply] using congrArg (fun T : WienerCones.One (Index s n) →L[ℂ] ℂ => T f) heq

#print axioms interior_derivative_bound
#print axioms evaluate_holomorphic
#print axioms eval_component_bound
#print axioms evaluate_as_power_series
#print axioms evaluate_polynomialMap
end ADMath.WienerHolomorphic
