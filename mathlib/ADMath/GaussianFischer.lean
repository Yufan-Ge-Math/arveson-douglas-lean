import ADMath.SphereMoments
import Mathlib.Analysis.Complex.Isometry
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Complex Gaussian monomial orthogonality and the Fischer norm. -/
noncomputable section
open MeasureTheory Set Metric MvPolynomial
open scoped BigOperators Real NNReal ComplexConjugate
namespace ADMath.GaussianFischer
open SphereMoments

def discArea : ℝ := (volume : Measure ℂ).real (ball 0 1)

theorem discArea_pos : 0 < discArea := ENNReal.toReal_pos
  (Metric.measure_ball_pos (volume : Measure ℂ) 0 zero_lt_one).ne' (measure_ball_lt_top.ne)

theorem scalar_even_gaussian (k : ℕ) :
    (∫ z : ℂ, ‖z‖^(2*k)*Real.exp (-‖z‖^2)) = discArea*k.factorial := by
  have h := gaussian_sphere (volume : Measure ℂ) (s := 0) (n := k)
    (by simp [Complex.finrank_real_complex]) (fun x => ‖x‖^(2*k))
    (fun r hr x => by dsimp only; rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow])
  have one (z : sphere (0:ℂ) 1) : ‖(z:ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  simp [one,Complex.finrank_real_complex,integral_const] at h
  rw [h]; unfold discArea; ring

def mixed (a b : ℕ) (z : ℂ) : ℂ := z^a * conj (z^b) * (Real.exp (-‖z‖^2) : ℝ)

theorem scalar_mixed (a b : ℕ) :
    (∫ z : ℂ, mixed a b z) = if a=b then ((discArea*a.factorial : ℝ) : ℂ) else 0 := by
  split_ifs with hab
  · subst b
    have h (z : ℂ) : mixed a a z = ((‖z‖^(2*a)*Real.exp (-‖z‖^2) : ℝ) : ℂ) := by
      simp only [mixed,Complex.mul_conj,← Complex.sq_norm,norm_pow,← pow_mul,Complex.ofReal_mul,
        Nat.mul_comm a 2]
    simp_rw [h]
    change (∫ z : ℂ, ((fun z : ℂ => ‖z‖^(2*a)*Real.exp (-‖z‖^2)) z : ℂ)) = _
    exact (integral_ofReal (f := fun z : ℂ => ‖z‖^(2*a)*Real.exp (-‖z‖^2))).trans
      (congrArg Complex.ofReal (scalar_even_gaussian a))
  · let N := a+b+1
    have hn : N ≠ 0 := by dsimp [N]; omega
    let u := Complex.exp (2*Real.pi*Complex.I/N)
    have hprim : IsPrimitiveRoot u N := Complex.isPrimitiveRoot_exp N hn
    let v : Circle := ⟨u,mem_sphere_zero_iff_norm.mpr (Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one hn)⟩
    have hu : (v:ℂ)^a ≠ (v:ℂ)^b := fun h => hab (hprim.pow_inj (by dsimp [N]; omega) (by dsimp [N]; omega) h)
    have K : (v:ℂ)^a*conj ((v:ℂ)^b) ≠ 1 := by
      rw [map_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv,inv_pow,← div_eq_mul_inv]
      exact fun h => hu ((div_eq_one_iff_eq (pow_ne_zero _ (by simp))).mp h)
    have H := (rotation v).measurePreserving.integral_comp (rotation v).toHomeomorph.measurableEmbedding (mixed a b)
    have eqn (z : ℂ) : mixed a b (rotation v z) = ((v:ℂ)^a*conj ((v:ℂ)^b))*mixed a b z := by
      simp only [mixed,rotation_apply,mul_pow,map_mul,norm_mul,Circle.norm_coe,one_mul]
      ring
    simp_rw [eqn] at H
    rw [integral_const_mul] at H
    exact (mul_eq_zero.mp (show ((v:ℂ)^a*conj ((v:ℂ)^b)-1) * (∫ z : ℂ, mixed a b z) = 0 by
      rw [sub_mul,H,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr K)

theorem mixed_integrable (a b : ℕ) : Integrable (mixed a b) := by
  have h (k : ℕ) : Integrable (fun z : ℂ => ‖z‖^(2*k)*Real.exp (-‖z‖^2)) := by
    by_contra hn
    have H := scalar_even_gaussian k
    rw [integral_undef hn] at H
    exact (mul_pos discArea_pos (by positivity : 0 < (k.factorial:ℝ))).ne' H.symm
  have h₀ : Integrable (fun z : ℂ => Real.exp (-‖z‖^2)) := by simpa using h 0
  have hc : Continuous (mixed a b) := by
    unfold mixed
    exact ((continuous_id.pow _).mul (Complex.continuous_conj.comp (continuous_id.pow _))).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_norm.pow 2).neg)))
  apply (h₀.add (h (a+b))).mono' hc.aestronglyMeasurable
  filter_upwards with z
  simp only [mixed,norm_mul,norm_pow,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Pi.add_apply,← pow_add]
  have hv : ‖z‖^(a+b) ≤ 1 + ‖z‖^(2*(a+b)) := by
    rw [Nat.mul_comm 2 (a+b),pow_mul]
    nlinarith [sq_nonneg (‖z‖^(a+b) - 1)]
  linarith only [mul_le_mul_of_nonneg_right hv (Real.exp_pos (-‖z‖^2)).le]

def productMixed {d : ℕ} (a b : Exponent d) (z : Fin d → ℂ) : ℂ :=
  ∏ i, mixed (a i) (b i) (z i)

theorem product_mixed_integrable {d : ℕ} (a b : Exponent d) : Integrable (productMixed a b) :=
  Integrable.fin_nat_prod (fun i => mixed_integrable (a i) (b i))

theorem product_mixed {d : ℕ} (a b : Exponent d) :
    (∫ z, productMixed a b z) = if a = b then
      ((discArea^d * (multiFactorial a : ℝ) : ℝ) : ℂ) else 0 := by
  classical
  unfold productMixed
  rw [integral_fintype_prod_eq_prod (Fin d) (fun i => mixed (a i) (b i))]
  simp_rw [scalar_mixed]
  split_ifs with h
  · subst b
    simp [multiFactorial,Finset.prod_mul_distrib]
  · obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by simpa only [← not_forall] using (fun H => h (Finsupp.ext H))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

#print axioms scalar_mixed
#print axioms mixed_integrable
#print axioms product_mixed
end ADMath.GaussianFischer
