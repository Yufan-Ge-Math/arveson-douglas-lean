import ADMath.CauchyReconstruction
import ADMath.WienerUniqueness
import ADMath.AffineHomogenization
import Mathlib.Algebra.MvPolynomial.Funext

/-! Polynomial growth of an entire function on an affine chart. Iterated
Cauchy integrals give the coefficients, and letting the polyradius grow
kills every coefficient above the growth degree. -/
noncomputable section
open MvPolynomial Set
namespace ADMath.PolynomialGrowth
open WienerCones WienerHolomorphic CauchyRestriction CauchyReconstruction
variable {s B : ℕ} {f : Chart s → ℂ} {M : ℝ}

def AtRadius (f : Chart s → ℂ) (R : ℝ) (a : Exp s) := coefficient (fun _ => 2*R) a f

def Growth (f : Chart s → ℂ) (B : ℕ) (M : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ w : Chart s, (∀ i, ‖w i‖ = 2*R) → ‖f w‖ ≤ M*(2*R)^B

theorem summable_radius (hf : Growth f B M) {R : ℝ} (hR : 1 ≤ R) :
    Summable (fun a => ‖AtRadius f R a‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    ((geometric_mass s).summable.mul_left (M*(2*R)^B))
  intro a
  have K := half_radius_bound (fun _ : Fin s => R) (fun _ => by linarith) f (hf R hR) a
  apply le_trans _ K
  apply le_mul_of_one_le_right (norm_nonneg _)
  rw [Finset.prod_pow_eq_pow_sum]
  exact one_le_pow₀ hR

theorem expansion (hd : Differentiable ℂ f) (hf : Growth f B M) {R : ℝ} (hR : 1 ≤ R)
    (z : Chart s) (hz : ∀ i, ‖z i‖ ≤ R) :
    HasSum (fun a => AtRadius f R a * character a z) (f z) :=
  reconstruct (fun _ => R) (fun _ => by linarith) f hd.differentiableOn (hf R hR) z hz

theorem independent_radius (hd : Differentiable ℂ f) (hf : Growth f B M) {R : ℝ}
    (hR : 1 ≤ R) (a : Exp s) : AtRadius f R a = AtRadius f 1 a := by
  have sa := summable_radius hf hR
  have sb := summable_radius hf le_rfl
  apply sub_eq_zero.mp
  apply WienerUniqueness.coefficients_unique (fun i => AtRadius f R i - AtRadius f 1 i) _ _ a
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_sub_le _ _) (sa.add sb)
  · intro z hz
    have p := expansion hd hf hR z (fun i => (hz i).le.trans hR)
    have q := expansion hd hf le_rfl z (fun i => (hz i).le)
    have h := (p.sub q).tsum_eq
    simpa only [sub_mul,sub_self] using h

theorem high_coeff_zero (hd : Differentiable ℂ f) (hf : Growth f B M) (a : Exp s)
    (ha : B < ∑ i, a i) : AtRadius f 1 a = 0 := by
  by_contra ne
  let v := ‖AtRadius f 1 a‖
  have hv : 0 < v := norm_pos_iff.mpr ne
  let R := max 1 (M/v+1)
  have hR : 1 ≤ R := le_max_left _ _
  have hMv : M < v*(2*R) := by
    have hb : M/v+1 ≤ R := le_max_right _ _
    have hq : M/v < 2*R := by linarith
    have := (div_lt_iff₀ hv).mp hq
    linarith
  have RR : 1 ≤ 2*R := by linarith
  have pos : 0 < 2*R := by linarith
  have h := coefficient_bound (fun _ : Fin s => 2*R) (fun _ => pos) a f (hf R hR)
  change ‖AtRadius f R a‖ ≤ _ at h
  rw [independent_radius hd hf hR a,Finset.prod_pow_eq_pow_sum] at h
  have hp : 0 < (2*R)^B := by positivity
  have hq : 0 < (2*R)^(∑ i, a i) := by positivity
  have h' := (le_div_iff₀ hq).mp h
  have comp := pow_le_pow_right₀ RR (show B+1 ≤ ∑ i, a i by omega)
  rw [pow_succ] at comp
  have h'' : v*((2*R)^B*(2*R)) ≤ M*(2*R)^B :=
    (mul_le_mul_of_nonneg_left comp hv.le).trans h'
  have hh := (mul_lt_mul_of_pos_right hMv hp)
  linarith only [show M*(2*R)^B < v*((2*R)^B*(2*R)) by simpa only [mul_assoc,mul_comm,mul_left_comm] using hh, h'']

#print axioms high_coeff_zero

/-- An entire affine representative obeying the line-bundle growth bound
is an actual polynomial of total degree at most the twist. -/
theorem polynomial (hd : Differentiable ℂ f) (hf : Growth f B M) :
    ∃ p : Poly s, p.totalDegree ≤ B ∧ ∀ z, eval z p = f z := by
  classical
  let E := (Finsupp.finite_of_degree_le (σ := Fin s) B).toFinset
  let c := fun a : Exponent s => AtRadius f 1 a
  let p : Poly s := ∑ a ∈ E, monomial a (c a)
  refine ⟨p,totalDegree_finsetSum_le (fun a ha =>
    (totalDegree_monomial_le _ _).trans (show a.degree ≤ B by simpa only [E,Set.Finite.mem_toFinset] using ha)),?_⟩
  intro z
  let R := max 1 ‖z‖
  have hR : 1 ≤ R := le_max_left _ _
  have hz := expansion hd hf hR z (fun i => (norm_le_pi_norm z i).trans (le_max_right _ _))
  let e : Exponent s ≃ Exp s := Finsupp.equivFunOnFinite
  have hex := (e.hasSum_iff).mpr hz
  have zero (a : Exponent s) (ha : a ∉ E) : AtRadius f R (e a) * character (e a) z = 0 := by
    rw [independent_radius hd hf hR,high_coeff_zero hd hf,zero_mul]
    have hb : B < a.degree := lt_of_not_ge (fun h => ha (by simpa only [E,Set.Finite.mem_toFinset] using h))
    exact hb.trans_le (le_of_eq (Finsupp.sum_fintype a (fun _ k => k) (fun _ => rfl)))
  have eval_term (a : Exponent s) :
      eval z (monomial a (c a)) = AtRadius f R (e a)* character (e a) z := by
    rw [independent_radius hd hf hR,MvPolynomial.eval_monomial]
    congr 1
    exact Finsupp.prod_fintype a (fun i k => z i ^ k) (fun i => pow_zero _)
  change eval z (∑ a ∈ E, monomial a (c a)) = _
  rw [map_sum]
  simp_rw [eval_term]
  exact (hasSum_sum_of_ne_finset_zero zero).unique hex

#print axioms polynomial

theorem unique_homogeneous_section (hd : Differentiable ℂ f) (hM : 0 ≤ M)
    (bound : ∀ z, ‖f z‖ ≤ M*(1+‖z‖)^B) :
    ∃! F : Poly (s+1), F.IsHomogeneous B ∧ ∀ z, eval z (AffineChart.restrict s F) = f z := by
  have growth : Growth f B (M*2^B) := by
    intro R hR w hw
    have hw' : ‖w‖ ≤ 2*R :=
      (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 2*R)).mpr (fun i => (hw i).le)
    calc
      _ ≤ M*(1+‖w‖)^B := bound w
      _ ≤ M*(2*(2*R))^B := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) B) hM
      _ = _ := by rw [mul_pow,mul_assoc]
  obtain ⟨p,hP,hf⟩ := polynomial hd growth
  obtain ⟨F,⟨hF,he⟩,uniq⟩ := AffineChart.existsUnique_homogeneous_lift hP
  refine ⟨F,⟨hF,fun z => he ▸ hf z⟩,?_⟩
  intro G hg
  apply uniq G
  refine ⟨hg.1,MvPolynomial.funext ?_⟩
  intro z
  exact (hg.2 z).trans (hf z).symm

#print axioms unique_homogeneous_section
end ADMath.PolynomialGrowth
