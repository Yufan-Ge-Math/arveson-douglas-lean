import ADMath.CoordinatePowers
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # The Fischer gradient estimate for monomial ideals

The derivative in direction i has at exponent b the coefficient
(bᵢ+1) times the input coefficient at b+eᵢ. Retain as a correction
the derivative monomials in the ideal. Each escaping predecessor
contributes to the energy exactly the corresponding original squared
Fischer mass times aᵢ. A generator dividing a bounds the sum of these
escaping exponents by its own total degree.
-/
noncomputable section
open scoped BigOperators
open Classical
open MvPolynomial

namespace ADMath.MonomialIdeals

def Covered {d : ℕ} (G : Finset (Exponent d)) (a : Exponent d) : Prop :=
  ∃ b ∈ G, b ≤ a

def ideal {d : ℕ} (G : Finset (Exponent d)) : Ideal (Poly d) :=
  Ideal.span ((fun b : Exponent d => monomial b (1 : ℂ)) '' (↑G : Set (Exponent d)))

/-- Keep exactly the monomials divisible by a generator in G. -/
def retained {d : ℕ} (G : Finset (Exponent d)) (p : Poly d) : Poly d := by
  classical
  exact Finsupp.filter (Covered G) p

private def escaped {d : ℕ} (G : Finset (Exponent d)) (a : Exponent d) (i : Fin d) : ℕ := by
  classical
  exact if Covered G (a - Finsupp.single i 1) then 0 else a i

private def mass {d : ℕ} (p : Poly d) (a : Exponent d) : ℝ :=
  Complex.normSq (coeff a p) * (multiFactorial a : ℝ)

private theorem mass_nonneg {d : ℕ} (p : Poly d) (a : Exponent d) : 0 ≤ mass p a :=
  mul_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)

private theorem coeff_retained {d : ℕ} (G : Finset (Exponent d)) (p : Poly d) (a : Exponent d) :
    coeff a (retained G p) = if Covered G a then coeff a p else 0 := by
  classical
  rfl

private theorem coeff_sub_retained {d : ℕ} (G : Finset (Exponent d)) (p : Poly d) (a : Exponent d) :
    coeff a (p - retained G p) = if Covered G a then 0 else coeff a p := by
  classical
  rw [coeff_sub, coeff_retained]
  split <;> simp

private theorem retained_homogeneous {d n : ℕ} {p : Poly d} (G : Finset (Exponent d))
    (hp : p.IsHomogeneous n) : (retained G p).IsHomogeneous n := by
  classical
  intro a ha
  apply hp
  rw [coeff_retained] at ha
  split at ha
  · exact ha
  · exact False.elim (ha rfl)

theorem coeff_derivative {d : ℕ} (p : Poly d) (i : Fin d) (b : Exponent d) :
    coeff b (pderiv i p) = ((b i+1 : ℕ):ℂ) * coeff (b + Finsupp.single i 1) p := by
  classical
  have hx (a : Exponent d) : coeff a (X i * pderiv i p) = (a i : ℂ) * coeff a p := by
    induction p using MvPolynomial.induction_on' with
    | monomial m c =>
      rw [X_mul_pderiv_monomial, coeff_smul]
      by_cases h : m = a
      · subst m
        simp [nsmul_eq_mul]
      · simp [coeff_monomial, h]
    | add p q hp hq =>
      simp only [map_add, mul_add, coeff_add, hp, hq]
  have he := hx (Finsupp.single i 1 + b)
  rw [coeff_X_mul] at he
  simpa [add_comm] using he

private theorem escaped_le_divisor {d : ℕ} {G : Finset (Exponent d)} {a b : Exponent d}
    (hb : b ∈ G) (hba : b ≤ a) (i : Fin d) : escaped G a i ≤ b i := by
  classical
  by_cases h : Covered G (a - Finsupp.single i 1)
  · simp [escaped, h]
  · simp only [escaped, if_neg h]
    by_contra! hn
    apply h
    refine ⟨b, hb, ?_⟩
    intro j
    by_cases hij : j = i
    · subst j
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hij)] using hba j

private theorem escaped_sum_bound {d : ℕ} {G : Finset (Exponent d)} {a : Exponent d}
    (ha : Covered G a) : ∑ i : Fin d, escaped G a i ≤ G.sup (fun b => ∑ i : Fin d, b i) := by
  obtain ⟨b, hb, hba⟩ := ha
  exact (Finset.sum_le_sum (fun i _ => escaped_le_divisor hb hba i)).trans
    (Finset.le_sup (f := fun c : Exponent d => ∑ i : Fin d, c i) hb)

private theorem coordinate_bound {d : ℕ} (G : Finset (Exponent d)) (p : Poly d) (i : Fin d) :
    fischerSq (pderiv i p - retained G (pderiv i p)) ≤
      ∑ a ∈ p.support, mass p a * (escaped G a i : ℝ) := by
  classical
  let r := pderiv i p - retained G (pderiv i p)
  let e : Exponent d := Finsupp.single i 1
  let S := r.support.map (addRightEmbedding e)
  have hdata (b : Exponent d) (hb : b ∈ r.support) :
      ¬ Covered G b ∧ coeff b r = ((b i + 1:ℕ):ℂ) * coeff (b+e) p := by
    have hr : coeff b r ≠ 0 := mem_support_iff.mp hb
    by_cases hc : Covered G b
    · exact False.elim (hr (by dsimp only [r]; rw [coeff_sub_retained, if_pos hc]))
    · exact ⟨hc, by dsimp only [r]; rw [coeff_sub_retained, if_neg hc]; exact coeff_derivative p i b⟩
  have hsub : S ⊆ p.support := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    apply mem_support_iff.mpr
    intro hz
    have hr := (hdata b hb).2
    change coeff (b + e) p = 0 at hz
    rw [hz, mul_zero] at hr
    exact (mem_support_iff.mp hb) hr
  change (∑ b ∈ r.support, mass r b) ≤ _
  calc
    _ = ∑ a ∈ S, mass p a * (escaped G a i : ℝ) := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨hc, hv⟩ := hdata b hb
      have he : escaped G (b + e) i = b i + 1 := by
        simp [escaped, e, hc]
      change mass r b = mass p (b+e) * (escaped G (b + e) i : ℝ)
      rw [he]
      unfold mass
      rw [hv, Complex.normSq_mul, Complex.normSq_natCast]
      simp only [e, multiFactorial_succ, Nat.cast_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun a _ _ => mul_nonneg (mass_nonneg _ _) (Nat.cast_nonneg _))

theorem mem_ideal_iff {d : ℕ} {G : Finset (Exponent d)} {p : Poly d} :
    p ∈ ideal G ↔ ∀ a ∈ p.support, Covered G a :=
  MvPolynomial.mem_ideal_span_monomial_image

theorem graded {d : ℕ} (G : Finset (Exponent d)) : GradedIdeal (ideal G) := by
  intro h hh n
  apply mem_ideal_iff.mpr
  intro a ha
  apply mem_ideal_iff.mp hh a
  apply mem_support_iff.mpr
  intro hx
  have hnon := mem_support_iff.mp ha
  rw [coeff_homogeneousComponent, hx] at hnon
  simp at hnon

private theorem retained_mem {d : ℕ} (G : Finset (Exponent d)) (p : Poly d) :
    retained G p ∈ ideal G := by
  apply mem_ideal_iff.mpr
  intro a ha
  by_contra hn
  have h := mem_support_iff.mp ha
  rw [coeff_retained, if_neg hn] at h
  exact h rfl

/-- The complementary part is the actual orthogonal quotient representative
for the DA pairing. -/
theorem remainder_in_quotient {d : ℕ} (G : Finset (Exponent d)) (p : Poly d) :
    InQuotientCore (ideal G) (p - retained G p) := by
  intro q hq
  unfold daPair
  apply Finset.sum_eq_zero
  intro a _
  by_cases hc : Covered G a
  · rw [coeff_sub_retained, if_pos hc, zero_mul, zero_mul]
  · have hz : coeff a q = 0 := by
      by_contra hne
      exact hc (mem_ideal_iff.mp hq a (mem_support_iff.mpr hne))
    simp [hz]

/-- The compressed shifts for a monomial ideal are given by multiplication
followed by removing precisely the terms belonging to the ideal. -/
theorem represents_compression {d : ℕ} (G : Finset (Exponent d)) :
    RepresentsCompression (ideal G) (fun i f => X i * f - retained G (X i * f)) := by
  intro i f _
  refine ⟨remainder_in_quotient G _, ?_⟩
  rw [sub_sub_cancel]
  exact retained_mem G _

/-- The precise degree bound holds for the projected derivative of every
complex polynomial in the ideal, even before restricting to one degree. -/
theorem projected_gradient_sq_bound {d : ℕ} (G : Finset (Exponent d))
    {h : Poly d} (hh : h ∈ ideal G) :
    ∑ i : Fin d, fischerSq (pderiv i h - retained G (pderiv i h)) ≤
      ((G.sup (fun a => ∑ i : Fin d, a i) : ℕ) : ℝ) * fischerSq h := by
  classical
  let g := G.sup (fun a => ∑ i : Fin d, a i)
  calc
      _ ≤ ∑ i : Fin d, ∑ a ∈ h.support, mass h a * (escaped G a i : ℝ) :=
        Finset.sum_le_sum (fun i _ => coordinate_bound G h i)
      _ = ∑ a ∈ h.support, mass h a * (∑ i : Fin d, (escaped G a i : ℝ)) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ a ∈ h.support, mass h a * (g : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        apply mul_le_mul_of_nonneg_left _ (mass_nonneg _ _)
        exact_mod_cast escaped_sum_bound (mem_ideal_iff.mp hh a ha)
      _ = (g : ℝ) * fischerSq h := by
        rw [← Finset.sum_mul, mul_comm]
        rfl

/-- The concrete Fischer estimate in the main manuscript's formulation.
The degree maximum is zero for the empty generating family. -/
theorem gradientEstimate {d : ℕ} (G : Finset (Exponent d)) : GradientEstimate (ideal G) := by
  refine ⟨((G.sup (fun a => ∑ i : Fin d, a i) : ℕ) : ℝ), Nat.cast_nonneg _, ?_⟩
  intro n h hh hhom
  refine ⟨fun i => retained G (pderiv i h), ?_, projected_gradient_sq_bound G hh⟩
  intro i
  refine ⟨retained_mem G _, retained_homogeneous G ?_⟩
  simpa using (hhom.pderiv (i := i))

end ADMath.MonomialIdeals

#print axioms ADMath.MonomialIdeals.graded
#print axioms ADMath.MonomialIdeals.represents_compression
#print axioms ADMath.MonomialIdeals.projected_gradient_sq_bound
#print axioms ADMath.MonomialIdeals.gradientEstimate
