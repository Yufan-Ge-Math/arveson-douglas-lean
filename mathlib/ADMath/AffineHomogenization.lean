import ADMath.AffineChart

/-! Homogenization to a prescribed degree on the standard projective chart. -/
noncomputable section
namespace ADMath.AffineChart
open MvPolynomial
variable {s B : ℕ}

/-- On a monomial with exponent `a`, prepend the homogenizing exponent
`B-a.degree`. The resulting map is linear in the polynomial. -/
def homogenize (B : ℕ) : Poly s →ₗ[ℂ] Poly (s+1) :=
  Finsupp.lmapDomain ℂ ℂ (fun a : Exponent s => a.cons (B - a.degree))

@[simp] theorem homogenize_monomial (B : ℕ) (a : Exponent s) (c : ℂ) :
    homogenize B (monomial a c) = monomial (a.cons (B - a.degree)) c :=
  Finsupp.mapDomain_single

private theorem degree_cons (a : Exponent s) (i : ℕ) :
    (a.cons i).degree = i + a.degree := Finsupp.sum_cons s a i

theorem restrict_monomial_cons (a : Exponent s) (k : ℕ) (c : ℂ) :
    restrict s (monomial (a.cons k) c) = monomial a c := by
  have eqn : finSuccEquiv ℂ s (monomial (a.cons k) c) =
      Polynomial.monomial k (monomial a c) := by
    apply Polynomial.ext
    intro i
    apply MvPolynomial.ext
    intro b
    rw [finSuccEquiv_coeff_coeff, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hi : k = i
    · subst i
      rw [if_pos rfl, coeff_monomial]
      by_cases h : a = b
      · simp [h]
      · have hn : a.cons k ≠ b.cons k := fun hh => h (by simpa using congrArg Finsupp.tail hh)
        simp [hn,h]
    · have hn : a.cons k ≠ b.cons i := fun hh => hi (congrArg (fun v : Exponent (s+1) => v 0) hh)
      simp [hi,hn]
  change Polynomial.eval 1 (finSuccEquiv ℂ s _) = _
  rw [eqn, Polynomial.eval_monomial]
  simp

theorem restrict_homogenize (B : ℕ) (p : Poly s) :
    restrict s (homogenize B p) = p := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c => rw [homogenize_monomial, restrict_monomial_cons]
  | add p q hp hq => simp [hp,hq]

theorem homogenize_homogeneous {p : Poly s} (h : p.totalDegree ≤ B) :
    (homogenize B p).IsHomogeneous B := by
  classical
  rw [p.as_sum, map_sum]
  apply (homogeneousSubmodule (Fin (s+1)) ℂ B).sum_mem
  intro a ha
  rw [homogenize_monomial]
  apply isHomogeneous_monomial
  have hdeg : a.degree ≤ B := (le_totalDegree ha).trans h
  rw [degree_cons, Nat.sub_add_cancel hdeg]

/-- Dehomogenizing and rehomogenizing recovers every form of the prescribed degree. -/
theorem homogenize_restrict {F : Poly (s+1)} (hF : F.IsHomogeneous B) :
    homogenize B (restrict s F) = F := by
  classical
  calc
    _ = ∑ a ∈ F.support, homogenize B (restrict s (monomial a (coeff a F))) := by
      conv_lhs => rw [F.as_sum, map_sum, map_sum]
    _ = ∑ a ∈ F.support, monomial a (coeff a F) := by
      apply Finset.sum_congr rfl
      intro a ha
      have deg : a.degree = B := by
        by_contra hn
        exact mem_support_iff.mp ha (hF.coeff_eq_zero hn)
      have splitDeg := degree_cons a.tail (a 0)
      rw [Finsupp.cons_tail,deg] at splitDeg
      have exp : B-a.tail.degree = a 0 := by omega
      conv_lhs => arg 2; arg 2; arg 1; rw [← Finsupp.cons_tail (t := a)]
      rw [restrict_monomial_cons, homogenize_monomial, exp, Finsupp.cons_tail]
    _ = F := F.as_sum.symm

theorem restrict_injective_homogeneous {F G : Poly (s+1)}
    (hF : F.IsHomogeneous B) (hG : G.IsHomogeneous B)
    (eqn : restrict s F = restrict s G) : F = G :=
  (homogenize_restrict hF).symm.trans ((congrArg (homogenize B) eqn).trans (homogenize_restrict hG))

theorem existsUnique_homogeneous_lift {p : Poly s} (h : p.totalDegree ≤ B) :
    ∃! F : Poly (s+1), F.IsHomogeneous B ∧ restrict s F = p :=
  ⟨homogenize B p, ⟨homogenize_homogeneous h, restrict_homogenize B p⟩,
    fun F hF => restrict_injective_homogeneous hF.1 (homogenize_homogeneous h)
      (hF.2.trans (restrict_homogenize B p).symm)⟩

#print axioms existsUnique_homogeneous_lift
#print axioms restrict_injective_homogeneous
end ADMath.AffineChart
