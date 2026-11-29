import ADMath.CompletedQuotient
import ADMath.Implications
import ADMath.AffineGrowth

/-! The assertion to be checked is about a prescribed Hilbert space and
its compressed shifts. Weak and strong ideals are expressed by the
approximation numbers of the actual bounded operators, indexed from zero. -/
noncomputable section
namespace ADMath
open CompletedQuotient
open scoped ADMath.CompletedQuotient

def PaperTheorem : Prop :=
  ∀ (d : ℕ) (I : Ideal (Poly d)), I ≠ ⊤ → GradedIdeal I →
    (HasDimension I 0 → FiniteDimensional ℂ (quotient I)) ∧
    ∀ m : ℕ, 0 < m → HasDimension I m → ∀ i j : Fin d,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, approxNumber (commutator I i j) k ≤
        C * ((k:ℝ)+1)^(-1/(m:ℝ))) ∧
      ∀ p : ℝ, (m:ℝ) < p → Summable (fun k => (approxNumber (commutator I i j) k)^p)

theorem paper_of_endpoint (H : UniversalEndpoint) : PaperTheorem := by
  intro d I hproper graded
  refine ⟨finite_quotient_of_dim_zero graded hproper, ?_⟩
  intro m hm dimI i j
  obtain ⟨R,rep,weak⟩ := H d m I hm hproper graded dimI
  refine ⟨weak_completed graded rep weak i j, ?_⟩
  intro p hp
  exact strong_completed graded rep ((Nat.cast_pos.mpr hm).trans hp)
    (strongSchatten_of_weakEndpoint hm weak hp) i j

#print axioms paper_of_endpoint

theorem paper_of_gradient (H : UniversalGradient) : PaperTheorem :=
  paper_of_endpoint (AffineGrowth.endpoint_of_gradient H)

#print axioms paper_of_gradient

/-- Unconditional result on the actual Hilbert quotient for every finitely
generated monomial ideal, including the zero-dimensional branch. -/
theorem paper_monomial {d : ℕ} (G : Finset (Exponent d))
    (proper : MonomialIdeals.ideal G ≠ ⊤) :
    let I := MonomialIdeals.ideal G
    (HasDimension I 0 → FiniteDimensional ℂ (quotient I)) ∧
    ∀ m : ℕ, 0 < m → HasDimension I m → ∀ i j : Fin d,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, approxNumber (commutator I i j) k ≤
        C * ((k:ℝ)+1)^(-1/(m:ℝ))) ∧
      ∀ p : ℝ, (m:ℝ) < p → Summable (fun k => (approxNumber (commutator I i j) k)^p) := by
  refine ⟨finite_quotient_of_dim_zero (MonomialIdeals.graded G) proper, ?_⟩
  intro m hm dimI i j
  obtain ⟨w, h⟩ := AffineGrowth.monomial_weak_and_strong G hm proper dimI
  have rep := MonomialIdeals.represents_compression G
  exact ⟨weak_completed (MonomialIdeals.graded G) rep w i j, fun p hp =>
    strong_completed (MonomialIdeals.graded G) rep ((Nat.cast_pos.mpr hm).trans hp) (h p hp) i j⟩

#print axioms paper_monomial
end ADMath
