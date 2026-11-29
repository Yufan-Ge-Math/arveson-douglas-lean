import ADMath.Statement
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

noncomputable section
open scoped BigOperators
open MvPolynomial
namespace ADMath

def generatorDerivative {d k : ℕ} (f a : Fin k → Poly d) (i : Fin d) : Poly d :=
  ∑ l, pderiv i (f l) * a l

theorem differentiate_presentation {d k : ℕ} (f a : Fin k → Poly d) (i : Fin d) :
    pderiv i (∑ l, f l * a l) - generatorDerivative f a i =
      ∑ l, f l * pderiv i (a l) := by
  classical
  simp [generatorDerivative, map_sum, pderiv_mul, Finset.sum_add_distrib, mul_comm,
    add_comm]

/-- The estimate on actual differentiated generator combinations used in
Proposition 5.1. It neither refers to quotient projections nor assumes
the existence of elements realizing distances to the ideal. -/
def DifferentiatedDivision {d : ℕ} (I : Ideal (Poly d)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (h : Poly d), h ∈ I → h.IsHomogeneous (n+1) →
    ∃ (s t k : ℕ) (f a : Fin k → Poly d), s+t=n ∧
      (∀ l, f l ∈ I ∧ (f l).IsHomogeneous (s+1) ∧ (a l).IsHomogeneous t) ∧
      h = ∑ l, f l * a l ∧
      (∑ i, fischerSq (generatorDerivative f a i)) ≤ C * fischerSq h

theorem gradient_of_differentiatedDivision {d : ℕ} {I : Ideal (Poly d)}
    (H : DifferentiatedDivision I) : GradientEstimate I := by
  classical
  obtain ⟨C, hC, divide⟩ := H
  refine ⟨C, hC, ?_⟩
  intro n h hh hhom
  obtain ⟨s,t,k,f,a,deg,gens,repr,estimate⟩ := divide n h hh hhom
  let v := fun i : Fin d => pderiv i h - generatorDerivative f a i
  refine ⟨v, ?_, ?_⟩
  · intro i
    constructor
    · change pderiv i h - generatorDerivative f a i ∈ I
      rw [repr, differentiate_presentation]
      exact I.sum_mem fun l _ => I.mul_mem_right _ (gens l).1
    · have hh' : (pderiv i h).IsHomogeneous n := by simpa using hhom.pderiv (i := i)
      apply hh'.sub
      unfold generatorDerivative
      apply IsHomogeneous.sum
      intro l _
      have hf : (pderiv i (f l)).IsHomogeneous s := by
        simpa using (gens l).2.1.pderiv (i := i)
      exact deg ▸ hf.mul (gens l).2.2
  · simpa only [v, sub_sub_cancel] using estimate

#print axioms differentiate_presentation
#print axioms gradient_of_differentiatedDivision
end ADMath
