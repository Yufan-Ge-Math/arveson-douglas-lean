import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Polynomial-core formulation. All norms, test vectors, multiplier
relations and rank-k approximants below are explicit. The two universal
propositions at the end of the file are definitions of goals. -/

noncomputable section
open scoped BigOperators
namespace ADMath

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℂ
abbrev Exponent (d : ℕ) := Fin d →₀ ℕ

def multiFactorial {d : ℕ} (a : Exponent d) : ℕ :=
  ∏ i : Fin d, (a i).factorial

def daWeight {d : ℕ} (a : Exponent d) : ℝ :=
  (multiFactorial a : ℝ) / ((∑ i : Fin d, a i).factorial : ℝ)

/-- Drury--Arveson pairing, linear in its first argument. -/
def daPair {d : ℕ} (f g : Poly d) : ℂ :=
  ∑ a ∈ f.support, MvPolynomial.coeff a f * star (MvPolynomial.coeff a g) *
    (daWeight a : ℂ)

def daNorm {d : ℕ} (f : Poly d) : ℝ :=
  Real.sqrt (∑ a ∈ f.support, Complex.normSq (MvPolynomial.coeff a f) * daWeight a)

def fischerSq {d : ℕ} (f : Poly d) : ℝ :=
  ∑ a ∈ f.support, Complex.normSq (MvPolynomial.coeff a f) * (multiFactorial a : ℝ)

def GradedIdeal {d : ℕ} (I : Ideal (Poly d)) : Prop :=
  ∀ f ∈ I, ∀ n : ℕ, MvPolynomial.homogeneousComponent n f ∈ I

def InQuotientCore {d : ℕ} (I : Ideal (Poly d)) (f : Poly d) : Prop :=
  ∀ g ∈ I, daPair f g = 0

/-- The monomial formula for the free DA backward shift:
on positive degree n the operator is (1/n) times the partial derivative. -/
def backward {d : ℕ} (i : Fin d) (f : Poly d) : Poly d :=
  ∑ a ∈ f.support,
    MvPolynomial.monomial (a - Finsupp.single i 1)
      (MvPolynomial.coeff a f * (a i : ℂ) / (∑ j : Fin d, (a j : ℂ)))

/-- On the polynomial quotient core, Rᵢ f is the orthogonal representative
of Xᵢ f modulo I. Gradedness makes that representative a polynomial. -/
def RepresentsCompression {d : ℕ} (I : Ideal (Poly d))
    (R : Fin d → Poly d → Poly d) : Prop :=
  ∀ i f, InQuotientCore I f →
    InQuotientCore I (R i f) ∧ MvPolynomial.X i * f - R i f ∈ I

def commutatorForm {d : ℕ} (R : Fin d → Poly d → Poly d)
    (i j : Fin d) (f g : Poly d) : ℂ :=
  daPair (backward j f) (backward i g) - daPair (R i f) (R j g)

/-- Bilinear-form test for a sum of k rank-one polynomial operators
to approximate the commutator, with operator norm error at most e. -/
def HasApprox {d : ℕ} (I : Ideal (Poly d)) (R : Fin d → Poly d → Poly d)
    (i j : Fin d) (k : ℕ) (e : ℝ) : Prop :=
  ∃ u v : Fin k → Poly d,
    (∀ l, InQuotientCore I (u l) ∧ InQuotientCore I (v l)) ∧
    ∀ f g, InQuotientCore I f → InQuotientCore I g →
      ‖commutatorForm R i j f g - ∑ l : Fin k, daPair f (v l) * daPair (u l) g‖
        ≤ e * daNorm f * daNorm g

/-- Equation (1), with distance to I expressed by a witness in the preceding degree. -/
def GradientEstimate {d : ℕ} (I : Ideal (Poly d)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (h : Poly d), h ∈ I → h.IsHomogeneous (n+1) →
    ∃ v : Fin d → Poly d, (∀ i, v i ∈ I ∧ (v i).IsHomogeneous n) ∧
      (∑ i : Fin d, fischerSq (MvPolynomial.pderiv i h - v i)) ≤ C * fischerSq h

def WeakEndpoint {d : ℕ} (m : ℕ) (I : Ideal (Poly d))
    (R : Fin d → Poly d → Poly d) : Prop :=
  ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
    HasApprox I R i j k (C * ((k:ℝ) + 1) ^ (-1 / (m:ℝ)))

def StrongSchatten {d : ℕ} (p : ℝ) (I : Ideal (Poly d))
    (R : Fin d → Poly d → Poly d) : Prop :=
  ∀ i j, ∃ e : ℕ → ℝ, (∀ k, 0 ≤ e k) ∧ Summable (fun k => (e k) ^ p) ∧
    ∀ k, HasApprox I R i j k (e k)

def HasDimension {d : ℕ} (I : Ideal (Poly d)) (m : ℕ) : Prop :=
  ringKrullDim (Poly d ⧸ I) = (m : WithBot ℕ∞)

def UniversalGradient : Prop :=
  ∀ (d : ℕ) (I : Ideal (Poly d)), I ≠ ⊤ → GradedIdeal I → GradientEstimate I

def UniversalEndpoint : Prop :=
  ∀ (d m : ℕ) (I : Ideal (Poly d)), 0 < m → I ≠ ⊤ → GradedIdeal I →
    HasDimension I m → ∃ R, RepresentsCompression I R ∧ WeakEndpoint m I R

/-- The usual p-threshold in the positive-dimensional case of Theorem 1.1. -/
def HomogeneousArvesonDouglas : Prop :=
  ∀ (d m : ℕ) (I : Ideal (Poly d)), 0 < m → I ≠ ⊤ → GradedIdeal I →
    HasDimension I m → ∃ R, RepresentsCompression I R ∧
      ∀ p : ℝ, (m : ℝ) < p → StrongSchatten p I R

end ADMath
