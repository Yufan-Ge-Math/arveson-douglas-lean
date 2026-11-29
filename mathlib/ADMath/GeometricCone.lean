import ADMath.VerifiedAlgebraicQuotients
import Mathlib.RingTheory.Nullstellensatz

/-! The homogeneous geometric corollary for the reduced affine coordinate ring of a complex
cone. Its operator is the compression on the Drury–Arveson orthogonal complement of the
polynomial vanishing ideal. -/
noncomputable section
open MvPolynomial
namespace ADMath.GeometricCone
open scoped CompletedQuotient
open CompletedQuotient
variable {d : ℕ}

def IsCone (V : Set (Fin d → ℂ)) : Prop :=
  ∀ (x : Fin d → ℂ), x ∈ V → ∀ a : ℂ, a • x ∈ V

theorem proper {V : Set (Fin d → ℂ)} (h : V.Nonempty) : vanishingIdeal V ≠ ⊤ := by
  obtain ⟨x,hx⟩ := h
  intro e
  have one : (1 : Poly d) ∈ vanishingIdeal V := e ▸ Submodule.mem_top
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using one x hx)

theorem radical (V : Set (Fin d → ℂ)) : (vanishingIdeal V).IsRadical := by
  rintro f ⟨n,hn⟩ x hx
  exact pow_eq_zero (show (eval x f)^n=0 by simpa using hn x hx)

/-- Every homogeneous component is recovered as a univariate coefficient on each line. -/
theorem graded {V : Set (Fin d → ℂ)} (h : IsCone V) : GradedIdeal (vanishingIdeal V) := by
  classical
  intro f hf n x hx
  let c := fun j => eval x (homogeneousComponent j f)
  let P : Polynomial ℂ := ∑ j ∈ Finset.range (f.totalDegree+1), Polynomial.monomial j (c j)
  have hz : P=0 := by
    apply Polynomial.funext
    intro a
    have line := hf (a • x) (h x hx a)
    have ev : eval (a • x) f = ∑ j ∈ Finset.range (f.totalDegree+1), a^j*c j := by
      conv_lhs => enter [2]; rw [←sum_homogeneousComponent f]
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ => SphereMoments.eval_scale
        (homogeneousComponent_isHomogeneous j f) x a)
    rw [ev] at line
    simpa [P,Polynomial.eval_finset_sum,Polynomial.eval_monomial,mul_comm] using line
  by_cases hn : n ∈ Finset.range (f.totalDegree+1)
  · have eq := congrArg (fun Q : Polynomial ℂ => Q.coeff n) hz
    simpa [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, hn, c] using eq
  · have hi : f.totalDegree < n := by simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hn
    rw [homogeneousComponent_eq_zero n f hi,map_zero]

/-- The dimension is that of the affine cone, namely the Krull dimension of its reduced
coordinate ring. The zero-dimensional case is included. -/
theorem paper {V : Set (Fin d → ℂ)} (nonempty : V.Nonempty) (cone : IsCone V) :
    let I := vanishingIdeal V
    (ringKrullDim (Poly d ⧸ I) = 0 → FiniteDimensional ℂ (quotient I)) ∧
    ∀ m : ℕ, 0<m → ringKrullDim (Poly d ⧸ I) = (m : WithBot ℕ∞) → ∀ i j : Fin d,
      (∃ C : ℝ, 0≤C ∧ ∀ k : ℕ, approxNumber (commutator I i j) k ≤
        C*((k:ℝ)+1)^(-1/(m:ℝ))) ∧
      ∀ p : ℝ, (m:ℝ)<p → Summable (fun k => (approxNumber (commutator I i j) k)^p) := by
  let H := VerifiedHomogeneous.paper d (vanishingIdeal V) (proper nonempty) (graded cone)
  exact ⟨fun h => H.1 (by simpa [HasDimension] using h),H.2⟩

/-- Compactness needs no numerical Krull-dimension input. -/
theorem compact {V : Set (Fin d → ℂ)} (nonempty : V.Nonempty) (cone : IsCone V) (i j : Fin d) :
    IsCompactOperator (commutator (vanishingIdeal V) i j) := by
  obtain ⟨R,rep⟩ := exists_compression (graded cone)
  exact CompactCommutators.of_gradient (graded cone) rep
    (VerifiedHomogeneous.gradient d _ (proper nonempty) (graded cone)) i j

/-- The standard open Euclidean ball in the affine coordinates of the cone. -/
def unitBall (d : ℕ) : Set (Fin d → ℂ) := {x | ∑ i, ‖x i‖^2 < 1}

/-- Intersecting a cone with the open unit ball preserves its polynomial vanishing ideal. -/
theorem ball_vanishing {V : Set (Fin d → ℂ)} (cone : IsCone V) :
    vanishingIdeal (V ∩ unitBall d)=vanishingIdeal V := by
  classical
  apply le_antisymm _ (vanishingIdeal_anti_mono Set.inter_subset_left)
  intro f hf x hx
  let P : Polynomial ℂ := ∑ j ∈ Finset.range (f.totalDegree+1),
    Polynomial.monomial j (eval x (homogeneousComponent j f))
  have ev (a : ℂ) : P.eval a=eval (a • x) f := by
    conv_rhs => enter [2]; rw [←sum_homogeneousComponent f]
    simp only [P,Polynomial.eval_finset_sum,Polynomial.eval_monomial,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact (mul_comm ..).trans (SphereMoments.eval_scale
      (homogeneousComponent_isHomogeneous j f) x a).symm
  have cont : Continuous (fun a : ℂ => ∑ i, ‖a*x i‖^2) := by fun_prop
  have inside : {a : ℂ | ∑ i, ‖a*x i‖^2 < 1} ∈ nhds 0 :=
    (isOpen_lt cont continuous_const).mem_nhds (by simp)
  have hz := P.eq_zero_of_infinite_isRoot ((infinite_of_mem_nhds 0 inside).mono (by
    intro a ha
    change P.eval a=0
    rw [ev]
    exact hf _ ⟨cone x hx a,ha⟩))
  have e := ev 1
  simpa [hz] using e.symm

/-- The dimension is produced for every nonempty scalar-invariant set. The compressed
shifts can equivalently be formed using the part of the cone inside the open unit ball. -/
theorem affine_cone {V : Set (Fin d → ℂ)} (nonempty : V.Nonempty) (cone : IsCone V) :
    let I := vanishingIdeal (V ∩ unitBall d)
    ∃ m : ℕ, m≤d ∧ ringKrullDim (Poly d ⧸ vanishingIdeal V)=(m:WithBot ℕ∞) ∧
      (m=0 → FiniteDimensional ℂ (quotient I)) ∧ ∀ i j : Fin d,
      IsCompactOperator (commutator I i j) ∧
      (0<m → ∃ C : ℝ, 0≤C ∧ ∀ k : ℕ, approxNumber (commutator I i j) k ≤
        C*((k:ℝ)+1)^(-1/(m:ℝ))) ∧
      ∀ p : ℝ, (m:ℝ)<p → Summable (fun k => (approxNumber (commutator I i j) k)^p) := by
  dsimp only
  rw [ball_vanishing cone]
  exact VerifiedAlgebraicQuotients.homogeneous (proper nonempty) (graded cone)

#print axioms affine_cone
#print axioms ball_vanishing
#print axioms graded
#print axioms paper
#print axioms compact
end ADMath.GeometricCone
