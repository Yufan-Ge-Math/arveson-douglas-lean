import ADMath.GeometricCone
import GradedSingularFamily
import SpectralMultiplicity

/-! The manuscript's statement in terms of its actual Hilbert-space spectrum.
Every commutator has a complete right singular family, and both spectral
estimates below count each vector of that family with its multiplicity. -/
noncomputable section
open Set
open scoped ADMath.CompletedQuotient
namespace ADMath.CompletedSpectralTheorem
open CompletedQuotient SingularValues SpectralEndpoint

def Conclusions {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (m : ℕ) : Prop :=
  IsCompactOperator T ∧ (∀ k, approxNumber T k = spectralNumber T k) ∧
  (0 < m → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, spectralNumber T k ≤ C*((k:ℝ)+1)^(-1/(m:ℝ))) ∧
  ∃ (ι : Type) (v : ι → E), Countable ι ∧ Orthonormal ℂ v ∧
    (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ ∧
    (∀ i, T.adjoint (T (v i)) = ((‖T (v i)‖ : ℂ)^2) • v i) ∧
    ∀ p : ℝ, (m:ℝ) < p → Summable (fun i => ‖T (v i)‖^p)

theorem homogeneous {d : ℕ} {I : Ideal (Poly d)} (proper : I ≠ ⊤) (graded : GradedIdeal I) :
    ∃ m : ℕ, m ≤ d ∧ HasDimension I m ∧ (m = 0 → FiniteDimensional ℂ (quotient I)) ∧
      ∀ i j : Fin d, Conclusions (commutator I i j) m := by
  obtain ⟨m, md, dimI, finite, bound⟩ := VerifiedAlgebraicQuotients.homogeneous proper graded
  refine ⟨m, md, dimI, finite, ?_⟩
  intro i j
  let T := commutator I i j
  obtain ⟨compact, weak, strong⟩ := bound i j
  obtain ⟨ι, v, cnt, orth, full, eig⟩ := GradedSingularFamily.commutator_complete_family graded i j
  have agree (k) : approxNumber T k = spectralNumber T k :=
    SpectralMultiplicity.approx_eq_of_dense T v orth (by rw [full])
      (fun a => ‖T (v a)‖) (fun _ => norm_nonneg _) eig k
  refine ⟨compact, agree, ?_, ι, v, cnt, orth, full, eig, ?_⟩
  · intro hm
    obtain ⟨C, pos, hb⟩ := weak hm
    exact ⟨C, pos, fun k => (spectral_bounds T k).2.trans (hb k)⟩
  · intro p hp
    exact summable_family T v orth (fun a => ‖T (v a)‖) (fun _ => norm_nonneg _) eig
      ((Nat.cast_nonneg m).trans_lt hp) (strong p hp)

/-- In the cone formulation the quotient may be defined using the part
of the cone in the open ball and the dimension using the full cone. -/
theorem affine_cone {d : ℕ} {V : Set (Fin d → ℂ)} (nonempty : V.Nonempty)
    (cone : GeometricCone.IsCone V) :
    let I := MvPolynomial.vanishingIdeal (V ∩ GeometricCone.unitBall d)
    ∃ m : ℕ, m ≤ d ∧ HasDimension (MvPolynomial.vanishingIdeal V) m ∧
      (m = 0 → FiniteDimensional ℂ (quotient I)) ∧
      ∀ i j : Fin d, Conclusions (commutator I i j) m := by
  dsimp only
  rw [GeometricCone.ball_vanishing cone]
  exact homogeneous (GeometricCone.proper nonempty) (GeometricCone.graded cone)

#print axioms affine_cone
#print axioms homogeneous
end ADMath.CompletedSpectralTheorem
