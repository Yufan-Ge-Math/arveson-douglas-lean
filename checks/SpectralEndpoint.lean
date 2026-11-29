import SingularValues

/-! Singular values through spectral multiplicity. At index k, the spectral
number is the supremum of thresholds attained by k+1 orthonormal right
singular vectors. Zero is always a candidate (zero padding in finite rank
and finite dimension). No enumeration or singular decomposition is an
argument of the conclusion. -/
noncomputable section
open Set
namespace ADMath.SpectralEndpoint
open CompletedQuotient SingularValues
open scoped ADMath.CompletedQuotient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def thresholds (T : E →L[ℂ] E) (k : ℕ) : Set ℝ :=
  insert 0 {c | 0 < c ∧ ∃ (v : Fin (k+1) → E) (σ : Fin (k+1) → ℝ),
    Orthonormal ℂ v ∧ (∀ i, c ≤ σ i) ∧
      ∀ i, T.adjoint (T (v i)) = ((σ i : ℂ)^2) • v i}

def spectralNumber (T : E →L[ℂ] E) (k : ℕ) : ℝ := sSup (thresholds T k)

theorem threshold_le {T : E →L[ℂ] E} {k : ℕ} {c : ℝ} (hc : c ∈ thresholds T k) :
    c ≤ approxNumber T k := by
  rcases hc with h | ⟨pos, v, σ, orth, high, eig⟩
  · exact h ▸ approx_nonneg T k
  · exact finite_minmax T v orth σ eig pos.le high

theorem spectral_bounds (T : E →L[ℂ] E) (k : ℕ) :
    0 ≤ spectralNumber T k ∧ spectralNumber T k ≤ approxNumber T k := by
  have hz : (0:ℝ) ∈ thresholds T k := Set.mem_insert ..
  have up : BddAbove (thresholds T k) := ⟨approxNumber T k, fun _ h => threshold_le h⟩
  exact ⟨le_csSup up hz, csSup_le ⟨0, hz⟩ (fun _ h => threshold_le h)⟩

/-- Endpoint and summability for the spectral sequence of the actual
compressed commutator, defined without a chosen set of eigenvectors. -/
theorem homogeneous {d : ℕ} {I : Ideal (Poly d)} (proper : I ≠ ⊤) (graded : GradedIdeal I) :
    ∃ m : ℕ, m ≤ d ∧ HasDimension I m ∧ (m = 0 → FiniteDimensional ℂ (quotient I)) ∧
      ∀ i j : Fin d, IsCompactOperator (commutator I i j) ∧
        (0 < m → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, spectralNumber (commutator I i j) k ≤
          C * ((k:ℝ)+1)^(-1/(m:ℝ))) ∧
        ∀ p : ℝ, (m:ℝ) < p → Summable (fun k => (spectralNumber (commutator I i j) k)^p) := by
  obtain ⟨m, md, dim, finite, all⟩ := VerifiedAlgebraicQuotients.homogeneous proper graded
  refine ⟨m, md, dim, finite, ?_⟩
  intro i j
  obtain ⟨compact, weak, strong⟩ := all i j
  refine ⟨compact, ?_, ?_⟩
  · intro hm
    obtain ⟨C, nonneg, bound⟩ := weak hm
    exact ⟨C, nonneg, fun k => (spectral_bounds _ k).2.trans (bound k)⟩
  · intro p hp
    have p0 : 0 ≤ p := (Nat.cast_nonneg m).trans hp.le
    exact Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (spectral_bounds _ k).1 _)
      (fun k => Real.rpow_le_rpow (spectral_bounds _ k).1 (spectral_bounds _ k).2 p0) (strong p hp)

#print axioms threshold_le
#print axioms spectral_bounds
#print axioms homogeneous
end ADMath.SpectralEndpoint
