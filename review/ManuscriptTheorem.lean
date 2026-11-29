import CompletedSpectralTheorem

/-! A review entry for Theorem 1.1 of the accompanying manuscript.
At a positive index N, spectralNumber T (N-1) is the N-th singular value.
The sum indexed by k starts at the first singular value (k = 0).
-/
noncomputable section

namespace ADMath.ManuscriptReview

open CompletedQuotient SpectralEndpoint
open scoped BigOperators ADMath.CompletedQuotient

theorem theorem_one_one {d : ℕ} {I : Ideal (Poly d)}
    (proper : I ≠ ⊤) (graded : GradedIdeal I) :
    ∃ m : ℕ, HasDimension I m ∧
      (m = 0 → FiniteDimensional ℂ (quotient I)) ∧
      (∀ i j : Fin d, IsCompactOperator (commutator I i j) ∧
        ∀ p : ℝ, (m : ℝ) < p →
          Summable (fun k : ℕ => (spectralNumber (commutator I i j) k) ^ p)) ∧
      (0 < m → ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : Fin d) (N : ℕ), 1 ≤ N →
        spectralNumber (commutator I i j) (N - 1) ≤ C * (N : ℝ) ^ (-1 / (m : ℝ))) := by
  classical
  obtain ⟨m, _, dim, finite, bounds⟩ := SpectralEndpoint.homogeneous proper graded
  refine ⟨m, dim, finite, fun i j => ⟨(bounds i j).1, (bounds i j).2.2⟩, ?_⟩
  intro hm
  let C (a : Fin d × Fin d) : ℝ := ((bounds a.1 a.2).2.1 hm).choose
  have nonneg (a : Fin d × Fin d) : 0 ≤ C a :=
    ((bounds a.1 a.2).2.1 hm).choose_spec.1
  refine ⟨∑ a, C a, Finset.sum_nonneg (fun a _ => nonneg a), ?_⟩
  intro i j N hN
  cases N with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    have le_sum : C (i, j) ≤ ∑ a, C a :=
      Finset.single_le_sum (f := C) (fun a _ => nonneg a) (Finset.mem_univ (i, j))
    exact (((bounds i j).2.1 hm).choose_spec.2 k).trans
      (mul_le_mul_of_nonneg_right le_sum (Real.rpow_nonneg (by positivity) _))

#print axioms theorem_one_one
#print axioms ADMath.CompletedSpectralTheorem.homogeneous

end ADMath.ManuscriptReview
