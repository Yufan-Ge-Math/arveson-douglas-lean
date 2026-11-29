import ADMath.PaperStatement
import Mathlib.Analysis.Normed.Operator.Compact

/-! Compactness of the commutators on the completed Hilbert quotient. -/
noncomputable section
open Filter Topology Set
namespace ADMath.CompactCommutators
open CompletedQuotient
open scoped ADMath.CompletedQuotient
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem compact_of_finite_range (A : V →L[ℂ] V) {k : ℕ}
    (h : Module.rank ℂ (LinearMap.range A.toLinearMap) ≤ k) : IsCompactOperator A := by
  let Y := LinearMap.range A.toLinearMap
  letI : FiniteDimensional ℂ Y := Module.rank_lt_aleph0_iff.mp (h.trans_lt (Cardinal.nat_lt_aleph0 k))
  let F := A.codRestrict Y (fun x => ⟨x,rfl⟩)
  have hf : IsCompactOperator F :=
    ⟨Metric.closedBall (F 0) 1, isCompact_closedBall _ _,
      F.continuous.continuousAt (Metric.closedBall_mem_nhds _ one_pos)⟩
  exact hf.continuous_comp Y.subtypeL.continuous

theorem compact_of_finite_approximants (T : V →L[ℂ] V)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (A : V →L[ℂ] V),
      Module.rank ℂ (LinearMap.range A.toLinearMap) ≤ k ∧ ‖T-A‖ < ε) : IsCompactOperator T := by
  let S := {A : V →L[ℂ] V | IsCompactOperator A}
  have closed : IsClosed S := isClosed_setOf_isCompactOperator
  change T ∈ S
  rw [← closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k,A,hA,err⟩ := approx ε hε
  exact ⟨A,compact_of_finite_range A hA,by simpa only [dist_eq_norm] using err⟩

/-- Vanishing approximation numbers imply compactness even when their
defining infima are not attained by individual approximants. -/
theorem compact_of_small_approximation_numbers (T : V →L[ℂ] V)
    (small : ∀ ε : ℝ, 0 < ε → ∃ k, approxNumber T k < ε) : IsCompactOperator T := by
  apply compact_of_finite_approximants
  intro ε hε
  obtain ⟨k,hk⟩ := small ε hε
  let S := {e : ℝ | ∃ A : V →L[ℂ] V, Module.rank ℂ (LinearMap.range A.toLinearMap) ≤ k ∧ ‖T-A‖ ≤ e}
  have hS : S.Nonempty := by
    refine ⟨‖T‖,0,?_,by simp⟩
    simp
  obtain ⟨e,⟨A,hA,ae⟩,he⟩ := exists_lt_of_csInf_lt hS hk
  exact ⟨k,A,hA,ae.trans_lt he⟩

theorem compact_of_weak_bound (T : V →L[ℂ] V) {m : ℕ} (hm : 0 < m)
    (weak : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, approxNumber T k ≤ C*((k:ℝ)+1)^(-1/(m:ℝ))) :
    IsCompactOperator T := by
  obtain ⟨C,_,h⟩ := weak
  have hinf : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have lim : Tendsto (fun k : ℕ => C * ((k:ℝ)+1)^(-1/(m:ℝ))) atTop (𝓝 0) := by
    simpa only [neg_div,mul_zero] using ((tendsto_rpow_neg_atTop (one_div_pos.mpr hm')).comp hinf).const_mul C
  apply compact_of_small_approximation_numbers
  intro ε hε
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  exact ⟨k,(h k).trans_lt hk⟩

theorem zero_dimensional {d : ℕ} {I : Ideal (Poly d)} (graded : GradedIdeal I) (proper : I ≠ ⊤)
    (dimI : HasDimension I 0) (i j : Fin d) : IsCompactOperator (commutator I i j) := by
  letI := finite_quotient_of_dim_zero graded proper dimI
  let A := commutator I i j
  exact ⟨Metric.closedBall (A 0) 1, isCompact_closedBall _ _,
    A.continuous.continuousAt (Metric.closedBall_mem_nhds _ one_pos)⟩

theorem of_paper (paper : PaperTheorem) {d m : ℕ} {I : Ideal (Poly d)}
    (graded : GradedIdeal I) (proper : I ≠ ⊤) (dimI : HasDimension I m) (i j : Fin d) :
    IsCompactOperator (commutator I i j) := by
  cases m with
  | zero => exact zero_dimensional graded proper dimI i j
  | succ m =>
    exact compact_of_weak_bound (commutator I i j) (Nat.zero_lt_succ m)
      (((paper d I proper graded).2 _ (Nat.zero_lt_succ m) dimI i j).1)

/-- Gradient control also yields compactness directly from the degree
cutoffs, without specifying the Krull dimension of the ideal. -/
theorem of_gradient {d : ℕ} {I : Ideal (Poly d)} (graded : GradedIdeal I) {R}
    (rep : RepresentsCompression I R) (grad : GradientEstimate I) (i j : Fin d) :
    IsCompactOperator (commutator I i j) := by
  obtain ⟨B,hB,cut⟩ := PolynomialCutoffs.cutoffs_of_gradient graded rep grad
  apply compact_of_finite_approximants
  intro ε hε
  have lim : Tendsto (fun n : ℕ => B / ((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat B).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n,err⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨A,r,e⟩ := completed_approximation graded rep (div_nonneg hB (by positivity)) (cut n i j)
  exact ⟨_,A,r,e.trans_lt err⟩

theorem monomial {d : ℕ} (G : Finset (Exponent d)) (i j : Fin d) :
    IsCompactOperator (commutator (MonomialIdeals.ideal G) i j) :=
  of_gradient (MonomialIdeals.graded G) (MonomialIdeals.represents_compression G)
    (MonomialIdeals.gradientEstimate G) i j

#print axioms compact_of_weak_bound
#print axioms zero_dimensional
#print axioms of_paper
#print axioms monomial
end ADMath.CompactCommutators
