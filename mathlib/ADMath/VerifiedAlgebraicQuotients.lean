import ADMath.VerifiedHomogeneous
import ADMath.KrullPolynomial

/-! A homogeneous ideal in the scalar Drury–Arveson module has an
actual finite Krull dimension. We explicitly include the compact
operators and every positive Schatten exponent in dimension zero. -/
noncomputable section
open scoped ADMath.CompletedQuotient
namespace ADMath.VerifiedAlgebraicQuotients
open CompletedQuotient VerifiedHomogeneous

theorem dimension_exists {d : ℕ} {I : Ideal (Poly d)} (proper : I≠⊤) :
    ∃ m : ℕ, m≤d ∧ HasDimension I m := by
  letI := Ideal.Quotient.nontrivial proper
  have lo := ringKrullDim_nonneg_of_nontrivial (R:=Poly d ⧸ I)
  have hi := (ringKrullDim_quotient_le I).trans_eq (KrullPolynomial.exact_dimension ℂ d)
  obtain ⟨a,e⟩ := WithBot.ne_bot_iff_exists.mp ((WithBot.bot_lt_coe (0:ℕ∞)).trans_le lo).ne'
  rw [←e] at hi
  have ha : a≤(d:ℕ∞) := WithBot.coe_le_coe.mp hi
  obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp (ha.trans_lt (ENat.coe_lt_top d)).ne
  refine ⟨m,?_,?_⟩
  · rw [←hm] at ha; exact_mod_cast ha
  · change ringKrullDim (Poly d ⧸ I)=(m:WithBot ℕ∞)
    rw [←e,←hm]; rfl

theorem compact {d : ℕ} {I : Ideal (Poly d)} (proper : I≠⊤) (graded : GradedIdeal I)
    (i j : Fin d) : IsCompactOperator (commutator I i j) := by
  obtain ⟨m,_,hm⟩ := dimension_exists proper
  exact CompactCommutators.of_paper paper graded proper hm i j

theorem finite_schatten {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →L[ℂ] V) {p : ℝ} (hp : 0<p) : Summable (fun n => (approxNumber T n)^p) := by
  apply summable_of_ne_finset_zero (s:=Finset.range (Module.finrank ℂ V))
  intro n out
  have rank : Module.rank ℂ (LinearMap.range T.toLinearMap)≤(n:Cardinal) := by
    apply (rank_range_le T.toLinearMap).trans
    rw [←Module.finrank_eq_rank]
    exact_mod_cast (Nat.le_of_not_gt (fun h => out (Finset.mem_range.mpr h)))
  have hz := le_antisymm (approx_le T T rank (by simp : ‖T-T‖≤0)) (approx_nonneg T n)
  simpa only [hz] using Real.zero_rpow hp.ne'

/-- The dimension and conclusions are provided for every proper homogeneous
scalar ideal, with no dimension hypothesis. -/
theorem homogeneous {d : ℕ} {I : Ideal (Poly d)} (proper : I≠⊤) (graded : GradedIdeal I) :
    ∃ m : ℕ, m≤d ∧ HasDimension I m ∧ (m=0 → FiniteDimensional ℂ (quotient I)) ∧
    ∀ i j : Fin d, IsCompactOperator (commutator I i j) ∧
      (0<m → ∃ C : ℝ, 0≤C ∧ ∀ k : ℕ, approxNumber (commutator I i j) k ≤ C*((k:ℝ)+1)^(-1/(m:ℝ))) ∧
      ∀ p : ℝ, (m:ℝ)<p → Summable (fun k => (approxNumber (commutator I i j) k)^p) := by
  obtain ⟨m,md,dim⟩ := dimension_exists proper
  have conclusion := paper d I proper graded
  refine ⟨m,md,dim,fun h => conclusion.1 (h ▸ dim),fun i j =>
    ⟨CompactCommutators.of_paper paper graded proper dim i j,fun hm => (conclusion.2 m hm dim i j).1,?_⟩⟩
  intro p hp
  rcases Nat.eq_zero_or_pos m with eq|pos
  · subst m
    letI := conclusion.1 dim
    exact finite_schatten _ (by simpa only [Nat.cast_zero] using hp)
  · exact (conclusion.2 m pos dim i j).2 p hp

#print axioms dimension_exists
#print axioms homogeneous
#print axioms compact
end ADMath.VerifiedAlgebraicQuotients
