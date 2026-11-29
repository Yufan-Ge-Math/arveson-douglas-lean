import ADMath.Statement
import Mathlib.Analysis.InnerProductSpace.Projection

/-! Orthogonality of finite polynomial representatives in the given DA pairing. -/

noncomputable section
open scoped BigOperators
open MvPolynomial

namespace ADMath

theorem daWeight_pos {d : ℕ} (a : Exponent d) : 0 < daWeight a := by
  have hmf : 0 < multiFactorial a := Finset.prod_pos fun i _ => Nat.factorial_pos _
  exact div_pos (by exact_mod_cast hmf) (by exact_mod_cast Nat.factorial_pos _)

private theorem pair_on {d : ℕ} (f g : Poly d) (s : Finset (Exponent d))
    (hs : f.support ⊆ s) :
    daPair f g = ∑ a ∈ s, coeff a f * star (coeff a g) * (daWeight a : ℂ) := by
  classical
  apply Finset.sum_subset hs
  intro a _ ha
  simp [not_mem_support_iff.mp ha]

theorem daPair_self {d : ℕ} (f : Poly d) :
    daPair f f = ((∑ a ∈ f.support, Complex.normSq (coeff a f) * daWeight a : ℝ) : ℂ) := by
  simp [daPair, Complex.star_def, Complex.mul_conj, Complex.ofReal_sum, Complex.ofReal_mul]

theorem daPair_self_eq_zero_iff {d : ℕ} (f : Poly d) : daPair f f = 0 ↔ f = 0 := by
  classical
  constructor
  · intro hf
    rw [daPair_self, Complex.ofReal_eq_zero] at hf
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a (_ : a ∈ f.support) => mul_nonneg (Complex.normSq_nonneg (coeff a f))
        (daWeight_pos a).le)).mp hf
    ext a
    by_cases ha : a ∈ f.support
    · have hz := (mul_eq_zero.mp (hterms a ha)).resolve_right (daWeight_pos a).ne'
      simpa using Complex.normSq_eq_zero.mp hz
    · simpa using not_mem_support_iff.mp ha
  · rintro rfl
    simp [daPair]

theorem daPair_sub_left {d : ℕ} (f g h : Poly d) :
    daPair (f-g) h = daPair f h - daPair g h := by
  classical
  let s := (f-g).support ∪ (f.support ∪ g.support)
  rw [pair_on (f-g) h s (by intro a ha; simp [s, ha]),
      pair_on f h s (by intro a ha; simp [s, ha]),
      pair_on g h s (by intro a ha; simp [s, ha]), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [coeff_sub, sub_mul]

/-- A coset contains at most one polynomial orthogonal to the ideal. -/
theorem quotient_rep_unique {d : ℕ} {I : Ideal (Poly d)} {u v f : Poly d}
    (hu : InQuotientCore I u) (hv : InQuotientCore I v)
    (hfu : f-u ∈ I) (hfv : f-v ∈ I) : u = v := by
  have huv : u-v ∈ I := by
    have h := I.sub_mem hfv hfu
    convert h using 1
    abel
  apply sub_eq_zero.mp
  apply (daPair_self_eq_zero_iff _).mp
  rw [daPair_sub_left, hu _ huv, hv _ huv, sub_zero]

theorem compression_unique_on_core {d : ℕ} {I : Ideal (Poly d)}
    {R T : Fin d → Poly d → Poly d}
    (hR : RepresentsCompression I R) (hT : RepresentsCompression I T)
    (i : Fin d) (f : Poly d) (hf : InQuotientCore I f) : R i f = T i f := by
  exact quotient_rep_unique (hR i f hf).1 (hT i f hf).1 (hR i f hf).2 (hT i f hf).2

/-- Homogeneous degree extraction is self-adjoint in the polynomial DA pairing. -/
theorem daPair_component {d : ℕ} (n : ℕ) (f g : Poly d) :
    daPair (homogeneousComponent n f) g = daPair f (homogeneousComponent n g) := by
  classical
  have hsub : (homogeneousComponent n f).support ⊆ f.support := by
    intro a ha
    rw [mem_support_iff, coeff_homogeneousComponent] at ha
    split at ha
    · exact mem_support_iff.mpr ha
    · contradiction
  rw [pair_on _ g f.support hsub]
  unfold daPair
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a.degree = n <;> simp [coeff_homogeneousComponent, ha]

theorem quotientCore_component {d : ℕ} {I : Ideal (Poly d)} (hI : GradedIdeal I)
    {f : Poly d} (hf : InQuotientCore I f) (n : ℕ) :
    InQuotientCore I (homogeneousComponent n f) := by
  intro g hg
  rw [daPair_component]
  exact hf _ (hI g hg n)

/-- Every polynomial in the quotient core is a finite sum of homogeneous
quotient-core polynomials in the original polynomial ring. -/
theorem quotientCore_degree_decomposition {d : ℕ} {I : Ideal (Poly d)}
    (hI : GradedIdeal I) {f : Poly d} (hf : InQuotientCore I f) :
    ∃ v : ℕ → Poly d, (∀ n, (v n).IsHomogeneous n ∧ InQuotientCore I (v n)) ∧
      (∑ n ∈ Finset.range (f.totalDegree + 1), v n) = f :=
  ⟨fun n => homogeneousComponent n f,
    fun n => ⟨homogeneousComponent_isHomogeneous n f, quotientCore_component hI hf n⟩,
    sum_homogeneousComponent f⟩

#print axioms daPair_self_eq_zero_iff
#print axioms compression_unique_on_core
#print axioms quotientCore_degree_decomposition

/-- The polynomial DA Hilbert-space conventions as an inner product
core. Mathlib takes its inner product linear in the second slot. -/
def polyDAInner (d : ℕ) : InnerProductSpace.Core ℂ (Poly d) where
  inner f g := daPair g f
  conj_inner_symm f g := by
    classical
    let s := f.support ∪ g.support
    change (starRingEnd ℂ) (daPair f g) = daPair g f
    rw [pair_on f g s (by intro a ha; simp [s, ha]),
        pair_on g f s (by intro a ha; simp [s, ha]), map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul, map_mul]
    change star (coeff a f) * star (star (coeff a g)) * star (↑(daWeight a) : ℂ) =
      coeff a g * star (coeff a f) * (daWeight a : ℂ)
    have hreal : star (↑(daWeight a) : ℂ) = (daWeight a : ℂ) := Complex.conj_ofReal _
    rw [star_star, hreal]
    ac_rfl
  re_inner_nonneg f := by
    change 0 ≤ (daPair f f).re
    rw [daPair_self, Complex.ofReal_re]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (Complex.normSq_nonneg _) (daWeight_pos a).le)
  definite f := (daPair_self_eq_zero_iff f).mp
  add_left f g h := by
    simp [daPair, coeff_add, star_add, mul_add, add_mul, Finset.sum_add_distrib]
  smul_left f g r := by
    change daPair g (r • f) = (starRingEnd ℂ) r * daPair g f
    simp [daPair, coeff_smul, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

private def homogeneousIdealSlice {d : ℕ} (I : Ideal (Poly d)) (n : ℕ) :
    Submodule ℂ (Poly d) :=
  I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin d) ℂ n

private theorem finite_ideal_slice {d : ℕ} (I : Ideal (Poly d)) (n : ℕ) :
    FiniteDimensional ℂ (homogeneousIdealSlice I n) := by
  classical
  let B := {a : Exponent d | a.degree ≤ n}
  letI : Fintype B := (Finsupp.finite_of_degree_le (σ := Fin d) n).fintype
  let e : homogeneousIdealSlice I n →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun x a => coeff a.val (x.val : Poly d)
      map_add' := by intro x y; funext a; simp
      map_smul' := by intro r x; funext a; simp }
  apply FiniteDimensional.of_injective e
  intro x y he
  apply Subtype.ext
  ext a
  by_cases ha : a ∈ B
  · exact congrFun he ⟨a, ha⟩
  · have hzero (v : homogeneousIdealSlice I n) : coeff a (v.val : Poly d) = 0 := by
      by_contra h
      have hv : v.val.IsHomogeneous n := v.property.2
      apply ha
      change a.degree ≤ n
      rw [Finsupp.degree_eq_weight_one]
      exact (hv h).le
    rw [hzero x, hzero y]

theorem homogeneous_core_representative {d : ℕ} {I : Ideal (Poly d)} (hI : GradedIdeal I)
    {n : ℕ} {f : Poly d} (hf : f.IsHomogeneous n) :
    ∃ q : Poly d, q.IsHomogeneous n ∧ InQuotientCore I q ∧ f-q ∈ I := by
  classical
  letI : InnerProductSpace.Core ℂ (Poly d) := polyDAInner d
  letI : NormedAddCommGroup (Poly d) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ (Poly d) := InnerProductSpace.ofCore (polyDAInner d)
  let K := homogeneousIdealSlice I n
  letI : FiniteDimensional ℂ K := finite_ideal_slice I n
  letI : CompleteSpace K := FiniteDimensional.complete ℂ K
  let v := K.orthogonalProjection f
  have hvI : (v : Poly d) ∈ I := v.property.1
  have hvn : (v : Poly d).IsHomogeneous n := v.property.2
  have hqn : (f-(v : Poly d)).IsHomogeneous n :=
    (homogeneousSubmodule (Fin d) ℂ n).sub_mem hf hvn
  refine ⟨f-(v : Poly d), hqn, ?_, by simpa using hvI⟩
  intro g hg
  have hself : homogeneousComponent n (f-(v : Poly d)) = f-(v : Poly d) := by
    simpa using homogeneousComponent_of_mem (m := n) hqn
  have hdeg : daPair (f-(v : Poly d)) g =
      daPair (f-(v : Poly d)) (homogeneousComponent n g) := by
    simpa only [hself] using daPair_component n (f-(v : Poly d)) g
  rw [hdeg]
  have hmem : homogeneousComponent n g ∈ K :=
    ⟨hI g hg n, homogeneousComponent_mem n g⟩
  exact (K.sub_orthogonalProjection_mem_orthogonal f) _ hmem

#print axioms homogeneous_core_representative

theorem daPair_add_left {d : ℕ} (f g h : Poly d) :
    daPair (f+g) h = daPair f h + daPair g h := by
  have heq := daPair_sub_left (f+g) g h
  rw [add_sub_cancel_right] at heq
  exact (eq_sub_iff_add_eq.mp heq).symm

private theorem pair_sum_left {α : Type*} {d : ℕ} (s : Finset α)
    (v : α → Poly d) (g : Poly d) :
    daPair (∑ i ∈ s, v i) g = ∑ i ∈ s, daPair (v i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [daPair]
  | insert a s ha ih => simp [ha, daPair_add_left, ih]

/-- Every polynomial coset has a unique representative in the quotient core.
The construction projects each homogeneous component onto the complement
of the finite-dimensional degree slice of the ideal and sums the results. -/
theorem polynomial_core_representative {d : ℕ} {I : Ideal (Poly d)}
    (hI : GradedIdeal I) (f : Poly d) :
    ∃! q : Poly d, InQuotientCore I q ∧ f-q ∈ I := by
  classical
  choose q hq using (fun n : ℕ =>
    homogeneous_core_representative hI (homogeneousComponent_isHomogeneous n f))
  let s := Finset.range (f.totalDegree + 1)
  let Q := ∑ n ∈ s, q n
  have hcore : InQuotientCore I Q := by
    intro g hg
    rw [show Q = ∑ n ∈ s, q n from rfl, pair_sum_left]
    exact Finset.sum_eq_zero fun n _ => (hq n).2.1 g hg
  have hmem : f-Q ∈ I := by
    have h : (∑ n ∈ s, (homogeneousComponent n f - q n)) ∈ I :=
      I.sum_mem (fun n _ => (hq n).2.2)
    rw [Finset.sum_sub_distrib, show (∑ n ∈ s, homogeneousComponent n f) = f
      from sum_homogeneousComponent f] at h
    exact h
  exact ⟨Q, ⟨hcore, hmem⟩, fun _ h => quotient_rep_unique h.1 hcore h.2 hmem⟩

/-- Existence of the polynomial compression family in the concrete statement. -/
theorem exists_compression {d : ℕ} {I : Ideal (Poly d)} (hI : GradedIdeal I) :
    ∃ R : Fin d → Poly d → Poly d, RepresentsCompression I R := by
  classical
  choose q hq using (fun f : Poly d => (polynomial_core_representative hI f).exists)
  exact ⟨fun i f => q (MvPolynomial.X i * f), fun i f _ => hq (MvPolynomial.X i * f)⟩

#print axioms polynomial_core_representative
#print axioms exists_compression

end ADMath
