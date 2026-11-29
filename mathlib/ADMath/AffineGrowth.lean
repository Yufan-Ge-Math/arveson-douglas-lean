import ADMath.PolynomialCutoffs
import ADMath.NormalizationDimension
import ADMath.Implications
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Cumulative Hilbert-function growth from an ordinary finite normalization.
The argument works for nonhomogeneous normalization coordinates. Multiplying by
one original coordinate increases the degrees of coefficient representatives
in a fixed module generating family by at most a fixed integer. -/
noncomputable section
open MvPolynomial
open ADMath.PolynomialCutoffs
namespace ADMath.AffineGrowth

variable {d s q : ℕ} {I : Ideal (Poly d)}
abbrev A (I : Ideal (Poly d)) := Poly d ⧸ I
private abbrev mk (I : Ideal (Poly d)) : Poly d →ₐ[ℂ] A I := Ideal.Quotient.mkₐ ℂ I

private def reconstruct (g : Poly s →ₐ[ℂ] A I) (w : Fin q → A I) (c : Fin q → Poly s) : A I :=
  ∑ j, g (c j) * w j

private theorem module_generators (g : Poly s →ₐ[ℂ] A I) (hg : g.IsIntegral) :
    ∃ (q : ℕ) (w : Fin q → A I), ∀ x : A I, ∃ c : Fin q → Poly s, reconstruct g w c = x := by
  classical
  letI : Algebra.FiniteType ℂ (Poly d) := Algebra.FiniteType.mvPolynomial ℂ (Fin d)
  letI : Algebra (Poly s) (A I) := g.toRingHom.toAlgebra
  letI : IsScalarTower ℂ (Poly s) (A I) := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  letI : Algebra.FiniteType (Poly s) (A I) := Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  letI : Algebra.IsIntegral (Poly s) (A I) := ⟨hg⟩
  letI : Module.Finite (Poly s) (A I) := Algebra.IsIntegral.finite
  obtain ⟨q,w,hw⟩ := Module.Finite.exists_fin (R := Poly s) (M := A I)
  refine ⟨q,w,fun x => ?_⟩
  have mem : x ∈ Submodule.span (Poly s) (Set.range w) := hw ▸ Submodule.mem_top
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Poly s)).mp mem
  refine ⟨c,?_⟩
  simpa only [reconstruct, Algebra.smul_def] using hc

private theorem matrix_step (g : Poly s →ₐ[ℂ] A I) (w : Fin q → A I)
    (T : Fin d → Fin q → Fin q → Poly s)
    (action : ∀ i j, reconstruct g w (T i j) = mk I (X i) * w j)
    (i : Fin d) (c : Fin q → Poly s) :
    reconstruct g w (fun l => ∑ j, c j * T i j l) = mk I (X i) * reconstruct g w c := by
  classical
  unfold reconstruct
  calc
    _ = ∑ l, ∑ j, g (c j) * (g (T i j l) * w l) := by
      simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]
    _ = ∑ j, g (c j) * reconstruct g w (T i j) := by
      rw [Finset.sum_comm]
      simp only [reconstruct, Finset.mul_sum]
    _ = _ := by simp only [action,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

private theorem monomial_lifts (g : Poly s →ₐ[ℂ] A I) (w : Fin q → A I)
    (c₀ : Fin q → Poly s) (hone : reconstruct g w c₀ = 1)
    (T : Fin d → Fin q → Fin q → Poly s)
    (action : ∀ i j, reconstruct g w (T i j) = mk I (X i) * w j)
    (D : ℕ) (h0 : ∀ j, (c₀ j).totalDegree ≤ D) (hT : ∀ i j l, (T i j l).totalDegree ≤ D)
    (a : Exponent d) : ∃ c : Fin q → Poly s,
      reconstruct g w c = mk I (monomial a 1) ∧ ∀ j, (c j).totalDegree ≤ D * (a.degree+1) := by
  classical
  induction h : a.degree using Nat.strong_induction_on generalizing a with
  | h k ih =>
    by_cases ha : a = 0
    · subst a
      simp at h
      subst k
      exact ⟨c₀, by simpa using hone, by simpa using h0⟩
    · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra! hall
        exact ha (Finsupp.ext fun i => hall i)
      let b := a - Finsupp.single i 1
      have hb : b + Finsupp.single i 1 = a := Finsupp.sub_add_single_one_cancel hi
      have hd : b.degree + 1 = a.degree := by simpa using congrArg Finsupp.degree hb
      obtain ⟨c,hc,hbound⟩ := ih b.degree (by omega) b rfl
      refine ⟨fun l => ∑ j, c j * T i j l, ?_, ?_⟩
      · rw [matrix_step g w T action i c,hc, ← hb, monomial_add_single, pow_one, map_mul, mul_comm]
      · intro l
        apply totalDegree_finsetSum_le
        intro j _
        exact (totalDegree_mul ..).trans ((Nat.add_le_add (hbound j) (hT i j l)).trans_eq (by rw [hd, h, Nat.mul_succ]))

private def boxVector (g : Poly s →ₐ[ℂ] A I) (w : Fin q → A I) (L : ℕ)
    (v : (Fin s → Fin (L+1)) × Fin q) : A I :=
  g (monomial (Finsupp.equivFunOnFinite.symm (fun i => (v.1 i : ℕ))) 1) * w v.2

private def boxSpace (g : Poly s →ₐ[ℂ] A I) (w : Fin q → A I) (L : ℕ) : Submodule ℂ (A I) :=
  Submodule.span ℂ (Set.range (boxVector g w L))

private theorem mem_box (g : Poly s →ₐ[ℂ] A I) (w : Fin q → A I) {L : ℕ}
    (c : Fin q → Poly s) (bound : ∀ j, (c j).totalDegree ≤ L) :
    reconstruct g w c ∈ boxSpace g w L := by
  classical
  apply Submodule.sum_mem
  intro j _
  have term (a : Exponent s) (ha : a ∈ (c j).support) :
      g (monomial a (coeff a (c j))) * w j ∈ boxSpace g w L := by
    have hdeg : a.degree ≤ L := (le_totalDegree ha).trans (bound j)
    let v : Fin s → Fin (L+1) := fun i => ⟨a i, Nat.lt_succ_of_le ((Finsupp.le_degree i a).trans hdeg)⟩
    have hrep : Finsupp.equivFunOnFinite.symm (fun i => (v i : ℕ)) = a := by ext i; rfl
    have hmem : g (monomial a 1) * w j ∈ boxSpace g w L := by
      apply Submodule.subset_span
      exact ⟨(v,j), by simp only [boxVector, hrep]⟩
    have heq : monomial a (coeff a (c j)) = coeff a (c j) • monomial a (1:ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [heq, map_smul, smul_mul_assoc]
    exact (boxSpace g w L).smul_mem _ hmem
  have heq := congrArg (fun p : Poly s => g p * w j) (support_sum_monomial_coeff (c j))
  dsimp only at heq
  rw [map_sum, Finset.sum_mul] at heq
  rw [← heq]
  exact (boxSpace g w L).sum_mem term

private theorem polynomial_mem_box (g : Poly s →ₐ[ℂ] A I) (w : Fin q → A I)
    (D : ℕ) (lift : ∀ a : Exponent d, ∃ c : Fin q → Poly s,
      reconstruct g w c = mk I (monomial a 1) ∧ ∀ j, (c j).totalDegree ≤ D*(a.degree+1))
    {N n : ℕ} (hn : n < N) (f : Poly d) (hf : f.IsHomogeneous n) :
    mk I f ∈ boxSpace g w (D*N) := by
  classical
  have term (a : Exponent d) (ha : a ∈ f.support) :
      mk I (monomial a (coeff a f)) ∈ boxSpace g w (D*N) := by
    have hdeg : a.degree = n := by simpa only [Finsupp.degree_eq_weight_one] using hf (mem_support_iff.mp ha)
    obtain ⟨c,hc,hb⟩ := lift a
    have hmem : mk I (monomial a 1) ∈ boxSpace g w (D*N) := by
      rw [← hc]
      exact mem_box g w c fun j => (hb j).trans (Nat.mul_le_mul_left D (by omega))
    have heq : monomial a (coeff a f) = coeff a f • monomial a (1:ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [heq,map_smul]
    exact (boxSpace g w _).smul_mem _ hmem
  have heq := congrArg (mk I) (support_sum_monomial_coeff f)
  rw [map_sum] at heq
  rw [← heq]
  exact (boxSpace g w _).sum_mem term

private def gather (I : Ideal (Poly d)) (N : ℕ) :
    ((n : Fin N) → Slice I n) →ₗ[ℂ] A I where
  toFun v := mk I (∑ n : Fin N, (v n).val)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [← Finset.smul_sum]

private theorem gather_injective (I : Ideal (Poly d)) (N : ℕ) : Function.Injective (gather I N) := by
  classical
  intro x y eq
  let sumPoly (v : (n : Fin N) → Slice I n) := ∑ n : Fin N, (v n).val
  have core (v : (n : Fin N) → Slice I n) : InQuotientCore I (sumPoly v) :=
    (Core I).sum_mem (fun n _ => (v n).property.1)
  have mem : sumPoly x - sumPoly y ∈ I := Ideal.Quotient.eq.mp eq
  have same := quotient_rep_unique (f := sumPoly x) (core x) (core y) (by simp) mem
  have recover (v : (n : Fin N) → Slice I n) (i : Fin N) :
      homogeneousComponent i.val (sumPoly v) = (v i).val := by
    simp only [sumPoly, map_sum]
    calc
      _ = ∑ n : Fin N, (if i = n then (v n).val else 0) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [homogeneousComponent_of_mem (v n).property.2]
        simp only [Fin.val_inj]
      _ = _ := by simp
  funext i
  apply Subtype.ext
  rw [← recover x i, same, recover]

/-- The dimension of all slices below N is bounded by the number of boxed
normalization monomials needed to contain their images in the affine algebra. -/
private theorem dimension_bound (g : Poly s →ₐ[ℂ] A I) (w : Fin q → A I) (D : ℕ)
    (lift : ∀ a : Exponent d, ∃ c : Fin q → Poly s,
      reconstruct g w c = mk I (monomial a 1) ∧ ∀ j, (c j).totalDegree ≤ D*(a.degree+1))
    (N : ℕ) : (∑ n ∈ Finset.range N, rank I n) ≤ (D*N+1)^s*q := by
  classical
  let L := D*N
  let W := boxSpace g w L
  letI : FiniteDimensional ℂ W := by
    unfold W boxSpace
    exact Module.Finite.span_of_finite _ (Set.finite_range _)
  letI (i : Fin N) : Module.Finite ℂ (Slice I i.val) := finiteSlice I i.val
  let f := (gather I N).codRestrict W (by
    intro v
    change mk I (∑ n : Fin N, (v n).val) ∈ W
    rw [map_sum]
    exact W.sum_mem fun n _ => polynomial_mem_box g w D lift n.isLt _ (v n).property.2)
  have inj : Function.Injective f := fun x y h => gather_injective I N (congrArg Subtype.val h)
  have spanbound := finrank_range_le_card (R := ℂ) (boxVector g w L)
  calc
    (∑ n ∈ Finset.range N, rank I n) = Module.finrank ℂ ((i : Fin N) → Slice I i.val) := by
      rw [Module.finrank_pi_fintype, ← Fin.sum_univ_eq_sum_range]
    _ ≤ Module.finrank ℂ W := LinearMap.finrank_le_finrank_of_injective inj
    _ ≤ Fintype.card ((Fin s → Fin (L+1)) × Fin q) := spanbound
    _ = _ := by simp [L]

/-- Noether normalization supplies finite module generators. Writing
multiplication by each xᵢ on them yields a bounded-degree polynomial matrix.
Consequently the cumulative dimensions grow at most at the Krull exponent. -/
theorem cumulative_hilbert_growth {m : ℕ} (proper : I ≠ ⊤) (dimI : HasDimension I m) :
    ∃ A₀ : ℕ, 0 < A₀ ∧ ∀ N : ℕ, 0 < N →
      (∑ n ∈ Finset.range N, rank I n) ≤ A₀*N^m := by
  classical
  letI : Nontrivial (A I) := Ideal.Quotient.nontrivial proper
  letI : Algebra.FiniteType ℂ (Poly d) := Algebra.FiniteType.mvPolynomial ℂ (Fin d)
  obtain ⟨s,g,inj,hg⟩ := exists_integral_inj_algHom_of_fg ℂ (A I)
  have sm := NormalizationDimension.s_le_dimension g inj hg dimI
  obtain ⟨q,w,span⟩ := module_generators g hg
  obtain ⟨c₀,hone⟩ := span 1
  choose T act using (fun i : Fin d => fun j : Fin q => span (mk I (X i) * w j))
  let d₀ := Finset.univ.sup (fun j : Fin q => (c₀ j).totalDegree)
  let d₁ := Finset.univ.sup (fun u : Fin d × Fin q × Fin q => (T u.1 u.2.1 u.2.2).totalDegree)
  let D := d₀+d₁
  have h0 (j : Fin q) : (c₀ j).totalDegree ≤ D :=
    (Finset.le_sup (f := fun k => (c₀ k).totalDegree) (Finset.mem_univ j)).trans (Nat.le_add_right _ _)
  have hT (i : Fin d) (j l : Fin q) : (T i j l).totalDegree ≤ D :=
    (Finset.le_sup (f := fun u : Fin d × Fin q × Fin q => (T u.1 u.2.1 u.2.2).totalDegree)
      (Finset.mem_univ (i,j,l))).trans (Nat.le_add_left _ _)
  let A₀ := (D+1)^s*q
  refine ⟨A₀+1, by omega, ?_⟩
  intro N hN
  have hp : D*N+1 ≤ (D+1)*N := by rw [Nat.add_mul D 1 N, one_mul]; omega
  calc
    _ ≤ (D*N+1)^s*q := dimension_bound g w D (monomial_lifts g w c₀ hone T act D h0 hT) N
    _ ≤ ((D+1)*N)^s*q := Nat.mul_le_mul_right q (Nat.pow_le_pow_left hp _)
    _ = A₀*N^s := by dsimp [A₀]; rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right hN sm)

/-- For each ideal and each family representing its compressed coordinates,
the projected Fischer gradient suffices for the sharp Krull-dimension endpoint. -/
theorem weakEndpoint_of_ideal_gradient {m : ℕ} (hm : 0 < m) (proper : I ≠ ⊤)
    (graded : GradedIdeal I) (dimI : HasDimension I m) {R : Fin d → Poly d → Poly d}
    (hR : RepresentsCompression I R) (grad : GradientEstimate I) : WeakEndpoint m I R := by
  obtain ⟨A₀,hA,rk⟩ := cumulative_hilbert_growth proper dimI
  obtain ⟨B,hB,cut⟩ := cutoffs_of_gradient graded hR grad
  apply weakEndpoint_of_cutoffs hm
  intro i j
  refine ⟨A₀,B,B,hA,hB,hB,by simpa using cut 0 i j,?_⟩
  intro N hN
  exact ⟨_,rk N hN,(cut N i j).largerError (div_le_div_of_nonneg_left hB (by exact_mod_cast hN) (by linarith))⟩

/-- On the concrete polynomial core, the uniform projected Fischer gradient
alone implies the general weak endpoint including its Krull-dimension exponent. -/
theorem endpoint_of_gradient (grad : UniversalGradient) : UniversalEndpoint := by
  intro d m I hm proper graded dimI
  obtain ⟨R,hR⟩ := exists_compression graded
  exact ⟨R,hR,weakEndpoint_of_ideal_gradient hm proper graded dimI hR (grad d I proper graded)⟩

/-- Unconditional positive-dimensional monomial case, for the explicit
compressed coordinate family and for every real p above the Krull dimension. -/
theorem monomial_weak_and_strong {m : ℕ} (G : Finset (Exponent d)) (hm : 0 < m)
    (proper : MonomialIdeals.ideal G ≠ ⊤) (dimI : HasDimension (MonomialIdeals.ideal G) m) :
    let I := MonomialIdeals.ideal G
    let R := fun i (f : Poly d) => X i * f - MonomialIdeals.retained G (X i * f)
    WeakEndpoint m I R ∧ ∀ p : ℝ, (m:ℝ) < p → StrongSchatten p I R := by
  have hw := weakEndpoint_of_ideal_gradient hm proper (MonomialIdeals.graded G) dimI
    (MonomialIdeals.represents_compression G) (MonomialIdeals.gradientEstimate G)
  exact ⟨hw, fun _ hp => strongSchatten_of_weakEndpoint hm hw hp⟩

theorem conjecture_of_gradient (grad : UniversalGradient) : HomogeneousArvesonDouglas :=
  conjecture_of_endpoint (endpoint_of_gradient grad)

#print axioms cumulative_hilbert_growth
#print axioms weakEndpoint_of_ideal_gradient
#print axioms monomial_weak_and_strong
#print axioms endpoint_of_gradient
#print axioms conjecture_of_gradient

end ADMath.AffineGrowth
