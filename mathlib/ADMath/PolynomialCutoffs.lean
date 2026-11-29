import ADMath.PolynomialBlocks
import ADMath.ZeroDimension
import ADMath.Truncation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Finite-rank cutoffs for actual polynomial quotient operators. -/
noncomputable section
open scoped BigOperators
open MvPolynomial ADMath.PolynomialBlocks
namespace ADMath.PolynomialCutoffs

variable {d : ℕ} {I : Ideal (Poly d)}
abbrev Core (I : Ideal (Poly d)) := polynomialQuotientCore I
abbrev Slice (I : Ideal (Poly d)) (n : ℕ) :=
  polynomialQuotientCore I ⊓ homogeneousSubmodule (Fin d) ℂ n
abbrev rank (I : Ideal (Poly d)) (n : ℕ) := Module.finrank ℂ (Slice I n)

theorem finiteSlice (I : Ideal (Poly d)) (n : ℕ) : FiniteDimensional ℂ (Slice I n) := by
  classical
  let B := {a : Exponent d | a.degree ≤ n}
  letI : Fintype B := (Finsupp.finite_of_degree_le (σ := Fin d) n).fintype
  let e : Slice I n →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun f a => coeff a.val f.val
      map_add' := by intro f g; funext a; simp
      map_smul' := by intro c f; funext a; simp }
  apply FiniteDimensional.of_injective e
  intro x y he
  apply Subtype.ext
  ext a
  by_cases ha : a ∈ B
  · exact congrFun he ⟨a,ha⟩
  · have hz (z : Slice I n) : coeff a z.val = 0 := by
      by_contra h
      apply ha
      have hn : z.val.IsHomogeneous n := z.property.2
      change a.degree ≤ n
      rw [Finsupp.degree_eq_weight_one]
      exact (hn h).le
    rw [hz x, hz y]

private theorem back_add (i : Fin d) (f g : Poly d) :
    backward i (f+g) = backward i f + backward i g := by
  ext a
  simp only [backward_coeff, coeff_add, add_mul]

private theorem back_smul (i : Fin d) (c : ℂ) (f : Poly d) :
    backward i (c • f) = c • backward i f := by
  ext a
  simp only [backward_coeff, coeff_smul, smul_eq_mul, mul_assoc]

private def backMap (I : Ideal (Poly d)) (i : Fin d) : Core I →ₗ[ℂ] Core I where
  toFun f := ⟨backward i f.val, backward_mem_core f.property i⟩
  map_add' _ _ := Subtype.ext (back_add ..)
  map_smul' _ _ := Subtype.ext (back_smul ..)

private def compMap {R : Fin d → Poly d → Poly d} (hR : RepresentsCompression I R)
    (i : Fin d) : Core I →ₗ[ℂ] Core I where
  toFun f := ⟨R i f.val, (hR i f.val f.property).1⟩
  map_add' f g := by
    apply Subtype.ext
    apply quotient_rep_unique (f := X i * (f.val+g.val)) (hR i _ (Core I |>.add_mem f.property g.property)).1
      ((Core I).add_mem (hR i _ f.property).1 (hR i _ g.property).1)
      (hR i _ ((Core I).add_mem f.property g.property)).2
    change X i * (f.val+g.val) - (R i f.val + R i g.val) ∈ I
    rw [mul_add, add_sub_add_comm]
    exact I.add_mem (hR i _ f.property).2 (hR i _ g.property).2
  map_smul' c f := by
    apply Subtype.ext
    apply quotient_rep_unique (f := X i * (c • f.val))
      (hR i _ ((Core I).smul_mem c f.property)).1 ((Core I).smul_mem c (hR i _ f.property).1)
      (hR i _ ((Core I).smul_mem c f.property)).2
    change X i * (c • f.val) - c • R i f.val ∈ I
    rw [mul_smul_comm, ← smul_sub]
    exact (I.restrictScalars ℂ).smul_mem c (hR i _ f.property).2

def commMap {R : Fin d → Poly d → Poly d} (hR : RepresentsCompression I R)
    (i j : Fin d) : Core I →ₗ[ℂ] Core I :=
  (compMap hR i).comp (backMap I j) - (backMap I j).comp (compMap hR i)

theorem form_eq {R : Fin d → Poly d → Poly d} (hR : RepresentsCompression I R)
    (i j : Fin d) (f g : Core I) :
    commutatorForm R i j f.val g.val = daPair (commMap hR i j f).val g.val :=
  commutatorForm_is_commutator hR i j f.property g.property

private theorem comp_homogeneous {R : Fin d → Poly d → Poly d} (hI : GradedIdeal I)
    (hR : RepresentsCompression I R) (i : Fin d) {n : ℕ} {f : Poly d}
    (hf : InQuotientCore I f) (hn : f.IsHomogeneous n) : (R i f).IsHomogeneous (n+1) := by
  have hx : (X i * f).IsHomogeneous (n+1) :=
    Nat.add_comm 1 n ▸ (isHomogeneous_X (R := ℂ) i).mul hn
  obtain ⟨q, hq, hqc, hqI⟩ := homogeneous_core_representative hI hx
  rw [quotient_rep_unique (hR i f hf).1 hqc (hR i f hf).2 hqI]
  exact hq

private theorem back_degree {f : Poly d} {n : ℕ} (hf : f.IsHomogeneous n) (i : Fin d)
    {a : Exponent d} (ha : coeff a (backward i f) ≠ 0) : a.degree+1 = n := by
  have hc : coeff (Finsupp.single i 1 + a) f ≠ 0 := by
    intro h
    apply ha
    simp [backward_coeff, h]
  have hn : (Finsupp.single i 1 + a).degree = n := by simpa only [Finsupp.degree_eq_weight_one] using hf hc
  simpa only [Finsupp.degree_add, Finsupp.degree_single, add_comm 1] using hn

private theorem back_homogeneous {f : Poly d} {n : ℕ} (hf : f.IsHomogeneous (n+1))
    (i : Fin d) : (backward i f).IsHomogeneous n := by
  intro a ha
  simpa only [Finsupp.degree_eq_weight_one] using Nat.add_right_cancel (back_degree hf i ha)

theorem comm_preserves_degree {R : Fin d → Poly d → Poly d} (hI : GradedIdeal I)
    (hR : RepresentsCompression I R) (i j : Fin d) (n : ℕ) (f : Core I)
    (hn : f.val.IsHomogeneous n) : ((commMap hR i j f).val).IsHomogeneous n := by
  change (R i (backward j f.val) - backward j (R i f.val)).IsHomogeneous n
  apply IsHomogeneous.sub _ (back_homogeneous (comp_homogeneous hI hR i f.property hn) j)
  cases n with
  | zero =>
    have hzero : backward j f.val = 0 := by
      ext a
      by_contra h
      have := back_degree hn j (a := a) (by simpa using h)
      omega
    have hz : R i 0 = 0 := congrArg Subtype.val ((compMap hR i).map_zero)
    rw [hzero, hz]
    exact isHomogeneous_zero _ _ _
  | succ n => exact comp_homogeneous hI hR i (backward_mem_core f.property j) (back_homogeneous hn j)

private def component (hI : GradedIdeal I) (n : ℕ) (f : Core I) : Core I :=
  ⟨homogeneousComponent n f.val, quotientCore_component hI f.property n⟩

private theorem component_mem (hI : GradedIdeal I) (n : ℕ) (f : Core I) :
    (component hI n f).val.IsHomogeneous n := homogeneousComponent_isHomogeneous _ _

private theorem sum_component (hI : GradedIdeal I) {N : ℕ} (f : Core I) (h : f.val.totalDegree < N) :
    ∑ n ∈ Finset.range N, component hI n f = f := by
  apply Subtype.ext
  change ((∑ n ∈ Finset.range N, component hI n f : Core I) : Poly d) = _
  simp only [Submodule.coe_sum]
  calc
    _ = ∑ n ∈ Finset.range (f.val.totalDegree+1), homogeneousComponent n f.val := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro n _ hn
      exact homogeneousComponent_eq_zero _ _ (by simpa using hn)
    _ = _ := sum_homogeneousComponent _

private theorem pair_sum {α : Type*} (s : Finset α) (v : α → Core I) (g : Poly d) :
    daPair ((∑ i ∈ s, v i : Core I) : Poly d) g = ∑ i ∈ s, daPair (v i).val g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [daPair]
  | insert i s hi hs => simp only [Finset.sum_insert hi, Submodule.coe_add, daPair_add_left, hs]

private theorem restrict_pair {n : ℕ} {x : Poly d} (h : x.IsHomogeneous n) (g : Poly d) :
    daPair x g = daPair x (homogeneousComponent n g) := by
  have hself : homogeneousComponent n x = x := by simpa using homogeneousComponent_of_mem (m := n) h
  simpa only [hself] using daPair_component n x g

private theorem parseval (hI : GradedIdeal I) {N : ℕ} (f : Core I) (h : f.val.totalDegree < N) :
    ∑ n ∈ Finset.range N, daNorm ((component hI n f).val)^2 = daNorm f.val^2 := by
  have square (x : Poly d) : daPair x x = (daNorm x ^ 2 : ℝ) := by rw [daPair_self, daNorm_sq]
  have hh : daPair f.val f.val =
      ∑ n ∈ Finset.range N, daPair (component hI n f).val (component hI n f).val := by
    calc
      _ = daPair ((∑ n ∈ Finset.range N, component hI n f : Core I) : Poly d) f.val := by rw [sum_component hI f h]
      _ = _ := (pair_sum _ _ _).trans <| Finset.sum_congr rfl fun n _ =>
        restrict_pair (component_mem hI n f) f.val
  simp only [square, ← Complex.ofReal_sum] at hh
  exact Complex.ofReal_injective hh.symm

private theorem basis_representation (hI : GradedIdeal I) (n : ℕ) :
    ∃ e : Fin (rank I n) → Core I, ∀ f : Core I,
      ∑ l, daPair f.val (e l).val • e l = component hI n f := by
  classical
  letI : InnerProductSpace.Core ℂ (Poly d) := polyDAInner d
  letI : NormedAddCommGroup (Poly d) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ (Poly d) := InnerProductSpace.ofCore (polyDAInner d)
  letI : FiniteDimensional ℂ (Slice I n) := finiteSlice I n
  let b := stdOrthonormalBasis ℂ (Slice I n)
  let incl := Submodule.inclusion (show Slice I n ≤ Core I from inf_le_left)
  refine ⟨fun l => incl (b l), ?_⟩
  intro f
  let z : Slice I n := ⟨(component hI n f).val, (component hI n f).property, component_mem hI n f⟩
  have co (l : Fin (rank I n)) : daPair f.val (incl (b l)).val = inner (𝕜 := ℂ) (b l) z := by
    change daPair f.val (b l).val = daPair (homogeneousComponent n f.val) (b l).val
    rw [daPair_component]
    have hn : (b l).val.IsHomogeneous n := (b l).property.2
    rw [homogeneousComponent_of_mem (m := n) hn, if_pos rfl]
  simp_rw [co, ← map_smul, ← map_sum]
  rw [b.sum_repr' z]
  rfl

private def diagonal {R : Fin d → Poly d → Poly d} (hI : GradedIdeal I)
    (hR : RepresentsCompression I R) (i j : Fin d) (f g : Core I) (n : ℕ) : ℂ :=
  daPair (commMap hR i j (component hI n f)).val g.val

private theorem diagonal_eq {R : Fin d → Poly d → Poly d} (hI : GradedIdeal I)
    (hR : RepresentsCompression I R) (i j : Fin d) (f g : Core I) (n : ℕ) :
    diagonal hI hR i j f g n =
      commutatorForm R i j (component hI n f).val (component hI n g).val := by
  rw [form_eq hR i j (component hI n f) (component hI n g)]
  exact restrict_pair (comm_preserves_degree hI hR i j n _ (component_mem hI n f)) _

private theorem form_sum {R : Fin d → Poly d → Poly d} (hI : GradedIdeal I)
    (hR : RepresentsCompression I R) (i j : Fin d) (f g : Core I) {M : ℕ}
    (h : f.val.totalDegree < M) :
    commutatorForm R i j f.val g.val = ∑ n ∈ Finset.range M, diagonal hI hR i j f g n := by
  rw [form_eq hR i j f g]
  calc
    _ = daPair (commMap hR i j (∑ n ∈ Finset.range M, component hI n f)).val g.val := by rw [sum_component hI f h]
    _ = _ := by rw [map_sum]; exact pair_sum _ _ _

private theorem rank_factorization {R : Fin d → Poly d → Poly d}
    (hI : GradedIdeal I) (hR : RepresentsCompression I R) (i j : Fin d) (N : ℕ) :
    ∃ u v : Fin (∑ n ∈ Finset.range N, rank I n) → Core I, ∀ f g : Core I,
      ∑ l, daPair f.val (v l).val * daPair (u l).val g.val =
        ∑ n ∈ Finset.range N, diagonal hI hR i j f g n := by
  classical
  choose e he using basis_representation hI
  let E : ((n : Fin N) × Fin (rank I n)) ≃ Fin (∑ n ∈ Finset.range N, rank I n) :=
    finSigmaFinEquiv.trans (finCongr (Fin.sum_univ_eq_sum_range _ _))
  let v := fun l => e ((E.symm l).1 : ℕ) (E.symm l).2
  refine ⟨fun l => commMap hR i j (v l), v, ?_⟩
  intro f g
  have sums (n : ℕ) : (∑ l, daPair f.val (e n l).val * daPair (commMap hR i j (e n l)).val g.val)
      = diagonal hI hR i j f g n := by
    unfold diagonal
    rw [← he n f, map_sum, pair_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_smul, Submodule.coe_smul_of_tower, pair_smul_left]
  calc
    _ = ∑ a : ((n : Fin N) × Fin (rank I n)), daPair f.val (e a.1 a.2).val *
          daPair (commMap hR i j (e a.1 a.2)).val g.val := by
      rw [← E.sum_comp]
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [v]
      rw [E.symm_apply_apply]
    _ = ∑ n : Fin N, diagonal hI hR i j f g n := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun n _ => sums n.val
    _ = _ := Fin.sum_univ_eq_sum_range _ _

private theorem cauchy_components (hI : GradedIdeal I) {M : ℕ} (f g : Core I)
    (hf : f.val.totalDegree < M) (hg : g.val.totalDegree < M) (s : Finset ℕ)
    (hs : s ⊆ Finset.range M) :
    (∑ n ∈ s, daNorm (component hI n f).val * daNorm (component hI n g).val)
      ≤ daNorm f.val * daNorm g.val := by
  have sum_bound (x : Core I) (hx : x.val.totalDegree < M) :
      (∑ n ∈ s, daNorm (component hI n x).val^2) ≤ daNorm x.val^2 := by
    rw [← parseval hI x hx]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
  apply (sq_le_sq₀ (Finset.sum_nonneg fun n _ =>
    mul_nonneg (daNorm_nonneg _) (daNorm_nonneg _)) (mul_nonneg (daNorm_nonneg _) (daNorm_nonneg _))).mp
  rw [mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans
    (mul_le_mul (sum_bound f hf) (sum_bound g hg) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

/-- Each N produces an approximant of rank at most the actual sum of the
dimensions of the quotient slices below N. Every test polynomial is allowed,
and every rank-one witness belongs to the concrete polynomial quotient core. -/
theorem cutoffs_of_gradient (hI : GradedIdeal I) {R : Fin d → Poly d → Poly d}
    (hR : RepresentsCompression I R) (grad : GradientEstimate I) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (i j : Fin d),
      HasApprox I R i j (∑ n ∈ Finset.range N, rank I n) (B/((N:ℝ)+1)) := by
  classical
  obtain ⟨B,hB,bound⟩ := homogeneous_commutator_bound hI hR grad
  refine ⟨B,hB,?_⟩
  intro N i j
  obtain ⟨u,v,huv⟩ := rank_factorization hI hR i j N
  refine ⟨fun l => (u l).val, fun l => (v l).val, fun l => ⟨(u l).property,(v l).property⟩, ?_⟩
  intro x y hx hy
  let f : Core I := ⟨x,hx⟩
  let g : Core I := ⟨y,hy⟩
  let M := max N (max (x.totalDegree+1) (y.totalDegree+1))
  have nx : x.totalDegree < M := by dsimp [M]; omega
  have ny : y.totalDegree < M := by dsimp [M]; omega
  have nm : N ≤ M := le_max_left _ _
  let s := Finset.range M \ Finset.range N
  have sm : s ⊆ Finset.range M := Finset.sdiff_subset
  let a := diagonal hI hR i j f g
  have err : commutatorForm R i j x y -
      ∑ l, daPair x (v l).val * daPair (u l).val y = ∑ n ∈ s, a n := by
    rw [huv f g, form_sum hI hR i j f g nx]
    exact (eq_sub_of_add_eq (Finset.sum_sdiff (Finset.range_mono nm))).symm
  rw [err]
  have each (n : ℕ) (hn : n ∈ s) : ‖a n‖ ≤ B/((N:ℝ)+1) *
      (daNorm (component hI n f).val * daNorm (component hI n g).val) := by
    have nge : N ≤ n := Nat.le_of_not_lt fun h => (Finset.mem_sdiff.mp hn).2 (Finset.mem_range.mpr h)
    have hfac : B/((n:ℝ)+1) ≤ B/((N:ℝ)+1) :=
      div_le_div_of_nonneg_left hB (by positivity) (by exact_mod_cast Nat.succ_le_succ nge)
    change ‖diagonal hI hR i j f g n‖ ≤ _
    rw [diagonal_eq]
    apply (bound n i j _ _ (component_mem hI n f) (component_mem hI n g)
      (component hI n f).property (component hI n g).property).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hfac (mul_nonneg (daNorm_nonneg _) (daNorm_nonneg _))
  calc
    _ ≤ ∑ n ∈ s, ‖a n‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum each
    _ = B/((N:ℝ)+1) * ∑ n ∈ s, (daNorm (component hI n f).val * daNorm (component hI n g).val) := by rw [Finset.mul_sum]
    _ ≤ B/((N:ℝ)+1) * (daNorm f.val * daNorm g.val) := mul_le_mul_of_nonneg_left
      (cauchy_components hI f g nx ny s sm) (div_nonneg hB (by positivity))
    _ = _ := by rw [mul_assoc]

/-- Only the analytic gradient estimate and the Hilbert-function growth of
the actual finite-dimensional quotient slices remain as premises. -/
theorem weakEndpoint_of_gradient {m A : ℕ} (hm : 0 < m) (hA : 0 < A) (hI : GradedIdeal I)
    {R : Fin d → Poly d → Poly d} (hR : RepresentsCompression I R) (grad : GradientEstimate I)
    (growth : ∀ n, rank I n ≤ A*(n+1)^(m-1)) : WeakEndpoint m I R := by
  obtain ⟨B,hB,cut⟩ := cutoffs_of_gradient hI hR grad
  apply weakEndpoint_of_gradedCutoffs hm hA _ growth
  intro i j
  refine ⟨B,B,hB,hB,by simpa using cut 0 i j,?_⟩
  intro N hN
  exact (cut N i j).largerError (div_le_div_of_nonneg_left hB (by exact_mod_cast hN) (by linarith))

#print axioms comm_preserves_degree
#print axioms cutoffs_of_gradient
#print axioms weakEndpoint_of_gradient

end ADMath.PolynomialCutoffs
