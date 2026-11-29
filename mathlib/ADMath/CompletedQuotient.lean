import ADMath.PolynomialBlocks
import ADMath.ZeroDimension
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Concrete Hilbert-space realization of the quotient used in Theorem 1.1. -/
noncomputable section
open UniformSpace Submodule MvPolynomial
open scoped InnerProductSpace InnerProduct
namespace ADMath.CompletedQuotient

scoped instance daCore (d : ℕ) : InnerProductSpace.Core ℂ (Poly d) := polyDAInner d
scoped instance daGroup (d : ℕ) : NormedAddCommGroup (Poly d) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
scoped instance daInner (d : ℕ) : InnerProductSpace ℂ (Poly d) :=
  InnerProductSpace.ofCore (polyDAInner d)

abbrev DA (d : ℕ) := Completion (Poly d)
abbrev embed {d : ℕ} : Poly d →L[ℂ] DA d := Completion.toComplL

theorem norm_poly {d : ℕ} (f : Poly d) : ‖f‖ = daNorm f := by
  change Real.sqrt (daPair f f).re = _
  rw [daPair_self, Complex.ofReal_re]
  rfl

def polynomialIdeal {d : ℕ} (I : Ideal (Poly d)) : Submodule ℂ (DA d) :=
  (I.restrictScalars ℂ).map embed.toLinearMap

def quotient {d : ℕ} (I : Ideal (Poly d)) : Submodule ℂ (DA d) :=
  (polynomialIdeal I)ᗮ

theorem quotient_perp {d : ℕ} (I : Ideal (Poly d)) :
    (quotient I)ᗮ = (polynomialIdeal I).topologicalClosure :=
  (polynomialIdeal I).orthogonal_orthogonal_eq_closure

instance {d : ℕ} (I : Ideal (Poly d)) : CompleteSpace (quotient I) :=
  (polynomialIdeal I).isClosed_orthogonal.completeSpace_coe

theorem embed_mem_iff {d : ℕ} (I : Ideal (Poly d)) (f : Poly d) :
    embed f ∈ quotient I ↔ InQuotientCore I f := by
  constructor
  · intro h g hg
    have e := h (embed g) ⟨g, hg, rfl⟩
    exact (Completion.inner_coe g f (𝕜 := ℂ)).symm.trans e
  · intro h y hy
    obtain ⟨g, hg, heq⟩ := hy
    subst y
    exact (Completion.inner_coe g f (𝕜 := ℂ)).trans (h g hg)

def coreMap {d : ℕ} (I : Ideal (Poly d)) : polynomialQuotientCore I →ₗ[ℂ] quotient I :=
  (embed.toLinearMap.comp (polynomialQuotientCore I).subtype).codRestrict _ fun x =>
    (embed_mem_iff _ _).mpr x.property

theorem projection_rep {d : ℕ} {I : Ideal (Poly d)} {f q : Poly d}
    (hq : InQuotientCore I q) (h : f-q ∈ I) :
    ((quotient I).orthogonalProjection (embed f) : DA d) = embed q := by
  apply (quotient I).eq_orthogonalProjection_of_mem_orthogonal ((embed_mem_iff _ _).mpr hq)
  rw [quotient_perp, ← map_sub]
  exact (polynomialIdeal I).le_topologicalClosure ⟨f-q, h, rfl⟩

theorem core_dense {d : ℕ} {I : Ideal (Poly d)} (hI : GradedIdeal I) :
    DenseRange (coreMap I) := by
  let P := (quotient I).orthogonalProjection
  have onto : Function.Surjective P := fun x => ⟨x.val, (quotient I).orthogonalProjection_mem_subspace_eq_self x⟩
  have dense : DenseRange (P ∘ embed) := onto.denseRange.comp
    (Completion.denseRange_coe : DenseRange (embed (d := d))) P.continuous
  apply dense.mono
  rintro x ⟨f, rfl⟩
  obtain ⟨q, ⟨hq, hdiff⟩, _⟩ := polynomial_core_representative hI f
  exact ⟨⟨q,hq⟩, Subtype.ext (projection_rep hq hdiff).symm⟩

theorem finite_quotient_of_dim_zero {d : ℕ} {I : Ideal (Poly d)} (hI : GradedIdeal I)
    (proper : I ≠ ⊤) (dimzero : HasDimension I 0) : FiniteDimensional ℂ (quotient I) := by
  letI := zero_dimension_core_finite proper dimzero
  let F := coreMap I
  have cl : IsClosed (LinearMap.range F : Set (quotient I)) :=
    (LinearMap.range F).closed_of_finiteDimensional
  have onto : Function.Surjective F := by
    have hrange := cl.closure_eq
    have hfull := (core_dense hI).closure_range
    have hall : Set.range F = Set.univ := hrange.symm.trans hfull
    exact Set.range_eq_univ.mp hall
  exact FiniteDimensional.of_surjective F onto

private def shiftLinear {d : ℕ} (i : Fin d) : Poly d →ₗ[ℂ] Poly d :=
  { toFun := fun f => X i * f
    map_add' := fun _ _ => mul_add _ _ _
    map_smul' := fun _ _ => mul_smul_comm _ _ _ }

def polynomialShift {d : ℕ} (i : Fin d) : Poly d →L[ℂ] Poly d :=
  (shiftLinear i).mkContinuous 1 (fun f => by
    simpa only [one_mul, norm_poly] using PolynomialBlocks.coordinate_contract i f)

def shift {d : ℕ} (i : Fin d) : DA d →L[ℂ] DA d :=
  (embed.comp (polynomialShift i)).extend embed Completion.denseRange_coe
    (Completion.isUniformInducing_coe _)

theorem shift_embed {d : ℕ} (i : Fin d) (f : Poly d) :
    shift i (embed f) = embed (X i * f) :=
  ContinuousLinearMap.extend_eq _ _ _ _ _

def compressed {d : ℕ} (I : Ideal (Poly d)) (i : Fin d) : quotient I →L[ℂ] quotient I :=
  (quotient I).orthogonalProjection.comp ((shift i).comp (quotient I).subtypeL)

theorem compressed_embed {d : ℕ} {I : Ideal (Poly d)} {R}
    (rep : RepresentsCompression I R) (i : Fin d) (f : polynomialQuotientCore I) :
    compressed I i (coreMap I f) = coreMap I ⟨R i f, (rep i f f.property).1⟩ := by
  apply Subtype.ext
  change ((quotient I).orthogonalProjection (shift i (embed f.val)) : DA d) = embed (R i f)
  rw [shift_embed]
  exact projection_rep (rep i f f.property).1 (rep i f f.property).2

#print axioms core_dense
#print axioms finite_quotient_of_dim_zero
#print axioms compressed_embed

theorem pair_core {d : ℕ} (I : Ideal (Poly d)) (f g : polynomialQuotientCore I) :
    inner (𝕜 := ℂ) (coreMap I g) (coreMap I f) = daPair f.val g.val :=
  Completion.inner_coe g.val f.val

theorem norm_core {d : ℕ} (I : Ideal (Poly d)) (f : polynomialQuotientCore I) :
    ‖coreMap I f‖ = daNorm f.val :=
  (Completion.norm_coe f.val).trans (norm_poly _)

theorem adjoint_embed {d : ℕ} {I : Ideal (Poly d)} (hI : GradedIdeal I) {R}
    (rep : RepresentsCompression I R) (i : Fin d) (f : polynomialQuotientCore I) :
    (compressed I i).adjoint (coreMap I f) =
      coreMap I ⟨backward i f, backward_mem_core f.property i⟩ := by
  apply ext_inner_right ℂ
  intro x
  refine (core_dense hI).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left, compressed_embed rep i g, pair_core, pair_core]
  exact compressed_coordinate_adjoint rep i g.property f.property

def commutator {d : ℕ} (I : Ideal (Poly d)) (i j : Fin d) : quotient I →L[ℂ] quotient I :=
  (compressed I i).comp (compressed I j).adjoint - (compressed I j).adjoint.comp (compressed I i)

theorem commutator_pair_core {d : ℕ} {I : Ideal (Poly d)} (hI : GradedIdeal I) {R}
    (rep : RepresentsCompression I R) (i j : Fin d) (f g : polynomialQuotientCore I) :
    inner (𝕜 := ℂ) (coreMap I g) (commutator I i j (coreMap I f)) =
      commutatorForm R i j f g := by
  simp only [commutator, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    adjoint_embed hI rep, compressed_embed rep, inner_sub_right, pair_core,
    commutatorForm_is_commutator rep i j f.property g.property, daPair_sub_left]

#print axioms adjoint_embed
#print axioms commutator_pair_core

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def finiteSum {k : ℕ} (u v : Fin k → V) : V →L[ℂ] V :=
  ∑ l, (innerSL ℂ (v l)).smulRight (u l)

theorem finiteSum_apply {k : ℕ} (u v : Fin k → V) (x : V) :
    finiteSum u v x = ∑ l, inner (𝕜 := ℂ) (v l) x • u l := by
  simp [finiteSum, ContinuousLinearMap.sum_apply, innerSL_apply]

theorem rank_finiteSum {k : ℕ} (u v : Fin k → V) :
    Module.rank ℂ (LinearMap.range (finiteSum u v).toLinearMap) ≤ k := by
  classical
  let S := Finset.univ.image u
  have leS : LinearMap.range (finiteSum u v).toLinearMap ≤ span ℂ (S : Set V) := by
    rintro _ ⟨x,rfl⟩
    change finiteSum u v x ∈ _
    rw [finiteSum_apply]
    exact (span ℂ (S : Set V)).sum_mem fun l _ =>
      (span ℂ (S : Set V)).smul_mem _ (subset_span (by simp [S]))
  exact (Submodule.rank_mono leS).trans <| (rank_span_finset_le (R := ℂ) S).trans <| by
    exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_fin k))

theorem norm_bound_of_forms (A : V →L[ℂ] V) {e : ℝ} (he : 0 ≤ e)
    (forms : ∀ x y : V, ‖inner (𝕜 := ℂ) y (A x)‖ ≤ e * ‖x‖ * ‖y‖) : ‖A‖ ≤ e := by
  apply A.opNorm_le_bound he
  intro x
  by_cases zero : A x = 0
  · rw [zero, norm_zero]; positivity
  have pos := norm_pos_iff.mpr zero
  have test := forms x (A x)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at test
  exact (le_of_mul_le_mul_right test pos)

theorem completed_approximation {d : ℕ} {I : Ideal (Poly d)} (hI : GradedIdeal I) {R}
    (rep : RepresentsCompression I R) {i j : Fin d} {k : ℕ} {e : ℝ} (he : 0 ≤ e)
    (h : HasApprox I R i j k e) :
    ∃ A : quotient I →L[ℂ] quotient I,
      Module.rank ℂ (LinearMap.range A.toLinearMap) ≤ k ∧ ‖commutator I i j - A‖ ≤ e := by
  classical
  obtain ⟨u,v,hcore,estimate⟩ := h
  let U (l : Fin k) : polynomialQuotientCore I := ⟨u l,(hcore l).1⟩
  let W (l : Fin k) : polynomialQuotientCore I := ⟨v l,(hcore l).2⟩
  let A := finiteSum (fun l => coreMap I (U l)) (fun l => coreMap I (W l))
  refine ⟨A, rank_finiteSum _ _, norm_bound_of_forms _ he ?_⟩
  let T := commutator I i j - A
  have closed : IsClosed {z : quotient I × quotient I |
      ‖inner (𝕜 := ℂ) z.2 (T z.1)‖ ≤ e * ‖z.1‖ * ‖z.2‖} :=
    isClosed_le (continuous_snd.inner (T.continuous.comp continuous_fst)).norm
      ((continuous_const.mul continuous_fst.norm).mul continuous_snd.norm)
  refine (core_dense hI).induction_on₂ closed ?_
  intro f g
  change ‖inner (𝕜 := ℂ) (coreMap I g)
    (commutator I i j (coreMap I f) - A (coreMap I f))‖ ≤ _
  simp only [A, inner_sub_right, commutator_pair_core hI rep, finiteSum_apply,
    inner_sum, inner_smul_right, pair_core, norm_core]
  exact estimate f g f.property g.property

/-- Approximation number indexed from zero (rank at most k). -/
def approxNumber (T : V →L[ℂ] V) (k : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ A : V →L[ℂ] V, Module.rank ℂ (LinearMap.range A.toLinearMap) ≤ k ∧ ‖T-A‖ ≤ e}

theorem approx_nonneg (T : V →L[ℂ] V) (k : ℕ) : 0 ≤ approxNumber T k := by
  apply Real.sInf_nonneg
  rintro e ⟨A,_,h⟩
  exact (norm_nonneg _).trans h

theorem approx_le (T : V →L[ℂ] V) {k : ℕ} {e : ℝ} (A : V →L[ℂ] V)
    (rank : Module.rank ℂ (LinearMap.range A.toLinearMap) ≤ k) (err : ‖T-A‖ ≤ e) :
    approxNumber T k ≤ e := by
  unfold approxNumber
  refine csInf_le ?_ ⟨A,rank,err⟩
  exact ⟨0, fun _ ⟨B,_,h⟩ => (norm_nonneg _).trans h⟩

theorem weak_completed {d m : ℕ} {I : Ideal (Poly d)} (hI : GradedIdeal I) {R}
    (rep : RepresentsCompression I R) (weak : WeakEndpoint m I R) (i j : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, approxNumber (commutator I i j) k ≤
      C * ((k:ℝ)+1)^(-1 / (m:ℝ)) := by
  obtain ⟨C,hC,h⟩ := weak i j
  refine ⟨C,hC,fun k => ?_⟩
  obtain ⟨A,r,b⟩ := completed_approximation hI rep (mul_nonneg hC (by positivity)) (h k)
  exact approx_le _ A r b

theorem strong_completed {d : ℕ} {I : Ideal (Poly d)} (hI : GradedIdeal I) {R}
    (rep : RepresentsCompression I R) {p : ℝ} (hp : 0 < p) (strong : StrongSchatten p I R)
    (i j : Fin d) : Summable (fun k => (approxNumber (commutator I i j) k)^p) := by
  obtain ⟨e,he,hs,h⟩ := strong i j
  apply Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (approx_nonneg _ _) _) _ hs
  intro k
  obtain ⟨A,r,b⟩ := completed_approximation hI rep (he k) (h k)
  exact Real.rpow_le_rpow (approx_nonneg _ _) (approx_le _ A r b) hp.le

#print axioms completed_approximation
#print axioms weak_completed
#print axioms strong_completed
end ADMath.CompletedQuotient
