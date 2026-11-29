import ADMath.VerifiedAlgebraicQuotients
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! A complete right singular family for the concrete compressed commutator.
The basis is obtained from finite homogeneous slices, including their kernels. -/
noncomputable section
open scoped InnerProductSpace ADMath.CompletedQuotient
open Set Submodule MvPolynomial
namespace ADMath.GradedSingularFamily
open CompletedQuotient PolynomialCutoffs

variable {d : ℕ} {I : Ideal (Poly d)}

private def sliceMap (I : Ideal (Poly d)) (n : ℕ) : Slice I n →ₗ[ℂ] quotient I :=
  (coreMap I).comp (Submodule.inclusion (show Slice I n ≤ Core I from inf_le_left))

private def block (I : Ideal (Poly d)) (n : ℕ) : Submodule ℂ (quotient I) :=
  LinearMap.range (sliceMap I n)

private instance (I : Ideal (Poly d)) (n : ℕ) : FiniteDimensional ℂ (block I n) := by
  letI := finiteSlice I n
  exact Module.Finite.range _

private theorem orthogonal (I : Ideal (Poly d)) :
    OrthogonalFamily ℂ (fun n => block I n) (fun n => (block I n).subtypeₗᵢ) := by
  intro n m ne x y
  obtain ⟨f,hf⟩ := x.property
  obtain ⟨g,hg⟩ := y.property
  change inner (𝕜:=ℂ) x.val y.val = 0
  rw [← hf, ← hg]
  change inner (𝕜:=ℂ) (coreMap I ⟨f.val,f.property.1⟩) (coreMap I ⟨g.val,g.property.1⟩) = 0
  rw [pair_core]
  have h := daPair_component n g.val f.val
  rw [homogeneousComponent_of_mem (m := n) g.property.2,
    homogeneousComponent_of_mem (m := n) f.property.2] at h
  simpa [ne,Ne.symm ne,daPair] using h.symm

private theorem comm_invariant (graded : GradedIdeal I) (i j : Fin d) (n : ℕ)
    {x : quotient I} (hx : x ∈ block I n) : commutator I i j x ∈ block I n := by
  obtain ⟨R,rep⟩ := exists_compression graded
  obtain ⟨f,rfl⟩ := hx
  let g : Core I := ⟨f.val,f.property.1⟩
  let t := commMap rep i j g
  refine ⟨⟨t.val,t.property,comm_preserves_degree graded rep i j n g f.property.2⟩,?_⟩
  change coreMap I t = commutator I i j (coreMap I g)
  apply ext_inner_left ℂ
  intro z
  refine (core_dense graded).induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro h
  rw [commutator_pair_core graded rep, form_eq rep, pair_core]

private theorem adjoint_comm (I : Ideal (Poly d)) (i j : Fin d) :
    (commutator I i j).adjoint = commutator I j i := by
  simp only [commutator, LinearIsometryEquiv.map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

private theorem core_mem_span_blocks (graded : GradedIdeal I) (P : Submodule ℂ (quotient I))
    (incl : ∀ n, block I n ≤ P) (f : Core I) : coreMap I f ∈ P := by
  let g (n : ℕ) : Core I := ⟨homogeneousComponent n f.val, quotientCore_component graded f.property n⟩
  have eqn : ∑ n ∈ Finset.range (f.val.totalDegree+1), g n = f := by
    apply Subtype.ext
    simpa [g,Submodule.coe_sum] using sum_homogeneousComponent f.val
  rw [← eqn, map_sum]
  apply P.sum_mem
  intro n _
  exact incl n ⟨⟨(g n).val,(g n).property,homogeneousComponent_isHomogeneous _ _⟩,rfl⟩

set_option maxHeartbeats 1600000 in
/-- Each normalized basis vector v is a right singular vector with actual
singular value ‖T v‖. The topological closure of their span is the full
completed quotient, including all zero singular vectors. -/
theorem commutator_complete_family (graded : GradedIdeal I) (i j : Fin d) :
    ∃ (ι : Type) (v : ι → quotient I), Countable ι ∧ Orthonormal ℂ v ∧
      (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ ∧
      ∀ a, (commutator I i j).adjoint (commutator I i j (v a)) =
        ((‖commutator I i j (v a)‖ : ℂ)^2) • v a := by
  classical
  let T := commutator I i j
  let G := T.adjoint.comp T
  have invariant (n : ℕ) (x : quotient I) (hx : x ∈ block I n) : G x ∈ block I n := by
    change (commutator I i j).adjoint (commutator I i j x) ∈ block I n
    rw [adjoint_comm]
    exact comm_invariant graded j i n (comm_invariant graded i j n hx)
  let L (n : ℕ) : block I n →ₗ[ℂ] block I n := G.toLinearMap.restrict (invariant n)
  have symm (n : ℕ) : LinearMap.IsSymmetric (𝕜 := ℂ) (E := block I n) (L n) := by
    intro x y
    change inner (𝕜:=ℂ) (T.adjoint (T x.val)) y.val =
      inner (𝕜:=ℂ) x.val (T.adjoint (T y.val))
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  let N (n : ℕ) := Module.finrank ℂ (block I n)
  let b (n : ℕ) : OrthonormalBasis (Fin (N n)) ℂ (block I n) := (symm n).eigenvectorBasis rfl
  let idx := (n : ℕ) × Fin (N n)
  let v (a : idx) : quotient I := (b a.1 a.2).val
  have hv : Orthonormal ℂ v := (orthogonal I).orthonormal_sigma_orthonormal (fun n => (b n).orthonormal)
  refine ⟨idx,v,inferInstance,hv,?_,?_⟩
  · let P := Submodule.span ℂ (Set.range v)
    have incl (n : ℕ) : block I n ≤ P := by
      intro x hx
      let z : block I n := ⟨x,hx⟩
      have dec := congrArg (fun a : block I n => a.val) ((b n).sum_repr' z)
      change (↑(∑ k, inner (𝕜:=ℂ) (b n k) z • b n k) : quotient I) = x at dec
      rw [← dec]
      simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower]
      exact P.sum_mem fun k _ => P.smul_mem _ (Submodule.subset_span ⟨⟨n,k⟩,rfl⟩)
    apply Submodule.dense_iff_topologicalClosure_eq_top.mp
    apply (core_dense graded).mono
    rintro x ⟨f,rfl⟩
    exact core_mem_span_blocks graded P incl f
  · rintro ⟨n,k⟩
    let x := v ⟨n,k⟩
    let μ := (symm n).eigenvalues (n:=N n) rfl k
    have eigen : T.adjoint (T x) = (μ:ℂ) • x :=
      congrArg (fun a : block I n => a.val) ((symm n).apply_eigenvectorBasis (n:=N n) rfl k)
    have unit : ‖x‖ = 1 := hv.1 ⟨n,k⟩
    have val : (μ:ℂ) = (‖T x‖ : ℂ)^2 := by
      have eq := congrArg (inner (𝕜:=ℂ) x) eigen
      rw [ContinuousLinearMap.adjoint_inner_right,inner_smul_right,
        inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,unit] at eq
      simpa only [RCLike.ofReal_one,one_pow,mul_one] using eq.symm
    exact eigen.trans (congrArg (· • x) val)

#print axioms commutator_complete_family
end ADMath.GradedSingularFamily

