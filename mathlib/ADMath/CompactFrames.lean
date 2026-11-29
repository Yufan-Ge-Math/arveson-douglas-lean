import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compact spaces of simultaneous graded orthonormal frames with incidence
under prescribed degree-one multiplication maps. -/
noncomputable section
open Set Metric Submodule
open scoped BigOperators InnerProductSpace
namespace ADMath.CompactFrames

abbrev Family (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] (r : ℕ → ℕ) :=
  (n : ℕ) → Fin (r n) → closedBall (0:E n) 1

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
variable {r : ℕ → ℕ} {d : ℕ}

def col (F : Family E r) (n : ℕ) (i : Fin (r n)) : E n := F n i

def fiber (F : Family E r) (n : ℕ) : Submodule ℂ (E n) := span ℂ (Set.range (col F n))

def project (F : Family E r) (n : ℕ) (x : E n) : E n :=
  ∑ i, inner (𝕜 := ℂ) (col F n i) x • col F n i

def Valid (X : ∀ n, Fin d → E n →L[ℂ] E (n+1)) (F : Family E r) : Prop :=
  (∀ n, Orthonormal ℂ (col F n)) ∧
  ∀ n k i, project F (n+1) (X n k (col F n i)) = X n k (col F n i)

abbrev Parameter (r : ℕ → ℕ) (X : ∀ n, Fin d → E n →L[ℂ] E (n+1)) :=
  {F : Family E r // Valid X F}

theorem col_mem (F : Family E r) (n : ℕ) (i : Fin (r n)) : col F n i ∈ fiber F n :=
  subset_span ⟨i,rfl⟩

theorem project_mem (F : Family E r) (n : ℕ) (x : E n) : project F n x ∈ fiber F n :=
  (fiber F n).sum_mem fun i _ => (fiber F n).smul_mem _ (col_mem F n i)

theorem mem_fiber_iff (F : Family E r) (n : ℕ) (h : Orthonormal ℂ (col F n)) (x : E n) :
    x ∈ fiber F n ↔ project F n x = x := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      simp [project,orthonormal_iff_ite.mp h]
    | zero => simp [project]
    | add x y _ _ hx hy =>
      simpa only [project,inner_add_right,add_smul,Finset.sum_add_distrib] using congrArg₂ (·+·) hx hy
    | smul c x _ hx =>
      simpa only [project,inner_smul_right,mul_smul,Finset.smul_sum] using congrArg (c • ·) hx
  · intro he
    exact he ▸ project_mem F n x

theorem valid_iff (X : ∀ n, Fin d → E n →L[ℂ] E (n+1)) (F : Family E r) :
    Valid X F ↔ (∀ n, Orthonormal ℂ (col F n)) ∧
      ∀ n k x, x ∈ fiber F n → X n k x ∈ fiber F (n+1) := by
  constructor
  · rintro ⟨orth,inc⟩
    refine ⟨orth, fun n k => ?_⟩
    change fiber F n ≤ (fiber F (n+1)).comap (X n k).toLinearMap
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (mem_fiber_iff F (n+1) (orth _) _).mpr (inc n k i)
  · rintro ⟨orth,inc⟩
    exact ⟨orth,fun n k i => (mem_fiber_iff F (n+1) (orth _) _).mp (inc n k _ (col_mem F n i))⟩

theorem finrank_fiber (F : Family E r) (n : ℕ) (h : Orthonormal ℂ (col F n)) :
    Module.finrank ℂ (fiber F n) = r n := by
  simpa [fiber] using finrank_span_eq_card h.linearIndependent

omit [∀ n, InnerProductSpace ℂ (E n)] in
theorem continuous_col (n : ℕ) (i : Fin (r n)) : Continuous (fun F : Family E r => col F n i) :=
  continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply n))

theorem continuous_project (n : ℕ) :
    Continuous (fun z : Family E r × E n => project z.1 n z.2) := by
  apply continuous_finset_sum
  intro i _
  exact (((continuous_col n i).comp continuous_fst).inner continuous_snd).smul
    ((continuous_col n i).comp continuous_fst)

private theorem isClosed_setOf_forall {T ι : Type*} [TopologicalSpace T] {p : T → ι → Prop}
    (h : ∀ i, IsClosed {x : T | p x i}) : IsClosed {x : T | ∀ i, p x i} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

theorem isClosed_orth (n : ℕ) : IsClosed {F : Family E r | Orthonormal ℂ (col F n)} := by
  simp only [orthonormal_iff_ite]
  apply isClosed_setOf_forall
  intro i
  apply isClosed_setOf_forall
  intro j
  exact isClosed_eq ((continuous_col n i).inner (continuous_col n j)) continuous_const

theorem isClosed_valid (X : ∀ n, Fin d → E n →L[ℂ] E (n+1)) :
    IsClosed {F : Family E r | Valid X F} := by
  apply IsClosed.inter (isClosed_setOf_forall (fun n => isClosed_orth n))
  apply isClosed_setOf_forall; intro n
  apply isClosed_setOf_forall; intro k
  apply isClosed_setOf_forall; intro i
  have hc := (X n k).continuous.comp (continuous_col (r := r) n i)
  exact isClosed_eq ((continuous_project _).comp (continuous_id.prodMk hc)) hc

instance parameterCompactSpace [∀ n, FiniteDimensional ℂ (E n)] (r : ℕ → ℕ)
    (X : ∀ n, Fin d → E n →L[ℂ] E (n+1)) : CompactSpace (Parameter r X) := by
  letI (n : ℕ) : ProperSpace (E n) := FiniteDimensional.proper ℂ (E n)
  letI (n : ℕ) : CompactSpace (closedBall (0:E n) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isCompact_iff_compactSpace.mp (isClosed_valid X).isCompact

/-- The incidence graph includes varying vectors as well as varying parameters. -/
theorem isClosed_membership (X : ∀ n, Fin d → E n →L[ℂ] E (n+1)) (n : ℕ) :
    IsClosed {z : Parameter r X × E n | z.2 ∈ fiber z.1.val n} := by
  have he : {z : Parameter r X × E n | z.2 ∈ fiber z.1.val n} =
      {z | project z.1.val n z.2 = z.2} := Set.ext fun z => mem_fiber_iff _ n (z.1.property.1 n) z.2
  rw [he]
  exact isClosed_eq ((continuous_project n).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) continuous_snd

/-- Every stable sequence of subspaces of the prescribed ranks admits a
frame parameter, by independently choosing orthonormal bases. -/
theorem exists_frame_of_submodules [∀ n, FiniteDimensional ℂ (E n)]
    (X : ∀ n, Fin d → E n →L[ℂ] E (n+1)) (W : ∀ n, Submodule ℂ (E n))
    (rank_eq : ∀ n, Module.finrank ℂ (W n) = r n)
    (stable : ∀ n k x, x ∈ W n → X n k x ∈ W (n+1)) :
    ∃ F : Parameter r X, ∀ n, fiber F.val n = W n := by
  classical
  let b (n : ℕ) := (stdOrthonormalBasis ℂ (W n)).reindex (finCongr (rank_eq n))
  let F : Family E r := fun n i => ⟨b n i, by
    rw [mem_closedBall,dist_zero_right]
    exact ((b n).orthonormal.norm_eq_one i).le⟩
  have orth (n : ℕ) : Orthonormal ℂ (col F n) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp (b n).orthonormal i j
  have fibers (n : ℕ) : fiber F n = W n := by
    apply le_antisymm (span_le.mpr (by
      rintro _ ⟨j,rfl⟩
      exact (b n j).property))
    intro x hx
    let v : W n := ⟨x,hx⟩
    have eq : (∑ j, ((b n).repr v j) • col F n j) = x := by
      have h := congrArg (fun y : W n => (y : E n)) ((b n).sum_repr v)
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
    rw [← eq]
    exact (fiber F n).sum_mem fun j _ => (fiber F n).smul_mem _ (col_mem F n j)
  refine ⟨⟨F,(valid_iff X F).mpr ⟨orth,?_⟩⟩,fibers⟩
  simpa only [fibers] using stable

#print axioms parameterCompactSpace
#print axioms isClosed_membership
#print axioms exists_frame_of_submodules
end ADMath.CompactFrames
