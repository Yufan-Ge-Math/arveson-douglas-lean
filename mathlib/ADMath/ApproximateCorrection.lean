import ADMath.ClosedComplex
import Mathlib.Analysis.SpecificLimits.Normed

/-! An approximate solution on a fixed finite cover can be iterated for a
closed unbounded differential. The local solution choices need no linearity. -/
noncomputable section
open Filter Set
open scoped Topology
namespace ADMath.ApproximateCorrection
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem exact_of_approx (A : E →ₗ.[ℂ] V) (closed : IsClosed (A.graph : Set (E×V)))
    (cycles : Submodule ℂ V) {K ρ : ℝ} (K0 : 0 ≤ K) (ρ0 : 0 ≤ ρ) (ρ1 : ρ < 1)
    (localSolve : ∀ x : cycles, ∃ u : A.domain, ∃ y : cycles,
      A u = x.val-y.val ∧ ‖(u : E)‖ ≤ K*‖x‖ ∧ ‖y‖ ≤ ρ*‖x‖)
    (v : cycles) :
    ∃ u : A.domain, A u = v.val ∧ ‖(u : E)‖ ≤ K/(1-ρ)*‖v‖ := by
  choose step next eqn cost contract using localSolve
  let x : ℕ → cycles := Nat.rec v (fun _ prev => next prev)
  have zero : x 0 = v := rfl
  have succ (n) : x (n+1) = next (x n) := rfl
  have shrink (n : ℕ) : ‖x n‖ ≤ ρ^n*‖v‖ := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      rw [succ]
      exact (contract _).trans ((mul_le_mul_of_nonneg_left ih ρ0).trans_eq (by ring))
  let a := fun n => (step (x n) : E)
  have bound (n : ℕ) : ‖a n‖ ≤ (K*‖v‖)*ρ^n :=
    (cost _).trans ((mul_le_mul_of_nonneg_left (shrink n) K0).trans_eq (by ring))
  have maj := (summable_geometric_of_lt_one ρ0 ρ1).mul_left (K*‖v‖)
  have absSum : Summable (fun n => ‖a n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound maj
  have sol : Summable a := absSum.of_norm
  have limit : Tendsto (fun n => (x n).val) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) shrink (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ρ0 ρ1).mul_const ‖v‖)
  have part (n : ℕ) : (∑ i ∈ Finset.range n, a i, v.val-(x n).val) ∈ A.graph := by
    induction n with
    | zero => simpa [zero] using A.graph.zero_mem
    | succ n ih =>
      have stepGraph := A.mem_graph (step (x n))
      rw [eqn] at stepGraph
      have add := A.graph.add_mem ih stepGraph
      simpa only [Finset.sum_range_succ,Prod.mk_add_mk,sub_add_sub_cancel,succ,a] using add
  have hmem : (∑' n, a n,v.val) ∈ A.graph := closed.mem_of_tendsto
    (sol.hasSum.tendsto_sum_nat.prodMk_nhds (by simpa using tendsto_const_nhds.sub limit))
    (Eventually.of_forall part)
  obtain ⟨u,hu,au⟩ := A.mem_graph_iff.mp hmem
  refine ⟨u,au,?_⟩
  change (u:E) = ∑' n, a n at hu
  rw [hu]
  calc
    _ ≤ ∑' n, ‖a n‖ := norm_tsum_le_tsum_norm absSum
    _ ≤ ∑' n : ℕ, (K*‖v‖)*ρ^n := absSum.tsum_le_tsum bound maj
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one ρ0 ρ1]; ring

#print axioms exact_of_approx
end ADMath.ApproximateCorrection
