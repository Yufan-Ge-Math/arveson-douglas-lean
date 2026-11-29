import ADMath.ChartGreen
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace ADMath.SmoothTestAudit
open ChartGreen ProjectiveCurvature

/-- Genuine compactly supported smooth tests can equal one at any chosen point. -/
theorem smooth_test (x : Z s) : ∃ φ : Scalar s, Smooth φ ∧ HasCompactSupport φ ∧ φ x = 1 := by
  let b : ContDiffBump x := ⟨1,2,by norm_num,by norm_num⟩
  refine ⟨fun z => (b z : ℝ),Complex.ofRealCLM.contDiff.comp b.contDiff,
    b.hasCompactSupport.comp_left Complex.ofReal_zero,?_⟩
  change ((b x : ℝ) : ℂ) = 1
  rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le),Complex.ofReal_one]

/-- On a positive-dimensional affine chart requiring analytic regularity
on a compactly supported test leaves only the zero function. -/
theorem analytic_compact_zero {s : ℕ} {φ : Scalar (s+1)} (h : ContDiff ℝ ω φ)
    (hc : HasCompactSupport φ) : φ = 0 := by
  have hex : (tsupport φ)ᶜ.Nonempty := by
    by_contra he
    have hall : tsupport φ = univ := by
      apply eq_univ_of_forall
      intro z
      by_contra hn
      exact he ⟨z,hn⟩
    exact noncompact_univ (Z (s+1)) (hall ▸ hc)
  obtain ⟨z,hz⟩ := hex
  apply h.analyticOnNhd.eq_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const (z₀ := z)
  filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
  by_contra hn
  exact hy (subset_closure (show y ∈ Function.support φ from hn))

#print axioms smooth_test
#print axioms analytic_compact_zero
end ADMath.SmoothTestAudit
