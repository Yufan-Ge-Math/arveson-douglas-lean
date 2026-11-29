import ADMath.FlatAdjointTests
import ADMath.ClosedComplex

/-! Concrete Hörmander solution on the whole affine chart, in the penalized
physical fiber metric. The complex and Hilbert adjoints below are the
actual closed densely defined maximal operators in every exterior degree. -/
noncomputable section
open MeasureTheory Set
namespace ADMath.PenalizedFlatSolve
open ProjectiveCurvature ChartGreen MatrixBochner MatrixExteriorBochner ChernWeightedExhaustion
open FlatGaugeMaximal FlatHilbertPair FlatAdjointTests
variable {s t q : ℕ}

def model (k n : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F) :
    Model s q (PenalizedGauge.height s t) where
  G := PenalizedGauge.gauge k n r F
  L := PenalizedGauge.decoder k n r F
  continuous_G := PenalizedGauge.gauge_cont k n r F
  continuous_L := PenalizedGauge.decoder_cont k n hr hF
  left := PenalizedGauge.left k n hr hF

def gap (n p : ℕ) := ((n:ℝ)*AffineCurvatureBarrier.uniformConstant/4)*((p:ℝ)+1)

theorem positive {n : ℕ} (hn : 0<n) (p : ℕ) : 0 < gap n p := by
  unfold gap; have := AffineCurvatureBarrier.constant_pos; positivity

set_option maxHeartbeats 1600000 in
/-- Each closed (0,p+1)-form in the full weighted affine L² space admits a
(0,p)-primitive with the degree-uniform, fully quantitative spectral bound.
Every graph, metric, measure and chart in this statement is concrete. -/
theorem solve (s t d : ℕ) :
    ∃ R : ℝ, 0<R ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ hr : 0 < R/Real.sqrt n,
      ∀ {q : ℕ} {F : Frame s t q} (hF : IsOrthonormalFrame F) (p : ℕ),
      let M := model (n-d) n hr hF
      ∀ v : Space M (p+1), (v,0) ∈ (D M (p+1)).graph →
        ∃ u : (D M p).domain, D M p u = v ∧ ‖(u : Space M p)‖ ≤ (1/Real.sqrt (gap n p))*‖v‖ := by
  obtain ⟨R,hR,N,estimate⟩ := PenalizedWeakGap.maximal_gap s t d
  refine ⟨R,hR,max N 1,?_⟩
  intro n hn
  have hn' : 0<n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
  have hr := div_pos hR (Real.sqrt_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn'))
  refine ⟨hr,?_⟩
  intro q F hF p
  let M := model (n-d) n hr hF
  let H := PenalizedNakano.metric (n-d) n (R/Real.sqrt n) F
  have gram : FiberGaugeEnergy.Gram M.G H := PenalizedGauge.gram (n-d) n _ F
  dsimp only
  intro v cycle
  apply ClosedComplex.lift_cycle (D M p) (D M (p+1)) (closed M p) (dense M p) (closed M (p+1))
    (fun x => square M p ((D M p).mem_graph x)) (positive hn' p) _ v cycle
  intro x hx
  let y := D M (p+1) ⟨x,hx⟩
  let w := (D M p).adjoint x
  have h := estimate n ((le_max_left N 1).trans hn) hF p (forms M (x : Space M (p+1))) (forms M y) (forms M w)
    (pure M _) (weak M ((D M (p+1)).mem_graph ⟨x,hx⟩)) (locally_integrable M w)
    (hilbert_adjoint_tests M gram p x) (weighted M _) (weighted M y) (weighted M w)
  rw [norm_eq M gram,norm_eq M gram,norm_eq M gram]
  exact h.trans_eq (add_comm ..)

set_option maxHeartbeats 1600000 in
theorem solve_tail (s t d : ℕ) :
    ∃ R₀ : ℝ, 0<R₀ ∧ ∀ R≥R₀, ∃ N : ℕ, ∀ n ≥ N, ∃ hr : 0 < R/Real.sqrt n,
      ∀ {q : ℕ} {F : Frame s t q} (hF : IsOrthonormalFrame F) (p : ℕ),
      let M := model (n-d) n hr hF
      ∀ v : Space M (p+1), (v,0) ∈ (D M (p+1)).graph →
        ∃ u : (D M p).domain, D M p u = v ∧ ‖(u : Space M p)‖ ≤ (1/Real.sqrt (gap n p))*‖v‖ := by
  obtain ⟨R₀,r₀,tail⟩ := PenalizedWeakGap.maximal_gap_tail s t d
  refine ⟨R₀,r₀,fun R hr0 => ?_⟩
  obtain ⟨N,estimate⟩ := tail R hr0
  have hR := r₀.trans_le hr0
  refine ⟨max N 1,?_⟩
  intro n hn
  have hn' : 0<n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
  have hr := div_pos hR (Real.sqrt_pos.mpr (show (0:ℝ)<n by exact_mod_cast hn'))
  refine ⟨hr,?_⟩
  intro q F hF p
  let M := model (n-d) n hr hF
  let H := PenalizedNakano.metric (n-d) n (R/Real.sqrt n) F
  have gram : FiberGaugeEnergy.Gram M.G H := PenalizedGauge.gram (n-d) n _ F
  dsimp only
  intro v cycle
  apply ClosedComplex.lift_cycle (D M p) (D M (p+1)) (closed M p) (dense M p) (closed M (p+1))
    (fun x => square M p ((D M p).mem_graph x)) (positive hn' p) _ v cycle
  intro x hx
  let y := D M (p+1) ⟨x,hx⟩
  let w := (D M p).adjoint x
  have h := estimate n ((le_max_left N 1).trans hn) hF p (forms M (x : Space M (p+1))) (forms M y) (forms M w)
    (pure M _) (weak M ((D M (p+1)).mem_graph ⟨x,hx⟩)) (locally_integrable M w)
    (hilbert_adjoint_tests M gram p x) (weighted M _) (weighted M y) (weighted M w)
  rw [norm_eq M gram,norm_eq M gram,norm_eq M gram]
  exact h.trans_eq (add_comm ..)

#print axioms solve_tail
#print axioms solve
end ADMath.PenalizedFlatSolve
