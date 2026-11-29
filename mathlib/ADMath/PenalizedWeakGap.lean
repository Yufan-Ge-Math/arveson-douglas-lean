import ADMath.FiberGaugeEnergy
import ADMath.PenalizedGauge

/-! The curvature gap on the true maximal distribution/adjoint test domain.
All constants and metric gauges are the concrete ones on the entire flat
affine chart; all exterior components have the same variable fiber weight. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ADMath.PenalizedWeakGap
open ProjectiveCurvature ChartGreen MatrixBochner MatrixExteriorBochner ChernJointCore
open ChernWeightedExhaustion ChernStrongCore FiberGaugeEnergy PenalizedExteriorGap PenalizedNakano

theorem extend {s q r p : ℕ} {G : Gauge s q r} {L : Gauge s r q}
    (hG : ∀ j m, Continuous (G j m)) (hL : ∀ m k, Continuous (L m k)) (left : Left G L)
    {H : KahlerChern.Metric s q} (hH : Regular H) (nd : Nonsingular H) (gram : Gram G H)
    {lam : ℝ} (test : ∀ f : Forms s q, homogeneous p f → (∀ J, Test (f J)) → (∀ J, Compact (f J)) →
      lam * (normSquare H f).re ≤ (normSquare H (dbar f)).re + (normSquare H (dbarStar H f)).re)
    {u v w : Forms s q} (hd : WeakDbar u v) (hwloc : ∀ J m, LocallyIntegrable (w J m) volume)
    (ha : ChernAdjointDomain.fullAdjointTests H u w)
    (hu : L2 G u) (hv : L2 G v) (hw : L2 G w) (hp : homogeneous p u) :
    lam * (normSquare H u).re ≤ (normSquare H v).re + (normSquare H w).re := by
  obtain ⟨f,sm,iu,iv,iw⟩ := global_core_preserving hG hL left hH nd hd hwloc ha hu hv hw
  apply le_of_tendsto_of_tendsto' ((norm_limit gram hu iu).const_mul lam)
    ((norm_limit gram hv iv).add (norm_limit gram hw iw))
  intro n
  exact test (f n) (fun J neq => (sm n J).2.2 (hp J neq)) (fun J => (sm n J).1) (fun J => (sm n J).2.1)

theorem maximal_gap (s t d : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ {q : ℕ} {F : Frame s t q}, IsOrthonormalFrame F →
      ∀ (p : ℕ) (u v w : Forms s q), homogeneous (p+1) u → WeakDbar u v →
      (∀ J m, LocallyIntegrable (w J m) volume) →
      let H := metric (n-d) n (R/Real.sqrt n) F
      let G := PenalizedGauge.gauge (n-d) n (R/Real.sqrt n) F
      ChernAdjointDomain.fullAdjointTests H u w → L2 G u → L2 G v → L2 G w →
      ((n:ℝ)*AffineCurvatureBarrier.uniformConstant/4)*((p:ℝ)+1)*(normSquare H u).re ≤
        (normSquare H v).re + (normSquare H w).re := by
  obtain ⟨R,hR,N,ht⟩ := test_gap s t d
  refine ⟨R,hR,max N 1,?_⟩
  intro n hn q F hF p u v w hp hd hwloc
  dsimp only
  intro ha hu hv hw
  have pos : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn))
  have hr := div_pos hR (Real.sqrt_pos.mpr pos)
  obtain ⟨cg,cl,left,gram⟩ := PenalizedGauge.physical_gauge (n-d) n hr hF
  exact extend cg cl left (metric_smooth (n-d) n hr F) (metric_nd (n-d) n hr hF) gram
    (ht n ((le_max_left N 1).trans hn) hF p) hd hwloc ha hu hv hw hp

theorem maximal_gap_tail (s t d : ℕ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∃ N : ℕ, ∀ n ≥ N, ∀ {q : ℕ} {F : Frame s t q}, IsOrthonormalFrame F →
      ∀ (p : ℕ) (u v w : Forms s q), homogeneous (p+1) u → WeakDbar u v →
      (∀ J m, LocallyIntegrable (w J m) volume) →
      let H := metric (n-d) n (R/Real.sqrt n) F
      let G := PenalizedGauge.gauge (n-d) n (R/Real.sqrt n) F
      ChernAdjointDomain.fullAdjointTests H u w → L2 G u → L2 G v → L2 G w →
      ((n:ℝ)*AffineCurvatureBarrier.uniformConstant/4)*((p:ℝ)+1)*(normSquare H u).re ≤
        (normSquare H v).re + (normSquare H w).re := by
  obtain ⟨R₀,h₀,tail⟩ := test_gap_tail s t d
  refine ⟨R₀,h₀,fun R hh => ?_⟩
  obtain ⟨N,ht⟩ := tail R hh
  have hR := h₀.trans_le hh
  refine ⟨max N 1,?_⟩
  intro n hn q F hF p u v w hp hd hwloc
  dsimp only
  intro ha hu hv hw
  have pos : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn))
  have hr := div_pos hR (Real.sqrt_pos.mpr pos)
  obtain ⟨cg,cl,left,gram⟩ := PenalizedGauge.physical_gauge (n-d) n hr hF
  exact extend cg cl left (metric_smooth (n-d) n hr F) (metric_nd (n-d) n hr hF) gram
    (ht n ((le_max_left N 1).trans hn) hF p) hd hwloc ha hu hv hw hp

#print axioms maximal_gap_tail
#print axioms maximal_gap
end ADMath.PenalizedWeakGap
