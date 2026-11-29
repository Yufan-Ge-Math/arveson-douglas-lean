import ADMath.CommonAffineScale
import ADMath.WeakCoordinateCutoff

/-! One fixed chart of the approximate projective right inverse. A genuine
closed projective Hilbert input produces two genuine projective Hilbert
elements: a localized primitive and its Leibniz error. Both squared norms
have the dimension-uniform 1/n gain. -/
noncomputable section
open Set Filter MeasureTheory
namespace ADMath.SinglePatchParametrix
open ProjectiveCurvature ChartGreen ProjectiveFormGreen ProjectiveHilbertGauge
open ProjectiveChartVolume FlatProjectiveInput FlatGaugeMaximal PenalizedFlatSolve
variable {s p : ℕ}

def Solves (s t k n : ℕ) {r : ℝ} (hr : 0<r) : Prop :=
  ∀ {q : ℕ} {F : Frame s t q} (hF : IsOrthonormalFrame F) (p : ℕ),
    let M := model k n hr hF
    ∀ v : FlatGaugeMaximal.Space M (p+1), (v,0) ∈ (D M (p+1)).graph →
      ∃ u : (D M p).domain, D M p u=v ∧ ‖(u : FlatGaugeMaximal.Space M p)‖ ≤ (1/Real.sqrt (gap n p))*‖v‖

private theorem bound {N K C : ℝ} (npos : 0<N) (c0 : 0≤C)
    {u v x a : ℝ} (u0 : 0≤u) (hsrc : N*v^2≤K*x^2) {g : ℝ} (hg : 0<g)
    (sol : u≤(1/Real.sqrt g)*v) (loc : a^2≤C*(N*u^2)) :
    a^2 ≤ (C*K/g)*x^2 := by
  have e := pow_le_pow_left₀ u0 sol 2
  rw [mul_pow,div_pow,one_pow,Real.sq_sqrt hg.le,one_div] at e
  have ux : N*u^2 ≤ (K/g)*x^2 := by
    calc
      N*u^2 ≤ N*(g⁻¹*v^2) := mul_le_mul_of_nonneg_left e npos.le
      _ = g⁻¹*(N*v^2) := by ring
      _ ≤ g⁻¹*(K*x^2) := mul_le_mul_of_nonneg_left hsrc (inv_nonneg.mpr hg.le)
      _ = (K/g)*x^2 := by ring
  exact loc.trans ((mul_le_mul_of_nonneg_left ux c0).trans_eq (by ring))

set_option maxHeartbeats 1600000 in
/-- The finite partition is chosen independently of the transverse scale,
twist, polynomial data, and right-hand side. -/
theorem patch (s p : ℕ) :
    ∃ F : Finset (ProjectiveMeasure.Base s), ∃ C : ℝ, 0≤C ∧
      (∀ z, ∑ a∈F, ProjectiveCutoffs.partition F FixedAffinePartition.radius a z=1) ∧
      ∀ (a : F) {t q : ℕ} (k n : ℕ) {r : ℝ} (hr : 0<r) (hn : 0<n),
      Solves s t k n hr → ∀ {P : Frame s t q} (hP : IsOrthonormalFrame P),
      let A := ProjectiveMaximal.actual p k hr hP
      let B := ProjectiveMaximal.actual (p+1) k hr hP
      let χ := FixedAffinePartition.cutAt F a
      ∀ v : WeakGaugeGraph.Space B, (v,0) ∈ (ProjectiveMaximal.dbar (p+1) k hr hP).graph →
      ∃ u : WeakGaugeGraph.Space A, ∃ g e : WeakGaugeGraph.Space B,
        (u,g+e) ∈ (ProjectiveMaximal.dbar p k hr hP).graph ∧
        coeffs B g =ᵐ[volume] (fun z => χ z • coeffs B v z) ∧
        ‖u‖^2 ≤ (C/gap n p)*‖v‖^2 ∧ ‖e‖^2 ≤ (C/gap n p)*‖v‖^2 := by
  obtain ⟨F,B,b0,unit,sm,abs,bounds⟩ := FlatCutoffOutput.output s p
  let K : ℝ := Fintype.card (Equiv.Perm (Fin (p+1)))
  have k0 : 0≤K := Nat.cast_nonneg _
  refine ⟨F,B*K,mul_nonneg b0 k0,unit,?_⟩
  intro a t q k n r hr hn solv P hP
  dsimp only
  intro v cycle
  let M := model k n hr hP
  let χ := FixedAffinePartition.cutAt F a
  obtain ⟨v',closed,coef,energy⟩ := flatten_cycle (p+1) k n hr hP v cycle
  obtain ⟨u,du,est⟩ := solv hP p v' closed
  have eqn : ((u : FlatGaugeMaximal.Space M p),v') ∈ (D M p).graph := du ▸ (D M p).mem_graph u
  obtain ⟨f,e,hf,he,ef,ee⟩ := bounds a k n hr hP (u : FlatGaugeMaximal.Space M p)
  have absχ (z) : ‖χ z‖≤1 := by
    obtain ⟨l,h⟩ := abs (a : ProjectiveMeasure.Base s) (MovingTensorNorm.chart (CenteredFrames.centered a) z)
    simpa only [χ,FixedAffinePartition.cutAt,ProjectiveGluingEstimate.chartCut,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg l] using h
  obtain ⟨g,hg⟩ := WeakCoordinateCutoff.smul_section hr hP (sm a).1.continuous absχ v
  have hv' := hg.trans (coef.symm.mono (fun z h => congrArg (fun a => χ z • a) h))
  exact ⟨f,g,e,WeakCoordinateCutoff.graph hr hP χ (sm a).1 (u : FlatGaugeMaximal.Space M p) v' eqn f g e hf hv' he,
    hg,bound (ChartGaugeTransfer.positive_normalization s) b0 (norm_nonneg _) energy (positive hn p) est ef,
    bound (ChartGaugeTransfer.positive_normalization s) b0 (norm_nonneg _) energy (positive hn p) est ee⟩

/-- One radius and one threshold for all levels of a finite resolution. -/
theorem common (s : ℕ) {ι : Type*} [Fintype ι] (t d : ι → ℕ) :
    ∃ R₀ : ℝ, 0<R₀ ∧ ∀ R≥R₀, ∃ N : ℕ, ∀ n≥N, 0<n ∧ ∃ hr : 0<R/Real.sqrt n,
      ∀ j, Solves s (t j) (n-d j) n hr := by
  obtain ⟨R₀,h₀,tail⟩ := CommonAffineScale.solve_family s t d
  refine ⟨R₀,h₀,fun R hh => ?_⟩
  obtain ⟨N,ns⟩ := tail R hh
  refine ⟨max N 1,fun n hn => ⟨Nat.zero_lt_one.trans_le ((le_max_right N 1).trans hn),?_⟩⟩
  obtain ⟨hr,h⟩ := ns n ((le_max_left N 1).trans hn)
  exact ⟨hr,fun j {_} {_} hF => h j hF⟩

#print axioms patch
#print axioms common
end ADMath.SinglePatchParametrix
