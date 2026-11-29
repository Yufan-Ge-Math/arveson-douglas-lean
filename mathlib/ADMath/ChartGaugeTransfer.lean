import ADMath.PenalizedFlatSolve
import ADMath.FixedCutoffResidual

/-! Converting actual Hilbert sections between the Fubini–Study exterior
coordinates and the penalized flat exterior coordinates. The chart volume
normalization appears once in each direction. -/
noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology
namespace ADMath.ChartGaugeTransfer
open ProjectiveCurvature ProjectiveFormGreen ProjectiveHilbertGauge
open AffineProjectiveComparison ProjectiveChartVolume
variable {s t q p : ℕ}

theorem positive_normalization (s : ℕ) : 0 < normalization s := by
  unfold normalization
  have := GaussianFischer.discArea_pos
  positivity

theorem flat_norm (k n : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) (v : EuclideanSpace ℂ (Cols s q p)) :
    flatPenalty k n r F z (fun j => v j) = normalization s *
      ‖lin (FlatGaugeMaximal.block (PenalizedGauge.gauge k n r F) p z) v‖^2 := by
  let e := Fintype.equivFin (Index s t)
  have eq : 1+AffineGaussian.squareNorm z = den 1 z := by
    unfold AffineGaussian.squareNorm den
    simp only [one_pow,one_mul]; congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,pow_two,pow_two]
  have coord (J : AlternatingGram.Face s p) (a : Fin (PenalizedGauge.height s t)) :
      lin (FlatGaugeMaximal.block (PenalizedGauge.gauge k n r F) p z) v (enc s p _ (J,a)) =
      (Real.sqrt (PenalizedNakano.scale k n z):ℂ) * flatColumns r F z (fun j => v j) (e.symm a) J := by
    rw [FlatGaugeMaximal.act]
    simp only [PenalizedGauge.gauge,flatColumns,Finset.mul_sum,mul_assoc,e]
  have fac : (ScalarChernTwist.attenuation n z).re * fiberScale k z = normalization s * PenalizedNakano.scale k n z := by
    simp only [ScalarChernTwist.attenuation,Complex.ofReal_re,fiberScale,weight,eq,PenalizedNakano.scale,div_eq_mul_inv]
    ring
  rw [flatPenalty,flatEnergy,←mul_assoc,fac,PiLp.norm_sq_eq_of_L2,← (enc s p _).sum_comp]
  simp only [Fintype.sum_prod_type,coord,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (PenalizedNakano.scale_pos k n z).le]
  simp only [mass,←Finset.mul_sum,mul_assoc]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun J _ => (e.symm.sum_comp (fun a => ‖flatColumns r F z (fun j => v j) a J‖^2)).symm)

theorem projective_norm (k : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) (v : EuclideanSpace ℂ (Cols s q p)) :
    projectiveEnergy k r F z (fun j => v j) = ‖lin (ProjectiveHilbertGauge.gauge p k r F z) v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

section General
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem decoded_measurable [FiniteDimensional ℂ F] [MeasurableSpace E] [BorelSpace E] (A : WeakGaugeGraph.Gauge s q E F) (u : WeakGaugeGraph.Space A) :
    Measurable (HilbertGauge.decode volume A.encode A.inverse u) :=
  (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
    (A.continuous_inverse.stronglyMeasurable.prodMk (Lp.stronglyMeasurable u.val))).measurable

theorem space_norm (A : WeakGaugeGraph.Gauge s q E F) (u : WeakGaugeGraph.Space A) :
    (∫ z, ‖A.encode z (HilbertGauge.decode volume A.encode A.inverse u z)‖^2) = ‖u‖^2 := by
  have e := HilbertGauge.realizes volume A.encode A.inverse A.left u
  have h : (∫ z, ‖A.encode z (HilbertGauge.decode volume A.encode A.inverse u z)‖^2) =
      ∫ z, ‖u.val z‖^2 := integral_congr_ae (e.mono fun _ a => congrArg (fun v => ‖v‖^2) a)
  rw [h]
  apply Complex.ofReal_injective
  calc
    ((∫ z, ‖u.val z‖^2 : ℝ) : ℂ) = inner (𝕜 := ℂ) u.val u.val := by
      rw [MeasureTheory.L2.inner_def,←integral_complex_ofReal]
      apply integral_congr_ae; filter_upwards with z
      rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl
    _ = _ := by rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]; rfl

theorem space_integrable (A : WeakGaugeGraph.Gauge s q E F) (u : WeakGaugeGraph.Space A) :
    Integrable (fun z => ‖A.encode z (HilbertGauge.decode volume A.encode A.inverse u z)‖^2) := by
  apply (Lp.memLp u.val).norm.integrable_sq.congr
  filter_upwards [HilbertGauge.realizes volume A.encode A.inverse A.left u] with z e
  rw [e]

end General
end ADMath.ChartGaugeTransfer
