import ADMath.ChernStrongCore
import ADMath.PenalizedExteriorGap

/-! Conversion between weighted coordinate convergence and the exact norm
appearing in the flat exterior Bochner inequality. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace ADMath.FiberGaugeEnergy
open ProjectiveCurvature ChartGreen KahlerChern MatrixBochner MatrixExteriorBochner
open ChernJointCore ChernWeightedExhaustion AffineJointCore MollifierL2
variable {s q r : ℕ}

def Gram (G : Gauge s q r) (H : Metric s q) : Prop :=
  ∀ z i j, H i j z = ∑ k, conj (G k i z) * G k j z

theorem point_gram {G : Gauge s q r} {H : Metric s q} (gram : Gram G H)
    (u v : Forms s q) (J : Faces s) (z : Z s) :
    point H (u J) (v J) z =
      ∑ k, conj (ChernWeightedExhaustion.read G u J k z) * ChernWeightedExhaustion.read G v J k z := by
  have he (i j) := gram z i j
  simp only [point,he,ChernWeightedExhaustion.read,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ i, ∑ k, ∑ j, conj (G k i z*u J i z) * (G k j z*v J j z) := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro j _
      rw [map_mul]; ring
    _ = _ := by
      rw [Finset.sum_comm]; simp only [map_mul]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem scalar_norm (u : Scalar s) (hu : MemLp u 2 volume) : energy u = ‖hu.toLp u‖^2 := by
  have hp : inner (𝕜 := ℂ) (hu.toLp u) (hu.toLp u) = (energy u : ℂ) := by
    rw [MeasureTheory.L2.inner_def,energy,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with z hz
    rw [hz,inner_self_eq_norm_sq_to_K]; norm_cast
  rw [inner_self_eq_norm_sq_to_K] at hp
  apply Complex.ofReal_injective
  simpa using hp.symm

theorem energy_limit {u : Scalar s} (hu : MemLp u 2 volume) {f : ℕ → Scalar s}
    (h : Small (fun n z => f n z-u z)) : Tendsto (fun n => energy (f n)) atTop (𝓝 (energy u)) := by
  have mem (n) : MemLp (f n) 2 volume := by
    have h' : MemLp (fun z => (f n z-u z)+u z) 2 volume := (h.mem n).add hu
    simpa only [sub_add_cancel] using h'
  have hl : Tendsto (fun n => ‖(mem n).toLp (f n) - hu.toLp u‖^2) atTop (𝓝 0) := by
    have eq (n) : energy (fun z => f n z-u z) = ‖(mem n).toLp (f n) - hu.toLp u‖^2 := by
      rw [scalar_norm _ (h.mem n)]
      change ‖((mem n).sub hu).toLp (f n-u)‖^2 = _
      rw [MemLp.toLp_sub]
    simpa only [eq] using h.lim
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hl
  change Tendsto (fun n => Real.sqrt (‖(mem n).toLp (f n) - hu.toLp u‖^2)) atTop (𝓝 (Real.sqrt 0)) at hh
  simp only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] at hh
  have hx : Tendsto (fun n => (mem n).toLp (f n)) atTop (𝓝 (hu.toLp u)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hh
  simpa only [scalar_norm _ (mem _),scalar_norm _ hu] using hx.norm.pow 2

theorem norm_gram {G : Gauge s q r} {H : Metric s q} (gram : Gram G H)
    {u : Forms s q} (hu : L2 G u) :
    normSquare H u = ((∑ J, ∑ k, energy (ChernWeightedExhaustion.read G u J k) : ℝ) : ℂ) := by
  simp only [normSquare,pairing,point_gram gram,Complex.conj_mul',Complex.normSq_eq_norm_sq,
    ←Complex.ofReal_sum,integral_complex_ofReal,Complex.ofReal_inj]
  simp only [←Complex.ofReal_pow,←Complex.ofReal_sum,integral_complex_ofReal,Complex.ofReal_inj]
  exact Finset.sum_congr rfl (fun J _ => integral_finset_sum _ (fun k _ => (hu J k).norm.integrable_sq))

theorem norm_limit {G : Gauge s q r} {H : Metric s q} (gram : Gram G H) {u : Forms s q}
    (hu : L2 G u) {f : ℕ → Forms s q} (h : Vanishes G (fun n => f n-u)) :
    Tendsto (fun n => (normSquare H (f n)).re) atTop (𝓝 (normSquare H u).re) := by
  have sm (J k) : Small (fun n z => ChernWeightedExhaustion.read G (f n) J k z - ChernWeightedExhaustion.read G u J k z) := by
    have e := h J k
    change Small (fun n z => ChernWeightedExhaustion.read G (f n-u) J k z) at e
    simpa only [read_sub] using e
  have mem (n) : L2 G (f n) := by
    intro J k; have a := ((sm J k).mem n).add (hu J k)
    change MemLp (fun z => (_ - ChernWeightedExhaustion.read G u J k z) + ChernWeightedExhaustion.read G u J k z) 2 volume at a
    simpa only [sub_add_cancel] using a
  simp only [norm_gram gram (mem _),norm_gram gram hu,Complex.ofReal_re]
  exact tendsto_finset_sum _ (fun J _ => tendsto_finset_sum _ (fun k _ => energy_limit (hu J k) (sm J k)))

end ADMath.FiberGaugeEnergy
