import ADMath.WeakPolynomial
import Mathlib.MeasureTheory.Function.L2Space

/-! The normalized compact affine mollifiers are contractions on L² and
converge in L². We pass from differentiation almost everywhere to strong
convergence by the parallelogram identity and dominated convergence. -/
noncomputable section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Convolution Topology
namespace ADMath.MollifierL2
open ProjectiveCurvature ChartGreen WeakDolbeault WeakPolynomial
variable {s : ℕ}
def moll (n : ℕ) (u : Scalar s) := regularize u (kernel s n)
def energy (u : Scalar s) := ∫ z, ‖u z‖^2
private def avg (n : ℕ) (f : Z s → ℝ) :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] (bump s n).normed volume

theorem square_bound (n : ℕ) {u : Scalar s} (hu : MemLp u 2 volume) (z : Z s) :
    ‖moll n u z‖^2 ≤ avg n (fun y => ‖u y‖^2) z := by
  let k := (bump s n).normed volume
  let d := ‖moll n u z‖
  have kpos (y) : 0 ≤ k y := (bump s n).nonneg_normed y
  have h₁ : Integrable (fun y => ‖u y‖ * k (z-y)) :=
    (bump s n).hasCompactSupport_normed.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      (hu.norm.locallyIntegrable (by norm_num)) (bump s n).continuous_normed z
  have h₂ : Integrable (fun y => ‖u y‖^2 * k (z-y)) :=
    (bump s n).hasCompactSupport_normed.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
      hu.norm.integrable_sq.locallyIntegrable (bump s n).continuous_normed z
  have h₀ : Integrable (fun y => k (z-y)) := (bump s n).integrable_normed.comp_sub_left z
  have mass : (∫ y, k (z-y)) = 1 := (integral_sub_left_eq_self k volume z).trans
    (bump s n).integral_normed
  have le : d ≤ ∫ y, ‖u y‖ * k (z-y) := by
    have h := norm_integral_le_integral_norm (μ := volume) (fun y => u y * kernel s n (z-y))
    simpa only [norm_mul,kernel,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((bump s n).nonneg_normed _)] using h
  have bound := integral_mono (h₁.const_mul (2*d)) (h₂.add (h₀.const_mul (d^2))) (fun y =>
    show (2*d)*(‖u y‖*k (z-y)) ≤ ‖u y‖^2*k (z-y) + d^2*k (z-y) by
      nlinarith only [mul_nonneg (sq_nonneg (‖u y‖-d)) (kpos (z-y))])
  simp only [Pi.add_apply,integral_add h₂ (h₀.const_mul (d^2)),integral_const_mul,mass,mul_one] at bound
  change d^2 ≤ ∫ y, ‖u y‖^2 * k (z-y)
  nlinarith only [bound,mul_le_mul_of_nonneg_left le (show 0 ≤ 2*d by dsimp [d]; positivity)]

theorem mem_contraction (n : ℕ) {u : Scalar s} (hu : MemLp u 2 volume) :
    MemLp (moll n u) 2 volume ∧ energy (moll n u) ≤ energy u := by
  let f := fun z => ‖u z‖^2
  have hi : Integrable f := hu.norm.integrable_sq
  have hk := (bump s n).integrable_normed (μ := volume)
  have hm := (diff_regularize (hu.locallyIntegrable (by norm_num))
    (kernel_smooth s n) (kernel_compact s n)).continuous
  have hav : Integrable (avg n f) := hi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hk
  have hmem : MemLp (moll n u) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    apply hav.mono' (hm.norm.pow 2).aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    change ‖‖moll n u z‖^2‖ ≤ avg n f z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖moll n u z‖)]
    exact square_bound n hu z
  refine ⟨hmem,?_⟩
  have eq : (∫ z, avg n f z) = energy u := by
    have h := integral_convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) hi hk
    simpa only [ContDiffBump.integral_normed,mul_apply',mul_one] using h
  exact (integral_mono hmem.norm.integrable_sq hav (square_bound n hu)).trans_eq eq

/-- Strong convergence of the actual approximate identity on all complex L²
functions, including unbounded measurable inputs. -/
theorem strong {u : Scalar s} (hu : MemLp u 2 volume) :
    Tendsto (fun n => energy (fun z => moll n u z - u z)) atTop (𝓝 0) := by
  let f := fun n z => moll n u z
  let g := fun z => 4*‖u z‖^2
  let t := fun n z => min (‖f n z+u z‖^2) (g z)
  have hi : Integrable g := hu.norm.integrable_sq.const_mul 4
  have hm (n) := (mem_contraction n hu).1
  have ht (n) : AEStronglyMeasurable (t n) volume :=
    ((((hm n).1.add hu.1).norm.pow 2).aemeasurable.min hi.aemeasurable).aestronglyMeasurable
  have bound (n z) : ‖t n z‖ ≤ g z := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ t n z by dsimp [t,g]; positivity)]
    exact min_le_right _ _
  have hit (n) : Integrable (t n) := hi.mono' (ht n) (ae_of_all _ (bound n))
  have hc := kernel_converges (hu.locallyIntegrable (by norm_num))
  have htend : Tendsto (fun n => ∫ z, t n z) atTop (𝓝 (∫ z, g z)) := by
    apply tendsto_integral_of_dominated_convergence g ht hi (fun n => ae_of_all _ (bound n))
    filter_upwards [hc] with z hz
    have hh : ‖u z + u z‖^2 = g z := by
      rw [← two_smul ℝ (u z),norm_smul]
      norm_num [g]; ring
    simpa only [hh,min_self] using
      (((hz.add_const (u z)).norm.pow 2).min (tendsto_const_nhds (x := g z)))
  have ctl (n) : energy (fun z => f n z-u z) + (∫ z, t n z) ≤ ∫ z, g z := by
    have hf := ((hm n).sub hu).norm.integrable_sq
    have hf' := (hm n).norm.integrable_sq
    have hu' := hu.norm.integrable_sq
    have hle := integral_mono (hf.add (hit n)) ((hf'.const_mul 2).add (hu'.const_mul 2))
      (fun z => show ‖f n z - u z‖^2 + t n z ≤ 2*‖f n z‖^2+2*‖u z‖^2 by
        have par := parallelogram_law_with_norm ℂ (f n z) (u z)
        have le : t n z ≤ ‖f n z + u z‖^2 := min_le_left _ _
        nlinarith only [par,le])
    unfold energy
    simp only [Pi.add_apply] at hle
    rw [integral_add hf (hit n),integral_add (hf'.const_mul 2) (hu'.const_mul 2)] at hle
    simp only [integral_const_mul] at hle
    rw [show (∫ z, g z) = 4 * (∫ z, ‖u z‖^2) from integral_const_mul ..]
    have contract := (mem_contraction n hu).2
    change (∫ z, ‖f n z‖^2) ≤ ∫ z, ‖u z‖^2 at contract
    change (∫ z, ‖f n z-u z‖^2) + (∫ z, t n z) ≤ 2*(∫ z, ‖f n z‖^2) +2*(∫ z, ‖u z‖^2) at hle
    linarith only [hle,contract]
  have lim := (tendsto_const_nhds (x := ∫ z, g z)).sub htend
  rw [sub_self] at lim
  exact squeeze_zero (fun n => integral_nonneg (fun z => sq_nonneg _))
    (fun n => le_sub_iff_add_le.mpr (ctl n)) lim

#print axioms strong
end ADMath.MollifierL2
