import ADMath.WeakPolynomial
import ADMath.PolynomialSubmean
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The borderline integrability at infinity of the affine coefficient of
O(B) on projective space. In particular the degree B+1 logarithmic
borderline is excluded, rather than being absorbed in a growth constant. -/
noncomputable section
open MeasureTheory Set Metric Filter MvPolynomial
open scoped Topology
namespace ADMath.WeightedAffineDegree
open ProjectiveCurvature ChartGreen WeakPolynomial
variable {s B : ℕ}

def squareDecay (N : ℕ) (u : Scalar s) (z : Z s) := ‖u z‖^2 / (1+‖z‖)^(2*N)

theorem dim (s : ℕ) : Module.finrank ℝ (Z s) = 2*s := by
  rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,Module.finrank_pi]
  simp

theorem integrable_decay {u : Scalar s} (hu : LocallyIntegrable u volume)
    (h : Integrable (squareDecay (B+s+1) u)) : Integrable (decay (2*(B+s+1)) u) := by
  let N := 2*(B+s+1)
  have dimlt : (Module.finrank ℝ (Z s) : ℝ) < (N:ℝ) := by rw [dim]; dsimp [N]; push_cast; linarith
  have hi : Integrable (fun z : Z s => 1/(1+‖z‖)^N) := by
    convert (integrable_one_add_norm (μ := volume) dimlt) using 1
    ext z
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,one_div]
  have meas : AEStronglyMeasurable (decay N u) volume := by
    unfold decay
    simp only [div_eq_mul_inv]
    exact hu.aestronglyMeasurable.norm.mul ((continuous_const.add continuous_norm).pow N |>.inv₀
      fun z => pow_ne_zero _ (by positivity : (1:ℝ)+‖z‖ ≠ 0)).aestronglyMeasurable
  apply (h.add hi).mono' meas
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold decay; positivity)]
  change ‖u z‖ / _ ≤ ‖u z‖^2 / (1+‖z‖)^N + 1 / _
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [sq_nonneg (‖u z‖-1)]

def scale (m : ℕ) : ℝ := (m:ℝ)+1

theorem scale_one (m : ℕ) : 1 ≤ scale m := by unfold scale; linarith [Nat.cast_nonneg (α := ℝ) m]
theorem scale_pos (m : ℕ) : 0 < scale m := zero_lt_one.trans_le (scale_one m)

theorem inverse_scale : Tendsto (fun m : ℕ => (scale m)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div,scale] using tendsto_one_div_add_atTop_nhds_zero_nat

theorem top_limit (p : Poly s) (y : Z s) :
    Tendsto (fun m : ℕ => eval ((scale m : ℂ) • y) p / (scale m : ℂ)^p.totalDegree)
      atTop (𝓝 (eval y (homogeneousComponent p.totalDegree p))) := by
  let k := p.totalDegree
  let c := fun j => eval y (homogeneousComponent j p)
  let t := fun m : ℕ => (scale m : ℂ)
  have h0 : Tendsto (fun m => (t m)⁻¹) atTop (𝓝 0) := by
    simpa only [t,Function.comp_def,Complex.ofReal_zero,Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto 0).comp inverse_scale
  have term (m j : ℕ) (hj : j ≤ k) :
      t m ^j * c j / (t m)^k = ((t m)⁻¹)^(k-j)*c j := by
    have nz : t m ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos m).ne'
    rw [show (t m)^k = (t m)^j * (t m)^(k-j) by rw [← pow_add, Nat.add_sub_of_le hj]]
    rw [inv_pow]; field_simp [nz]; ring
  have decom (m) : eval (t m • y) p / (t m)^k =
      ∑ j ∈ Finset.range (k+1), ((t m)⁻¹)^(k-j)*c j := by
    conv_lhs => enter [1,2]; rw [←sum_homogeneousComponent p]
    rw [map_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    change eval (fun i => t m * y i) _ / (t m)^k = _
    rw [SphereMoments.eval_scale (homogeneousComponent_isHomogeneous j p)]
    exact term m j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have lim := tendsto_finset_sum (Finset.range (k+1)) (fun j _ => (h0.pow (k-j)).mul_const (c j))
  have at0 : (∑ j ∈ Finset.range (k+1), (0:ℂ)^(k-j)*c j) = c k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j hj ne
      have pos : k-j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [pos]
    · simp
  change Tendsto (fun m => eval (t m • y) p / (t m)^k) atTop (𝓝 (c k))
  simp_rw [decom]
  exact at0 ▸ lim

def sampleBall (p : Poly s) (y : Z s) (m : ℕ) : Z s → ℝ :=
  (ball ((scale m : ℂ) • y) (scale m)).indicator
    (fun x => ‖eval x p‖^2/(scale m)^(2*p.totalDegree+2*s))

theorem integral_samples {p : Poly s} (h : Integrable (squareDecay (B+s+1) (fun z => eval z p)))
    (hk : B < p.totalDegree) (y : Z s) :
    Tendsto (fun m => ∫ x, sampleBall p y m x) atTop (𝓝 0) := by
  let N := B+s+1
  let L := 2*p.totalDegree+2*s
  let C := (2+‖y‖)^(2*N)
  have expLe : 2*N ≤ L := by dsimp [N,L]; omega
  have expPos : 0 < L := by dsimp [L]; omega
  have meas (m : ℕ) : AEStronglyMeasurable (sampleBall p y m) volume :=
    (((PolynomialSubmean.polynomial_continuous p).norm.pow 2).div_const _).aestronglyMeasurable.indicator
      isOpen_ball.measurableSet
  have nonneg (m) (x : Z s) : 0 ≤ sampleBall p y m x := by
    unfold sampleBall
    exact indicator_nonneg (fun x _ => div_nonneg (sq_nonneg _) (pow_nonneg (scale_pos _).le _)) _
  have bound (m) : ∀ᵐ x, ‖sampleBall p y m x‖ ≤ C*squareDecay N (fun z => eval z p) x := by
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg m x)]
    unfold sampleBall
    by_cases hx : x ∈ ball ((scale m:ℂ) • y) (scale m)
    · rw [indicator_of_mem hx]
      have near : dist x ((scale m:ℂ) • y) < scale m := mem_ball.mp hx
      have yn : ‖((scale m:ℂ) • y)‖ = scale m*‖y‖ := by
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos _)]
      have xn := dist_triangle x ((scale m:ℂ) • y) 0
      rw [dist_zero_right,dist_zero_right] at xn
      rw [yn] at xn
      have base : 1+‖x‖ ≤ (2+‖y‖)*scale m := by nlinarith [scale_one m]
      have denom : (1+‖x‖)^(2*N) ≤ C*(scale m)^L := calc
        _ ≤ ((2+‖y‖)*scale m)^(2*N) := pow_le_pow_left₀ (by positivity) base _
        _ = C*(scale m)^(2*N) := mul_pow .. 
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (scale_one m) expLe)
          (by dsimp [C]; positivity)
      unfold squareDecay
      rw [←mul_div_assoc]
      apply (div_le_div_iff₀ (pow_pos (scale_pos _) _) (pow_pos (by positivity) _)).mpr
      calc
        _ ≤ ‖eval x p‖^2 * (C*(scale m)^L) := mul_le_mul_of_nonneg_left denom (sq_nonneg _)
        _ = _ := by ring
    · rw [indicator_of_not_mem hx]; unfold squareDecay; dsimp [C]; positivity
  have lim (x : Z s) : Tendsto (fun m => sampleBall p y m x) atTop (𝓝 0) := by
    have hlim := ((inverse_scale.pow L).const_mul (‖eval x p‖^2))
    rw [zero_pow expPos.ne',mul_zero] at hlim
    apply squeeze_zero (fun m => nonneg m x) _ hlim
    intro m
    rw [inv_pow,←div_eq_mul_inv]
    unfold sampleBall
    by_cases hx : x ∈ ball ((scale m:ℂ) • y) (scale m)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_not_mem hx]; exact div_nonneg (sq_nonneg _) (pow_nonneg (scale_pos _).le _)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (f := fun _ : Z s => (0:ℝ)) (fun x => C*squareDecay N (fun z => eval z p) x)
    meas (h.const_mul C) bound (Eventually.of_forall lim)

theorem sample_submean (p : Poly s) (y : Z s) (m : ℕ) :
    ‖eval ((scale m:ℂ) • y) p / (scale m:ℂ)^p.totalDegree‖^2 *
        volume.real (ball (0:Z s) 1) ≤ ∫ x, sampleBall p y m x := by
  let z := (scale m:ℂ) • y
  let t := scale m
  have ht : 0 < t := scale_pos m
  have mv : volume.real (ball z t) = t^(2*s)* volume.real (ball (0:Z s) 1) := by
    rw [Measure.real,Measure.addHaar_ball_of_pos volume z ht,dim,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht.le _),Measure.real]
  have h := PolynomialSubmean.submean p z t
  rw [mv] at h
  rw [sampleBall,integral_indicator isOpen_ball.measurableSet,integral_div,norm_div,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_pow]
  change _ ≤ (∫ x in ball z t, ‖eval x p‖^2)/t^(2*p.totalDegree+2*s)
  apply (le_div_iff₀ (pow_pos ht _)).mpr
  convert h using 1
  rw [pow_add,Nat.mul_comm 2 p.totalDegree,pow_mul]
  change ‖eval z p‖^2 / (t^p.totalDegree)^2 * _ * ((t^p.totalDegree)^2 * _) = _
  field_simp; ring

theorem degree_le {p : Poly s}
    (h : Integrable (squareDecay (B+s+1) (fun z => eval z p))) : p.totalDegree ≤ B := by
  by_contra! hk
  have topZero : homogeneousComponent p.totalDegree p = 0 := by
    apply MvPolynomial.funext
    intro y
    have lim := ((top_limit p y).norm.pow 2).mul_const (volume.real (ball (0:Z s) 1))
    have le := le_of_tendsto_of_tendsto' lim (integral_samples h hk y) (sample_submean p y)
    have Vpos : 0 < volume.real (ball (0:Z s) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
    rw [map_zero]
    apply norm_eq_zero.mp
    by_contra! hn
    exact (not_lt_of_ge le) (mul_pos (sq_pos_of_ne_zero hn) Vpos)
  have lt : p.support.sup (fun a => a.degree) < p.totalDegree := by
    apply (Finset.sup_lt_iff (by omega : 0 < p.totalDegree)).mpr
    intro a ha
    refine lt_of_le_of_ne (le_totalDegree ha) ?_
    intro he
    have hc := congrArg (coeff a) topZero
    rw [coeff_homogeneousComponent,if_pos he,coeff_zero] at hc
    exact (mem_support_iff.mp ha) hc
  exact Nat.lt_irrefl _ lt

#print axioms degree_le
end ADMath.WeightedAffineDegree
