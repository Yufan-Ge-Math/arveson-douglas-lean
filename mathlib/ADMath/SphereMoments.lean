import ADMath.IntegratedLift
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Gaussian and sphere moments in the normalization used for the Fischer norm. -/
noncomputable section
open MeasureTheory Set Metric MvPolynomial
open scoped BigOperators Real NNReal
namespace ADMath.SphereMoments

/-- The radial integral of the Gaussian in even real dimension. -/
theorem radial_gaussian (k : ℕ) :
    (∫ r : ℝ in Ioi 0, r^(2*k+1) * Real.exp (-r^2)) = k.factorial/2 := by
  have h := integral_comp_rpow_Ioi_of_pos (g := fun t : ℝ => t^k * Real.exp (-t))
    (show 0 < (2:ℝ) by norm_num)
  simp only [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,Real.rpow_two,smul_eq_mul] at h
  have gamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k:ℝ)+1) (r := 1)
    (by positivity) zero_lt_one
  simp only [add_sub_cancel_right,Real.rpow_natCast,one_mul,Real.one_rpow,one_div_one,
    Real.Gamma_nat_eq_factorial] at gamma
  have factor (x : ℝ) : 2*x * ((x^2)^k * Real.exp (-(x^2))) =
      2*(x^(2*k+1)*Real.exp (-(x^2))) := by rw [← pow_mul, pow_succ]; ring
  simp_rw [factor] at h
  rw [integral_const_mul,gamma] at h
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]

/-- Polar integration of a positively homogeneous function against a radial
factor, using the surface measure obtained from actual additive Haar measure. -/
theorem polar_homogeneous (μ : Measure E) [μ.IsAddHaarMeasure] (q : E → ℝ) (k : ℕ)
    (hom : ∀ (r : ℝ), 0 < r → ∀ x, q (r • x) = r^k*q x) (g : ℝ → ℝ) :
    (∫ x, q x * g ‖x‖ ∂μ) = (∫ ξ : sphere (0:E) 1, q ξ ∂μ.toSphere) *
      ∫ r in Ioi (0:ℝ), r^(Module.finrank ℝ E-1)*(r^k*g r) := by
  let e := homeomorphUnitSphereProd E
  let F := fun p : sphere (0:E) 1 × Ioi (0:ℝ) => q p.1 * (p.2.1^k*g p.2.1)
  have eqF (x : ({(0)}ᶜ : Set E)) : q x * g ‖(x:E)‖ = F (e x) := by
    have hx := hom ‖(x:E)‖ (norm_pos_iff.mpr x.property) ((e x).1:E)
    have inv : ‖(x:E)‖ • ((e x).1:E) = (x:E) := by
      change ‖(x:E)‖ • (‖(x:E)‖⁻¹ • (x:E)) = _
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.property),one_smul]
    rw [inv] at hx
    change q x * g ‖(x:E)‖ = q (e x).1 * (‖(x:E)‖^k*g ‖(x:E)‖)
    rw [hx]; ring
  calc
    _ = ∫ x : ({(0)}ᶜ : Set E), q x * g ‖(x:E)‖ ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x : E => q x*g ‖x‖),restrict_compl_singleton]
    _ = ∫ p, F p ∂(μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ E-1))) := by
      simp_rw [eqF]
      exact μ.measurePreserving_homeomorphUnitSphereProd.integral_comp e.measurableEmbedding F
    _ = _ := by
      rw [show (∫ p, F p ∂(μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ E-1)))) = _ from
        integral_prod_mul (fun x : sphere (0:E) 1 => q x) (fun u : Ioi (0:ℝ) => u.1^k*g u.1)]
      congr 1
      simp only [Measure.volumeIoiPow,ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul,integral_subtype_comap measurableSet_Ioi
        (fun x : ℝ => Real.toNNReal (x^(Module.finrank ℝ E-1)) • (x^k*g x))]
      · apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hx.le _),smul_eq_mul]
      · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem gaussian_sphere (μ : Measure E) [μ.IsAddHaarMeasure] {s n : ℕ}
    (dim : Module.finrank ℝ E = 2*(s+1)) (q : E → ℝ)
    (hom : ∀ (r : ℝ), 0 < r → ∀ x, q (r • x) = r^(2*n)*q x) :
    (∫ x, q x * Real.exp (-‖x‖^2) ∂μ) =
      (∫ ξ : sphere (0:E) 1, q ξ ∂μ.toSphere) * ((n+s).factorial/2 : ℝ) := by
  rw [polar_homogeneous μ q _ hom (fun r => Real.exp (-r^2)),← radial_gaussian,dim]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  dsimp only
  rw [← mul_assoc,← pow_add,show 2*(s+1)-1+2*n = 2*(n+s)+1 by omega]

theorem eval_scale {d n : ℕ} {p : Poly d} (hp : p.IsHomogeneous n) (z : Fin d → ℂ) (r : ℂ) :
    eval (fun l => r*z l) p = r^n * eval z p := by
  rw [eval_eq',eval_eq',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have deg : a.degree = n := by simpa only [Finsupp.degree_eq_weight_one] using hp (mem_support_iff.mp ha)
  have sum : (∑ i : Fin d, a i) = a.degree :=
    (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.not_mem_support_iff.mp hi)).symm
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,sum,deg]
  ring

abbrev Space (s : ℕ) := EuclideanSpace ℂ (Fin (s+1))

local instance (s : ℕ) : MeasurableSpace (Space s) := borel (Space s)
local instance (s : ℕ) : BorelSpace (Space s) := ⟨rfl⟩

/-- The true Gaussian integral of a homogeneous polynomial on complex Euclidean
space is exactly its true sphere integral times the radial factorial. -/
theorem polynomial_gaussian_sphere {s n : ℕ} (p : Poly (s+1)) (hp : p.IsHomogeneous n) :
    (∫ x : Space s, ‖eval (fun l => x l) p‖^2 * Real.exp (-‖x‖^2)) =
      (∫ ξ : sphere (0:Space s) 1, ‖eval (fun l => (ξ:Space s) l) p‖^2
        ∂(volume : Measure (Space s)).toSphere) * ((n+s).factorial/2 : ℝ) := by
  apply gaussian_sphere (volume : Measure (Space s))
    (by rw [← Module.finrank_mul_finrank ℝ ℂ (Space s), Complex.finrank_real_complex,finrank_euclideanSpace_fin])
    (fun x => ‖eval (fun l => x l) p‖^2)
  intro r hr x
  change ‖eval (fun l => (r:ℂ)*x l) p‖^2 = r^(2*n)*‖eval (fun l => x l) p‖^2
  rw [eval_scale hp,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_pow,← pow_mul,
    Nat.mul_comm n 2]

#print axioms gaussian_sphere
#print axioms eval_scale
#print axioms polynomial_gaussian_sphere
end ADMath.SphereMoments
