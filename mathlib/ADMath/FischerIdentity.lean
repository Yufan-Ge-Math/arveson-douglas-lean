import ADMath.GaussianFischer
import Mathlib.MeasureTheory.Integral.Average

/-! The normalized sphere integral of a homogeneous polynomial is its Fischer
square norm divided by the sphere moment factor. -/
noncomputable section
open MeasureTheory Set Metric MvPolynomial
open scoped BigOperators Real NNReal ComplexConjugate
namespace ADMath.FischerIdentity
open SphereMoments GaussianFischer

def density {d : ℕ} (z : Fin d → ℂ) : ℝ := ∏ i, Real.exp (-‖z i‖^2)

def mon {d : ℕ} (a : Exponent d) (z : Fin d → ℂ) : ℂ := ∏ i, z i ^ a i

theorem productMixed_eq {d : ℕ} (a b : Exponent d) (z : Fin d → ℂ) :
    productMixed a b z = mon a z * conj (mon b z) * (density z : ℂ) := by
  simp only [productMixed,mixed,mon,density,Finset.prod_mul_distrib,map_prod,Complex.ofReal_prod]

theorem gaussian_fischer {d : ℕ} (p : Poly d) :
    (∫ z : Fin d → ℂ, ‖eval z p‖^2*density z) = discArea^d*fischerSq p := by
  classical
  let T (a b : Exponent d) (z : Fin d → ℂ) := (p.coeff a * conj (p.coeff b)) * productMixed a b z
  have ht (a b : Exponent d) : Integrable (T a b) :=
    (product_mixed_integrable a b).const_mul _
  have pint (a b : Exponent d) : (∫ z, T a b z) =
      if a=b then (p.coeff a*conj (p.coeff a))*((discArea^d * multiFactorial a : ℝ):ℂ) else 0 := by
    unfold T
    rw [integral_const_mul,product_mixed]
    split_ifs with h
    · subst b; rfl
    · exact mul_zero _
  have point (z : Fin d → ℂ) : ((‖eval z p‖^2*density z:ℝ):ℂ) =
      ∑ a ∈ p.support, ∑ b ∈ p.support, T a b z := by
    rw [Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj,eval_eq',map_sum,Finset.sum_mul]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [T,productMixed_eq,mon,map_mul]
    ring
  apply Complex.ofReal_injective
  calc
    _ = ∫ z : Fin d → ℂ, ((‖eval z p‖^2*density z:ℝ):ℂ) :=
      (integral_ofReal (f := fun z : Fin d → ℂ => ‖eval z p‖^2*density z)).symm
    _ = ∑ a ∈ p.support, ∑ b ∈ p.support, ∫ z, T a b z := by
      simp_rw [point]
      rw [integral_finset_sum _ (fun a _ => integrable_finset_sum _ (fun b _ => ht a b))]
      apply Finset.sum_congr rfl
      intro a _
      exact integral_finset_sum _ (fun b _ => ht a b)
    _ = _ := by
      simp_rw [pint]
      simp only [Finset.sum_ite_eq,Complex.mul_conj]
      unfold fischerSq
      simp only [Finset.mul_sum,Complex.ofReal_sum,Complex.ofReal_mul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [if_pos ha]
      push_cast
      ring

local instance (s : ℕ) : MeasurableSpace (Space s) := borel (Space s)
local instance (s : ℕ) : BorelSpace (Space s) := ⟨rfl⟩

theorem transfer (s : ℕ) : ∃ c : ℝ, ∀ q : (Fin (s+1) → ℂ) → ℝ,
    (∫ x : Space s, q (fun i => x i)) = c * ∫ z, q z := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (s+1) => ℂ)
  let ν := Measure.map e (volume : Measure (Space s))
  letI : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map _
  let m := e.toHomeomorph.toMeasurableEquiv
  have mp : MeasurePreserving m (volume : Measure (Space s)) ν := m.measurable.measurePreserving _
  refine ⟨Measure.addHaarScalarFactor ν volume,fun q => ?_⟩
  calc
    _ = ∫ z, q z ∂ν := mp.integral_comp' q
    _ = _ := by
      conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul ν volume,integral_smul_nnreal_measure]
      rfl

theorem density_space {s : ℕ} (x : Space s) :
    density (fun i => x i) = Real.exp (-‖x‖^2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [density,← Real.exp_sum,Finset.sum_neg_distrib]

theorem gaussian_ratio {s : ℕ} (p : Poly (s+1)) :
    (∫ x : Space s, ‖eval (fun l => x l) p‖^2*Real.exp (-‖x‖^2)) = fischerSq p *
      (∫ x : Space s, Real.exp (-‖x‖^2)) := by
  obtain ⟨c,ht⟩ := transfer s
  have h := ht (fun z => ‖eval z p‖^2*density z)
  have h₀ := ht density
  conv_lhs at h => simp only [density_space]
  conv_lhs at h₀ => simp only [density_space]
  have m (d : ℕ) : (∫ z : Fin d → ℂ, density z) = discArea^d := by
    unfold density
    rw [integral_fintype_prod_eq_pow (Fin d) (fun z : ℂ => Real.exp (-‖z‖^2))]
    simp only [Fintype.card_fin]
    congr 1
    simpa using scalar_even_gaussian 0
  rw [h,h₀,gaussian_fischer,m]; ring

/-- The Fischer sphere identity for the actual unit sphere in complex Euclidean
space, with surface measure normalized to total mass one. -/
theorem homogeneous_sphere_average {s n : ℕ} {p : Poly (s+1)} (hp : p.IsHomogeneous n) :
    fischerSq p = IntegratedLift.sphereFactor s n *
      ⨍ ξ : sphere (0:Space s) 1, ‖eval (fun l => (ξ:Space s) l) p‖^2
        ∂(volume : Measure (Space s)).toSphere := by
  let μ := (volume : Measure (Space s)).toSphere
  have dim : Module.finrank ℝ (Space s) = 2*(s+1) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (Space s),Complex.finrank_real_complex,finrank_euclideanSpace_fin]
  have one := gaussian_sphere (volume : Measure (Space s)) (n := 0) dim (fun _ => 1) (by simp)
  simp only [one_mul,zero_add,integral_const,smul_eq_mul,mul_one] at one
  have compare := (polynomial_gaussian_sphere p hp).symm.trans (gaussian_ratio p)
  rw [one] at compare
  change (∫ ξ : sphere (0:Space s) 1, ‖eval (fun l => (ξ:Space s) l) p‖^2 ∂μ) *
      ((n+s).factorial/2 : ℝ) = fischerSq p*(μ.real univ*(s.factorial/2 : ℝ)) at compare
  have μpos : 0 < μ.real univ := by
    unfold μ
    rw [Measure.toSphere_real_apply_univ,dim]
    exact mul_pos (by positivity) (ENNReal.toReal_pos
      (Metric.measure_ball_pos (volume : Measure (Space s)) 0 zero_lt_one).ne' measure_ball_lt_top.ne)
  change fischerSq p = _ * average μ _
  rw [average_eq,smul_eq_mul]
  unfold IntegratedLift.sphereFactor
  field_simp [μpos.ne',show (s.factorial:ℝ) ≠ 0 by positivity]
  linarith only [compare]

#print axioms gaussian_fischer
#print axioms homogeneous_sphere_average
end ADMath.FischerIdentity
