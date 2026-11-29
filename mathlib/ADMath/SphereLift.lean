import ADMath.FischerIdentity

/-! The differentiated estimate obtained by integrating on the unit sphere.
All moment factors here come from the proved polynomial identity. -/
noncomputable section
open MeasureTheory Set Metric MvPolynomial
open scoped BigOperators Real ENNReal
namespace ADMath.SphereLift
open SphereMoments FischerIdentity

local instance (s : ℕ) : MeasurableSpace (Space s) := borel (Space s)
local instance (s : ℕ) : BorelSpace (Space s) := ⟨rfl⟩

abbrev Surface (s : ℕ) := sphere (0:Space s) 1

def surface (s : ℕ) : Measure (Surface s) := (volume : Measure (Space s)).toSphere

def probability (s : ℕ) : Measure (Surface s) := ((surface s) univ)⁻¹ • surface s

instance (s : ℕ) : IsProbabilityMeasure (probability s) where
  measure_univ := by
    have pos : 0 < (surface s) univ := by
      rw [surface,Measure.toSphere_apply_univ]
      apply ENNReal.mul_pos
      · exact_mod_cast (Module.finrank_pos (R := ℝ) (M := Space s)).ne'
      · exact (Metric.measure_ball_pos (volume : Measure (Space s)) 0 zero_lt_one).ne'
    have top : (surface s) univ ≠ ∞ := measure_ne_top (volume : Measure (Space s)).toSphere _
    simpa only [probability,Measure.smul_apply,smul_eq_mul] using ENNReal.inv_mul_cancel pos.ne' top

def valueSq {s : ℕ} (p : Poly (s+1)) (x : Surface s) : ℝ :=
  ‖eval (fun l => (x:Space s) l) p‖^2

theorem integrable_valueSq {s : ℕ} (p : Poly (s+1)) : Integrable (valueSq p) (probability s) := by
  have coord (l : Fin (s+1)) : Continuous (fun x : Surface s => (x:Space s) l) :=
    ((continuous_apply l).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (s+1) => ℂ)).continuous).comp continuous_subtype_val
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  apply Continuous.pow (Continuous.norm _) 2
  simp_rw [eval_eq']
  exact continuous_finset_sum _ fun a _ => continuous_const.mul (continuous_finset_prod _ fun i _ => (coord i).pow _)

/-- From the pointwise tensor estimate and the integrated weighted lift,
one obtains the Fischer estimate on the actual generator derivatives. -/
theorem integrated_bound {s k n A B : ℕ} (deg : A+B=n)
    (h : Poly (s+1)) (hh : h.IsHomogeneous (n+1)) (f a : Fin k → Poly (s+1))
    (hf : ∀ l, (f l).IsHomogeneous (A+1)) (ha : ∀ l, (a l).IsHomogeneous B)
    (u : Surface s → ℝ) (uint : Integrable u (probability s))
    {D C R : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (pointwise : ∀ x, (∑ i, valueSq (generatorDerivative f a i) x) ≤
      (D^2 / (R / Real.sqrt ((n:ℝ)+1))^2) * u x)
    (lift : (∫ x, u x ∂probability s) ≤ C * ∫ x, valueSq h x ∂probability s) :
    (∑ i, fischerSq (generatorDerivative f a i)) ≤ (D^2 / R^2 * C) * fischerSq h := by
  have hg (i : Fin (s+1)) : (generatorDerivative f a i).IsHomogeneous n := by
    apply IsHomogeneous.sum
    intro l _
    have dg : (pderiv i (f l)).IsHomogeneous A := by simpa using (hf l).pderiv (i := i)
    exact deg ▸ dg.mul (ha l)
  have moment {k : ℕ} {p : Poly (s+1)} (hp : p.IsHomogeneous k) :
      fischerSq p = IntegratedLift.sphereFactor s k * ∫ x, valueSq p x ∂probability s :=
    homogeneous_sphere_average hp
  have hint (i : Fin (s+1)) := integrable_valueSq (generatorDerivative f a i)
  exact IntegratedLift.integrated_generator_bound (probability s) h f a
    (fun x => ∑ i, valueSq (generatorDerivative f a i) x) u (valueSq h)
    (integrable_finset_sum _ (fun i _ => hint i)) uint hR hC pointwise lift
    (by rw [integral_finset_sum _ (fun i _ => hint i),Finset.mul_sum];
        exact Finset.sum_congr rfl (fun i _ => moment (hg i)))
    (moment hh) (fun x => sq_nonneg _)

#print axioms integrated_bound
end ADMath.SphereLift
