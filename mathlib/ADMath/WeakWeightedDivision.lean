import ADMath.WeakProjectiveSections
import ADMath.ProjectiveProbabilityGreen
import ADMath.ResolutionTensors
import ADMath.WeightedDivision

/-! Recover polynomial division, with exactly the original physical norm and
constant, from a weak division on the single affine chart of full measure. -/
noncomputable section
open MeasureTheory MvPolynomial
open scoped ADMath.ProjectiveMeasure
namespace ADMath.WeakWeightedDivision
open ChartGreen ProjectiveCurvature ProjectiveMeasure ProjectiveAtlas MovingTensorNorm
open SphereMoments SphereLift ProjectiveChartTransport WeakProjectiveSections WeightedDivision
variable {s k D B : ℕ}

/-- Evaluate the physical moving norm on an arbitrary affine coefficient tuple,
after normalizing the line to a unit representative. -/
def fiber (D B : ℕ) (f : Fin k → Poly (s+1)) (r : ℝ) (z : Z s) (v : Fin k → ℂ) : ℝ :=
  ∑ w, ‖TensorMetric.power (TensorMetric.transverse (coord (affineUnit z)) r)
    (fun a => ∑ l, ((‖affineVec z‖⁻¹:ℝ):ℂ)^B * v l * TensorDerivative.tensor D (f l) a) w‖^2

theorem unit_eval {a : Poly (s+1)} (ha : a.IsHomogeneous B) (z : Z s) :
    eval (coord (affineUnit z)) a =
      ((‖affineVec z‖⁻¹:ℝ):ℂ)^B * eval z (AffineChart.restrict s a) := by
  rw [ResolutionTensors.chart_eval]
  change eval (fun i => ((‖affineVec z‖⁻¹:ℝ):ℂ)*ResolutionTensors.point z i) a = _
  exact eval_scale ha _ _

theorem chart_energy (D : ℕ) (f a : Fin k → Poly (s+1)) (ha : ∀ l, (a l).IsHomogeneous B)
    (r : ℝ) (z : Z s) : descend (energy D f a r) (affine z) =
      fiber D B f r z (fun l => eval z (AffineChart.restrict s (a l))) := by
  rw [affine,descend_hopf (phase_energy D f a ha r)]
  have fr : TensorDerivative.frozen D f a (coord (affineUnit z)) = fun b =>
      ∑ l, ((‖affineVec z‖⁻¹:ℝ):ℂ)^B * eval z (AffineChart.restrict s (a l)) *
        TensorDerivative.tensor D (f l) b := by
    funext b; simp only [TensorDerivative.frozen,unit_eval (ha _)]
  simp only [WeightedDivision.energy,fr,fiber]

/-- The affine-chart output of the weak downward correction. Every datum and
coefficient uses its physical Fubini–Study weight. -/
structure WeakLiftAt (f : Fin k → Poly (s+1)) (D B : ℕ) (r C : ℝ) (h : Poly (s+1)) where
  coeff : Fin k → Scalar s
  closed : ∀ i, WeakDolbeault.Closed (coeff i)
  squareIntegrable : ∀ i, Integrable (lineSquare B (coeff i)) (chartMeasure s)
  augment : ∀ᵐ z ∂volume, eval z (AffineChart.restrict s h) =
    ∑ i, eval z (AffineChart.restrict s (f i)) * coeff i z
  estimate : (∫ z, fiber D B f r z (fun i => coeff i z) ∂chartMeasure s) ≤
    C*(∫ x, descend (valueSq h) x ∂projectiveVolume s)

theorem recover {f : Fin k → Poly (s+1)} (hf : ∀ i, (f i).IsHomogeneous D)
    {h : Poly (s+1)} (hh : h.IsHomogeneous (D+B)) {r C : ℝ} (w : WeakLiftAt f D B r C h) :
    ∃ a : Fin k → Poly (s+1), (∀ i, (a i).IsHomogeneous B) ∧ h = ∑ i, f i*a i ∧
      (∫ x, descend (energy D f a r) x ∂projectiveVolume s) ≤
        C*(∫ x, descend (valueSq h) x ∂projectiveVolume s) := by
  classical
  choose a ha rep using fun i => (homogeneous_representative (w.closed i) (w.squareIntegrable i)).exists
  have common : ∀ᵐ z ∂volume, ∀ i, eval z (AffineChart.restrict s (a i)) = w.coeff i z :=
    ae_all_iff.mpr rep
  refine ⟨a,ha,AffineChart.restrict_injective_homogeneous hh
    (IsHomogeneous.sum _ _ _ (fun i _ => (hf i).mul (ha i))) (polynomial_eq_of_ae ?_),?_⟩
  · filter_upwards [common,w.augment] with z hz aug
    simpa only [map_sum,map_mul,hz] using aug
  · have h := (affine_preserving s).integral_comp (ProjectiveProbabilityGreen.affine_embedding s)
        (descend (energy D f a r))
    rw [←h]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) w.estimate
    have mass : chartMeasure s ≪ volume := withDensity_absolutelyContinuous .. 
    filter_upwards [mass.ae_le common] with z hz
    rw [chart_energy D f a ha]
    simp only [hz]

def WeakLift (I : Ideal (Poly (s+1))) : Prop :=
  ∃ (A k K : ℕ) (R C : ℝ) (f : Fin k → Poly (s+1)), 0 < R ∧ 0 ≤ C ∧
    (∀ i, f i ∈ I ∧ (f i).IsHomogeneous (A+1)) ∧
    ∀ B ≥ K, ∀ h ∈ I, h.IsHomogeneous (A+1+B) →
      Nonempty (WeakLiftAt f (A+1) B (R/Real.sqrt ((A:ℝ)+B+1)) C h)

theorem lift_of_weak {I : Ideal (Poly (s+1))} (H : WeakLift I) : Lift I := by
  obtain ⟨A,k,K,R,C,f,hR,hC,hf,divide⟩ := H
  refine ⟨A,k,K,R,C,f,hR,hC,hf,?_⟩
  intro B hB h hi hh
  exact recover (fun i => (hf i).2) hh (divide B hB h hi hh).some

theorem paper_of_weakLift
    (H : ∀ (s : ℕ) (I : Ideal (Poly (s+1))), I ≠ ⊤ → GradedIdeal I → WeakLift I) :
    PaperTheorem :=
  paper_of_weightedDivision (fun s I proper graded => lift_of_weak (H s I proper graded))

#print axioms recover
#print axioms paper_of_weakLift
end ADMath.WeakWeightedDivision
