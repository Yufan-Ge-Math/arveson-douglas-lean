import ADMath.RayAtlasBounds
import ADMath.CompactCommutators

/-! The homogeneous Arveson--Douglas estimate for the prescribed completed
Drury--Arveson quotient. All intermediate analytic estimates in the proof
are instantiated with the physical resolution and its maximal operators. -/
noncomputable section
namespace ADMath.VerifiedHomogeneous

theorem projective_estimate : RayGlobalReduction.ProjectiveEstimate := fun s D _ =>
  FiniteAtlasCorrection.projective_of_charts (RayAtlasBounds.bounds s D)

theorem weighted_division : WeightedDivision.UniversalLift := fun s _ _ graded =>
  WeakWeightedDivision.lift_of_weak (RayGlobalReduction.weak_lift graded (projective_estimate s))

theorem gradient : UniversalGradient :=
  WeightedDivision.gradient_of_universalLift weighted_division

theorem paper : PaperTheorem := RayGlobalReduction.paper_of_projectiveEstimate projective_estimate

#print axioms projective_estimate
#print axioms weighted_division
#print axioms gradient
#print axioms paper
end ADMath.VerifiedHomogeneous
