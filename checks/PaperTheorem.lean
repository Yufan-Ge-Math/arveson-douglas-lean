import ADMath
import ADMath.PaperStatement

/-! Kernel acceptance test for the unconditional Hilbert-space statement.
The implications are positive controls. The final declaration must
also compile before the full manuscript can pass this test. -/

example : ADMath.UniversalEndpoint → ADMath.PaperTheorem := ADMath.paper_of_endpoint
example : ADMath.UniversalGradient → ADMath.PaperTheorem := ADMath.paper_of_gradient
example : ADMath.WeightedDivision.UniversalLift → ADMath.PaperTheorem :=
  ADMath.WeightedDivision.paper_of_weightedDivision

example (h : ∀ (s : ℕ) (I : Ideal (ADMath.Poly (s+1))),
    I ≠ ⊤ → ADMath.GradedIdeal I → ADMath.SectionLift.AnalyticLift I) : ADMath.PaperTheorem :=
  ADMath.SectionLift.paper_of_analyticLift h

example (h : ∀ (s : ℕ) (I : Ideal (ADMath.Poly (s+1))),
    I ≠ ⊤ → ADMath.GradedIdeal I → ADMath.WeakWeightedDivision.WeakLift I) :
    ADMath.PaperTheorem := ADMath.WeakWeightedDivision.paper_of_weakLift h

example : ADMath.RayGlobalReduction.ProjectiveEstimate → ADMath.PaperTheorem :=
  ADMath.RayGlobalReduction.paper_of_projectiveEstimate

theorem verifiedPaperTheorem : ADMath.PaperTheorem := ADMath.VerifiedHomogeneous.paper
