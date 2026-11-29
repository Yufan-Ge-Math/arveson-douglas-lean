import ADMath.ConeSections
import ADMath.WeightedDivision
import ADMath.Descent

/-! Extracting homogeneous polynomial lifts from closed corrected sections.
The estimates are in the prescribed moving tensor norm on projective space. -/
noncomputable section
open Set MeasureTheory MvPolynomial
namespace ADMath.SectionLift
open ConeSections ResolutionTensors ProjectiveMeasure SphereLift SphereMoments WeightedDivision
open scoped ADMath.ProjectiveMeasure
variable {s A B k : ℕ}

def sectionEnergy (D : ℕ) (f : Fin k → Poly (s+1))
    (u : Fin k → Section s B) (r : ℝ) (x : Surface s) : ℝ :=
  ∑ w, ‖TensorMetric.power (TensorMetric.transverse (coord x) r)
    (fun v => ∑ l, (u l).value (coord x) * TensorDerivative.tensor D (f l) v) w‖^2

theorem coord_ne (x : Surface s) : coord x ≠ 0 := by
  intro hx
  have h := coord_unit x
  simp [hx] at h

/-- The zero-form system after downward correction. Holomorphy is tested
by individual antiholomorphic derivatives on one affine chart. -/
structure ClosedSolution (B : ℕ) (f : Fin k → Poly (s+1)) (h : Poly (s+1)) where
  sections : Fin k → Section s B
  realDifferentiable : ∀ l, Differentiable ℝ (chart (sections l))
  closed : ∀ l z i, ProjectiveCurvature.wirtinger true i (chart (sections l)) z = 0
  augment : ∀ z, eval (point z) h = ∑ l, eval (point z) (f l) * chart (sections l) z

/-- No polynomial coefficients, algebraic lift, global growth bound or
equality at infinity are required from the analytic correction. -/
theorem extract (f : Fin k → Poly (s+1)) (hf : ∀ l, (f l).IsHomogeneous (A+1))
    (h : Poly (s+1)) (hh : h.IsHomogeneous (A+1+B)) (u : ClosedSolution B f h) :
    ∃ a : Fin k → Poly (s+1), (∀ l, (a l).IsHomogeneous B) ∧ h = ∑ l, f l*a l ∧
      ∀ r, energy (A+1) f a r = sectionEnergy (A+1) f u.sections r := by
  classical
  choose a ha using fun l => (represents (u.sections l)
    (holomorphic_of_closed (u.realDifferentiable l) (u.closed l))).exists
  refine ⟨a,fun l => (ha l).1,?_,?_⟩
  · apply AffineChart.restrict_injective_homogeneous hh
      (IsHomogeneous.sum _ _ _ (fun l _ => (hf l).mul (ha l).1))
    apply MvPolynomial.funext
    intro z
    rw [chart_eval,chart_eval,map_sum,u.augment]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul]
    exact congrArg (_ * ·) ((ha l).2 (point_ne z)).symm
  · intro r
    funext x
    have he (l) : eval (coord x) (a l) = (u.sections l).value (coord x) := (ha l).2 (coord_ne x)
    have eq : TensorDerivative.frozen (A+1) f a (coord x) =
        (fun v => ∑ l, (u.sections l).value (coord x) * TensorDerivative.tensor (A+1) (f l) v) := by
      funext v; simp only [TensorDerivative.frozen,he]
    simp only [energy,sectionEnergy,eq]

/-- Weighted division stated entirely for closed sections on the cone. -/
def AnalyticLift (I : Ideal (Poly (s+1))) : Prop :=
  ∃ (A k K : ℕ) (R C : ℝ) (f : Fin k → Poly (s+1)),
    0 < R ∧ 0 ≤ C ∧ (∀ l, f l ∈ I ∧ (f l).IsHomogeneous (A+1)) ∧
    ∀ B ≥ K, ∀ h ∈ I, h.IsHomogeneous (A+1+B) →
      ∃ u : ClosedSolution B f h,
        (∫ p, descend (sectionEnergy (A+1) f u.sections (R/Real.sqrt ((A:ℝ)+B+1))) p ∂projectiveVolume s)
        ≤ C * ∫ p, descend (valueSq h) p ∂projectiveVolume s

theorem lift_of_analytic {I : Ideal (Poly (s+1))} (H : AnalyticLift I) : Lift I := by
  obtain ⟨A,k,K,R,C,f,hR,hC,hf,solve⟩ := H
  refine ⟨A,k,K,R,C,f,hR,hC,hf,?_⟩
  intro B hb h hi hh
  obtain ⟨u,bound⟩ := solve B hb h hi hh
  obtain ⟨a,ha,he,eq⟩ := extract f (fun l => (hf l).2) h hh u
  exact ⟨a,ha,he,by rw [eq]; exact bound⟩

#print axioms extract
#print axioms lift_of_analytic

/-- Composition with quantitative downward correction. The input cochains
need not be closed except at the top. The bounds on the cochains and the
vertical inverse use the same scale t, which disappears from the output. -/
theorem polynomial_of_descent
    {E : ℕ → ℕ → Type*} [∀ j q, NormedAddCommGroup (E j q)]
    (D : Descent.AugmentedComplex E ((Fin s → ℂ) → ℂ))
    (f : Fin k → Poly (s+1)) (hf : ∀ l, (f l).IsHomogeneous (A+1))
    (h : Poly (s+1)) (hh : h.IsHomogeneous (A+1+B)) (r : ℝ)
    (sectionOf : E 0 0 → Fin k → Section s B)
    (regular : ∀ x l, Differentiable ℝ (chart (sectionOf x l)))
    (closed : ∀ x, D.vertical 0 0 x = 0 →
      ∀ l z i, ProjectiveCurvature.wirtinger true i (chart (sectionOf x l)) z = 0)
    (aug : ∀ x z, D.augment x z = ∑ l, eval (point z) (f l) * chart (sectionOf x l) z)
    (metric : ∀ x, (∫ p, descend (sectionEnergy (A+1) f (sectionOf x) r) p ∂projectiveVolume s) ≤ ‖x‖^2)
    {t K L : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hL : 0 ≤ L) (N : ℕ)
    (solve : ∀ j < N, ∀ x : E (j+1) (j+1), D.vertical (j+1) (j+1) x = 0 →
      ∃ w : E (j+1) j, D.vertical (j+1) j w = x ∧ ‖w‖ ≤ K/t*‖x‖)
    (v : (j : ℕ) → E j j) (initial : ∀ z, D.augment (v 0) z = eval (point z) h)
    (estimate : ∀ j ≤ N, ‖v j‖ ≤
      (L*Real.sqrt (∫ p, descend (valueSq h) p ∂projectiveVolume s))*t^j)
    (overlap : ∀ j < N, D.horizontal j (j+1) (v (j+1)) = D.vertical j j (v j))
    (top : D.vertical N N (v N) = 0) :
    ∃ a : Fin k → Poly (s+1), (∀ l, (a l).IsHomogeneous B) ∧ h = ∑ l, f l*a l ∧
      (∫ p, descend (energy (A+1) f a r) p ∂projectiveVolume s) ≤
        ((1+K)^N*L)^2 * ∫ p, descend (valueSq h) p ∂projectiveVolume s := by
  let H := ∫ p, descend (valueSq h) p ∂projectiveVolume s
  have pos : 0 ≤ H := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨x,hx,haug,hbound⟩ := Descent.downward_correction D ht hK N solve v
    (L*Real.sqrt H) (mul_nonneg hL (Real.sqrt_nonneg _)) estimate overlap top
  let S : ClosedSolution B f h :=
    ⟨sectionOf x,regular x,closed x hx,fun z =>
      (initial z).symm.trans ((congrFun haug z).symm.trans (aug x z))⟩
  obtain ⟨a,ha,repr,eq⟩ := extract f hf h hh S
  refine ⟨a,ha,repr,?_⟩
  rw [eq]
  apply (metric x).trans
  calc
    ‖x‖^2 ≤ ((1+K)^N*(L*Real.sqrt H))^2 := pow_le_pow_left₀ (norm_nonneg x) hbound 2
    _ = ((1+K)^N*L)^2*H := by rw [← mul_assoc,mul_pow,Real.sq_sqrt pos]

#print axioms polynomial_of_descent

/-- An estimate on genuine closed cone sections suffices for the full
Hilbert-quotient theorem. Polynomial recovery occurs inside this proof. -/
theorem paper_of_analyticLift (H : ∀ (s : ℕ) (I : Ideal (Poly (s+1))),
    I ≠ ⊤ → GradedIdeal I → AnalyticLift I) : PaperTheorem :=
  WeightedDivision.paper_of_weightedDivision
    (fun s I proper graded => lift_of_analytic (H s I proper graded))

#print axioms paper_of_analyticLift
end ADMath.SectionLift
