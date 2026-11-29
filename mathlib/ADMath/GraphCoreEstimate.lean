import ADMath.ClosedComplex
import ADMath.FormCurvature
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The graph domain for the two operators appearing together in the
Bochner estimate. A common smoothing family handles the two derivatives
simultaneously. The underlying global Bochner identity is a separate input. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace ADMath.GraphCoreEstimate
variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

abbrev jointDomain (A : E →ₗ.[ℂ] V) (B : V →ₗ.[ℂ] W) : Submodule ℂ V :=
  A.adjoint.domain ⊓ B.domain

def inward (A : E →ₗ.[ℂ] V) (B : V →ₗ.[ℂ] W) (x : jointDomain A B) : E :=
  A.adjoint ⟨x.val,x.property.1⟩

def outward (A : E →ₗ.[ℂ] V) (B : V →ₗ.[ℂ] W) (x : jointDomain A B) : W :=
  B ⟨x.val,x.property.2⟩

def triple (A : E →ₗ.[ℂ] V) (B : V →ₗ.[ℂ] W) (x : jointDomain A B) : V × E × W :=
  (x.val,inward A B x,outward A B x)

def IsCore (A : E →ₗ.[ℂ] V) (B : V →ₗ.[ℂ] W) (test : Set (jointDomain A B)) : Prop :=
  ∀ x, triple A B x ∈ closure (triple A B '' test)

omit [CompleteSpace V] in
/-- Strong regularization of the three ambient Hilbert components, with
vanishing errors in both differentiated components, implies the graph-core
condition. The same test vector approximates both derivatives. -/
theorem core_of_smoothing (A : E →ₗ.[ℂ] V) (B : V →ₗ.[ℂ] W)
    {test : Set (jointDomain A B)} (smooth : ℕ → jointDomain A B → jointDomain A B)
    (smoothed : ∀ n x, smooth n x ∈ test)
    (e : ℕ → E →L[ℂ] E) (w : ℕ → W →L[ℂ] W)
    (ev : ∀ x, Tendsto (fun n => (smooth n x).val) atTop (𝓝 x.val))
    (ee : ∀ y, Tendsto (fun n => e n y) atTop (𝓝 y))
    (ew : ∀ z, Tendsto (fun n => w n z) atTop (𝓝 z))
    (ce : ∀ x, Tendsto (fun n => inward A B (smooth n x)-e n (inward A B x)) atTop (𝓝 0))
    (cw : ∀ x, Tendsto (fun n => outward A B (smooth n x)-w n (outward A B x)) atTop (𝓝 0)) :
    IsCore A B test := by
  intro x
  have he : Tendsto (fun n => inward A B (smooth n x)) atTop (𝓝 (inward A B x)) := by
    simpa using (ce x).add (ee (inward A B x))
  have hw : Tendsto (fun n => outward A B (smooth n x)) atTop (𝓝 (outward A B x)) := by
    simpa using (cw x).add (ew (outward A B x))
  apply mem_closure_of_tendsto ((ev x).prodMk_nhds (he.prodMk_nhds hw))
  exact Filter.Eventually.of_forall (fun n => ⟨smooth n x,smoothed n x,rfl⟩)

omit [CompleteSpace V] in
theorem extend_test_gap (A : E →ₗ.[ℂ] V) (B : V →ₗ.[ℂ] W)
    {test : Set (jointDomain A B)} (core : IsCore A B test) {lam : ℝ}
    (bound : ∀ x ∈ test, lam*‖x.val‖^2 ≤ ‖inward A B x‖^2 + ‖outward A B x‖^2) :
    ∀ (x : A.adjoint.domain) (hx : x.val ∈ B.domain),
      lam*‖x.val‖^2 ≤ ‖A.adjoint x‖^2 + ‖B ⟨x.val,hx⟩‖^2 := by
  let good := {p : V × E × W | lam*‖p.1‖^2 ≤ ‖p.2.1‖^2 + ‖p.2.2‖^2}
  have closed : IsClosed good := isClosed_le (by fun_prop) (by fun_prop)
  have inc : triple A B '' test ⊆ good := by
    rintro _ ⟨x,hx,rfl⟩
    exact bound x hx
  intro x hx
  exact (closure_minimal inc closed) (core (⟨x.val,x.property,hx⟩ : jointDomain A B))

theorem lift_from_test_gap (A : E →ₗ.[ℂ] V) (B : V →ₗ.[ℂ] W)
    (closedA : IsClosed (A.graph : Set (E × V))) (denseA : Dense (A.domain : Set E))
    (closedB : IsClosed (B.graph : Set (V × W))) (complex : ∀ u : A.domain, A u ∈ ClosedComplex.cycles B)
    {test : Set (jointDomain A B)} (core : IsCore A B test) {lam : ℝ} (pos : 0 < lam)
    (bound : ∀ x ∈ test, lam*‖x.val‖^2 ≤ ‖inward A B x‖^2 + ‖outward A B x‖^2)
    (v : V) (cycle : v ∈ ClosedComplex.cycles B) :
    ∃ u : A.domain, A u = v ∧ ‖(u:E)‖ ≤ (1 / Real.sqrt lam) * ‖v‖ :=
  ClosedComplex.lift_cycle A B closedA denseA closedB complex pos (extend_test_gap A B core bound) v cycle

#print axioms core_of_smoothing
#print axioms extend_test_gap
#print axioms lift_from_test_gap
/-- Signed curvature quadratic expression on the (s,q+1)-form coefficients
in an orthonormal local frame, summed over the omitted antiholomorphic index. -/
def curvatureEnergy {s t r : ℕ} (k : ℕ) (scale : ℝ) (F : ProjectiveCurvature.Frame s t r)
    (q : ℕ) (u : FormCurvature.Form s r) : ℝ :=
  ∑ K : Finset (Fin s), ProjectiveCurvature.twistedForm k scale F (FormCurvature.part q u K)

/-- The critical transverse-metric bound implies the global correction cost
as soon as the indicated local frames compute the actual global test-form
norm and the integrated curvature term is bounded by the graph energy on tests.
No estimate on the maximal test domain is assumed. -/
theorem critical_solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s t r d : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ,
    ∀ (A : E →ₗ.[ℂ] V) (B : V →ₗ.[ℂ] W),
    IsClosed (A.graph : Set (E × V)) → Dense (A.domain : Set E) →
    IsClosed (B.graph : Set (V × W)) → (∀ a : A.domain, A a ∈ ClosedComplex.cycles B) →
    ∀ (test : Set (jointDomain A B)), IsCore A B test →
    ∀ (frame : Ω → ProjectiveCurvature.Frame s t r),
    (∀ᵐ z ∂μ, ProjectiveCurvature.IsOrthonormalFrame (frame z)) →
    ∀ (coeffs : jointDomain A B → Ω → FormCurvature.Form s r),
    (∀ x ∈ test, Integrable (fun z => FormCurvature.energy (q+1) (coeffs x z)) μ) →
    (∀ x ∈ test, Integrable (fun z => curvatureEnergy (n-d) (R/Real.sqrt n) (frame z) q (coeffs x z)) μ) →
    (∀ x ∈ test, (∫ z, FormCurvature.energy (q+1) (coeffs x z) ∂μ) = ‖x.val‖^2) →
    (∀ x ∈ test, (∫ z, curvatureEnergy (n-d) (R/Real.sqrt n) (frame z) q (coeffs x z) ∂μ) ≤
        ‖inward A B x‖^2+‖outward A B x‖^2) →
    ∀ v ∈ ClosedComplex.cycles B, ∃ u : A.domain, A u = v ∧
      ‖(u:E)‖ ≤ (Real.sqrt 2 / Real.sqrt n) * ‖v‖ := by
  obtain ⟨R,hR,N,h⟩ := FormCurvature.critical_form_bound s t r d
  refine ⟨R,hR,N+1,?_⟩
  intro n hn q A B ca da cb complex test core frame orth coeffs henergy hcurv hnorm bkn v cycle
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let lam := (((q:ℝ)+1)*n/2)
  have pos : 0 < lam := by dsimp [lam]; positivity
  have bound (x) (hx : x ∈ test) : lam * ‖x.val‖^2 ≤ ‖inward A B x‖^2+‖outward A B x‖^2 := by
    rw [← hnorm x hx, ← integral_const_mul]
    apply le_trans _ (bkn x hx)
    apply integral_mono_ae ((henergy x hx).const_mul lam) (hcurv x hx)
    filter_upwards [orth] with z hz
    exact h n (by omega) (frame z) hz q (coeffs x z)
  obtain ⟨u,hu,L⟩ := lift_from_test_gap A B ca da cb complex core pos bound v cycle
  refine ⟨u,hu,L.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have hsmall : (n:ℝ)/2 ≤ lam := by
    dsimp [lam]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hn'.le]
  have denpos : 0 < Real.sqrt ((n:ℝ)/2) := Real.sqrt_pos.mpr (by positivity)
  apply (div_le_div_of_nonneg_left zero_le_one denpos (Real.sqrt_le_sqrt hsmall)).trans_eq
  rw [Real.sqrt_div hn'.le, div_div_eq_mul_div, one_mul]

#print axioms critical_solution
end ADMath.GraphCoreEstimate
