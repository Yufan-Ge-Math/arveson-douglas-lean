import ADMath.FubiniStudyChart

/-! Integration by parts for the actual first Dolbeault differential on the
standard affine chart, with both the cotangent and twisted coefficient metrics. -/
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker
namespace ADMath.ProjectiveOneForms
open ProjectiveCurvature ChartGreen ChartMetricGreen ChartFormsGreen FubiniStudyChart
variable {s q t : ℕ}

def encode (s q : ℕ) : Fin s × Fin q ≃ Fin (s*q) := finProdFinEquiv

/-- In the column convention and conjugate-linear-first pairing the
antiholomorphic cotangent Gram is the transpose of the inverse of
the complex Hessian written in dz_i dbar_z_j order. -/
def cotangent (z : Z s) : Matrix (Fin s) (Fin s) ℂ := (dual z).transpose

theorem cotangent_inverse (z : Z s) : cotangent z = ((hessian z).transpose)⁻¹ := by
  rw [cotangent,dual_eq_inverse,Matrix.transpose_nonsing_inv]

def metric (H : KahlerChern.Metric s q) (u v : Fin (s*q)) (z : Z s) : ℂ :=
  cotangent z ((encode s q).symm u).1 ((encode s q).symm v).1 *
    H ((encode s q).symm u).2 ((encode s q).symm v).2 z

theorem cotangent_apply (z : Z s) (i j : Fin s) :
    cotangent z i j = fsDen z * ((if j=i then 1 else 0) + conj (z j)*z i) := by
  exact dual_apply z j i

theorem metric_smooth {H : KahlerChern.Metric s q} (hH : ∀ u v, Smooth (H u v)) (u v : Fin (s*q)) :
    Smooth (metric H u v) := by
  unfold metric
  simp only [cotangent_apply]
  apply ContDiff.mul _ (hH _ _)
  apply fsDen_smooth.mul
  apply contDiff_const.add
  exact (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ _)).mul (contDiff_apply ℝ ℂ _)

theorem det_metric (H : KahlerChern.Metric s q) (z : Z s) :
    (KahlerChern.matrix (metric H) z).det = (fsDen z ^ (s+1))^q * (KahlerChern.matrix H z).det^s := by
  have eq : KahlerChern.matrix (metric H) z =
      Matrix.reindex (encode s q) (encode s q) ((cotangent z).kronecker (KahlerChern.matrix H z)) := rfl
  rw [eq,Matrix.det_reindex_self]
  change (Matrix.kroneckerMap (· * ·) (cotangent z) (KahlerChern.matrix H z)).det = _
  rw [Matrix.det_kronecker,cotangent,Matrix.det_transpose,det_dual]
  simp

def symbol (s q : ℕ) : Symbol s q (s*q) := fun i v u =>
  if (encode s q).symm v = (i,u) then 1 else 0

theorem dbar_zero (f : Section s q) (i : Fin s) (u : Fin q) (z : Z s) :
    firstOrder (symbol s q) f (encode s q (i,u)) z = wirtinger true i (f u) z := by
  simp [firstOrder,symbol,Prod.mk.injEq,ite_and]

/-- Degree 0 to 1, with the actual inverse cotangent Hessian, full fiber
Gram and Riemannian density. -/
theorem projective_green (k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) {f : Section s q} {g : Section s (s*q)}
    (hf : ∀ u, Smooth (f u)) (cf : ∀ u, HasCompactSupport (f u)) (hg : ∀ u, Smooth (g u)) :
    let H := twistedGram k r F
    let G := metric H
    let σ := symbol s q
    (∫ z, pair G density (firstOrder σ f) g z) = ∫ z, pair H density f (formAdjoint σ H G density g) z :=
  form_green _ (metric_smooth (twistedGram_smooth k hr F)) (density_smooth s) density_ne
    (twisted_det k hr hF) hf cf hg

#print axioms cotangent_inverse
#print axioms det_metric
#print axioms dbar_zero
#print axioms projective_green
end ADMath.ProjectiveOneForms
