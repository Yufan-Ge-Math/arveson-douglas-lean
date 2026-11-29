import ADMath.AffineFamily
import ADMath.ResolutionTensors
import Mathlib.Algebra.MvPolynomial.Funext

/-! The same framed parameter supplies the homogeneous resolution of a rescaled
ideal, the pulled-back resolution of the original ideal, and uniform division
for its matrices in the magnified affine coordinate. -/
noncomputable section
open MvPolynomial
namespace ADMath.ScaledFamily
open IdealLimits ResolutionStep ResolutionFamily ResolutionScaling ResolutionTensors
variable {s D : ℕ} {H : ℕ → ℕ}

/-- Dilation in the affine variables, acting on a genuine polynomial. -/
def dilate (r : ℝ) : Poly s →ₐ[ℂ] Poly s :=
  aeval fun i => C (r : ℂ) * X i

theorem eval_dilate (r : ℝ) (z : Fin s → ℂ) (f : Poly s) :
    eval z (dilate r f) = eval (r • z) f := by
  have h : (eval z).comp (dilate r).toRingHom = eval (r • z) := by
    apply ringHom_ext
    · intro c
      simp [dilate,algebraMap_eq]
    · intro i
      simp [dilate,Complex.real_smul]
  exact DFunLike.congr_fun h f

abbrev scaledChange (s : ℕ) (r : ℝ) (hr : 0 < r) :=
  transverseChange (pole s) (pole_unit s) r hr

def pulled (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0 < r)
    (j : ℕ) (k : Fin (sizes (s+1) D H (j+1))) : Rows (s+1) (sizes (s+1) D H j) :=
  row (scaledChange s r hr).symm (ResolutionParameter.matrices p j k)

/-- In the magnified chart the affine matrix entries are the polynomials
`z ↦ F(1,r z)` of the pulled-back homogeneous resolution. -/
def chartMatrix {ranks : ℕ → ℕ} (r : ℝ)
    (F : (j : ℕ) → Fin (ranks (j+1)) → Rows (s+1) (ranks j))
    (j : ℕ) (i : Fin (ranks j)) (k : Fin (ranks (j+1))) : Poly s :=
  dilate r (AffineChart.restrict s (F j k i))

theorem chartMatrix_eq (p : ResolutionParameter.Param (s+1) D H) (r : ℝ) (hr : 0<r) :
    chartMatrix r (pulled p r hr) = fun j => AffineFamily.matrix j p := by
  funext j i k
  apply MvPolynomial.funext
  intro z
  rw [chartMatrix, eval_dilate, chart_eval]
  exact chart_matrices p r hr z j k i

/-- For a fixed Hilbert function the truncation degree and all ranks are chosen
once. For each input radius, the output radius and the Hermitian norm constant
work for every ideal, every positive transverse scale and every stage through
the injective terminal stage. The polynomial matrix receiving the analytic
division estimate is precisely the magnified matrix of the original resolution. -/
theorem uniform_scaled_resolution (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ n, H n ≤ Module.finrank ℂ (degreeSpace (s+1) n)) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ b : ℝ, 0 < b → ∃ a C : ℝ, 0 < a ∧ a < b ∧ 0 ≤ C ∧
      ∀ I : Ideal (Poly (s+1)), GradedIdeal I → (∀ n, IdealLimits.hilbertValue I n = H n) →
      ∀ (r : ℝ) (hr : 0 < r), ∃ p : ResolutionParameter.Param (s+1) D H,
        ResolutionParameter.ideal p = imageIdeal (scaledChange s r hr) I ∧
        Resolves (ResolutionParameter.ideal p) D (sizes (s+1) D H) (ResolutionParameter.matrices p) ∧
        Resolves I D (sizes (s+1) D H) (pulled p r hr) ∧
        (∀ j < s+1, Function.Exact
          (act (fun k i => chartMatrix r (pulled p r hr) (j+1) i k))
          (act (fun k i => chartMatrix r (pulled p r hr) j i k))) ∧
        Function.Injective (act (fun k i => chartMatrix r (pulled p r hr) (s+1) i k)) ∧
        EuclideanDivision.Uniform (chartMatrix r (pulled p r hr)) (s+1) b a C := by
  obtain ⟨D,hD,allParams,onto⟩ := ResolutionParameter.compact_resolution_family m H bound
  have res (p : ResolutionParameter.Param (s+1) D H) := (allParams p).2.2
  refine ⟨D,hD,fun b hb => ?_⟩
  obtain ⟨a,C,ha,hab,hC,div⟩ := AffineFamily.uniform_at_degree res b hb
  refine ⟨a,C,ha,hab,hC,?_⟩
  intro I gr hilb r hr
  let e := scaledChange s r hr
  have he : PreservesDegree e := fun h => substitute_degree (scaleMatrix (pole s) r) h
  have hi : PreservesDegree e.symm := fun h => substitute_degree (scaleMatrix (pole s) r⁻¹) h
  obtain ⟨p,hp⟩ := onto (imageIdeal e I) (image_graded e hi gr)
    (fun n => (image_hilbert e he hi I n).trans (hilb n))
  have hB := res p
  rw [hp] at hB
  refine ⟨p,hp,res p,?_,?_⟩
  · simpa only [pulled,e,image_inverse] using transport e.symm hi he hB
  · rw [chartMatrix_eq]
    exact ⟨AffineJets.exact_chart_polynomials (res p), (AffineChart.resolution_chart (res p)).2, div p⟩

#print axioms chartMatrix_eq
#print axioms uniform_scaled_resolution
end ADMath.ScaledFamily
