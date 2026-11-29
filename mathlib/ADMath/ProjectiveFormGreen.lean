import ADMath.AlternatingGram

/-! The actual affine Dolbeault differential and its Green identity for
every exterior degree. The two metrics are the indicated minors of the
inverse Fubini–Study Hessian tensored with the twisted bundle metric. -/
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate
namespace ADMath.ProjectiveFormGreen
open ProjectiveCurvature ChartGreen ChartMetricGreen ChartFormsGreen FubiniStudyChart AlternatingGram
variable {s p q t : ℕ}
abbrev Ix (s p q : ℕ) := AlternatingGram.Face s p × Fin q
abbrev count (s p q : ℕ) := Fintype.card (Ix s p q)

def enc (s p q : ℕ) : Ix s p q ≃ Fin (count s p q) := Fintype.equivFin _

def formMetric (p : ℕ) (H : KahlerChern.Metric s q) :
    KahlerChern.Metric s (count s p q) := fun u v z =>
  let a := (enc s p q).symm u
  let b := (enc s p q).symm v
  minorGram z a.1 b.1 * H a.2 b.2 z

theorem formMetric_det (p : ℕ) {H : KahlerChern.Metric s q} (z : Z s)
    (hH : IsUnit (KahlerChern.matrix H z).det) : IsUnit (KahlerChern.matrix (formMetric p H) z).det := by
  have eq : KahlerChern.matrix (formMetric p H) z = Matrix.reindex (enc s p q) (enc s p q)
      ((minorGram (p := p) z).kronecker (KahlerChern.matrix H z)) := rfl
  rw [eq,Matrix.det_reindex_self]
  change IsUnit (Matrix.kroneckerMap (· * ·) (minorGram (p := p) z) (KahlerChern.matrix H z)).det
  rw [Matrix.det_kronecker]
  exact ((minorGram_det z).pow _).mul (hH.pow _)

theorem minorGram_smooth (J K : AlternatingGram.Face s p) : Smooth (fun z => minorGram z J K) := by
  simp only [minorGram,Matrix.det_apply',Matrix.submatrix_apply,ProjectiveOneForms.cotangent_apply]
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  apply fsDen_smooth.mul
  apply contDiff_const.add
  exact (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ _)).mul (contDiff_apply ℝ ℂ _)

theorem formMetric_smooth {H : KahlerChern.Metric s q} (p : ℕ) (hH : ∀ u v, Smooth (H u v)) (u v) :
    Smooth (formMetric p H u v) := (minorGram_smooth _ _).mul (hH _ _)

/-- Increasing-subset incidence of left exterior multiplication. -/
def symbol (s p q : ℕ) : Symbol s (count s p q) (count s (p+1) q) := fun i v u =>
  let J := (enc s (p+1) q).symm v
  let K := (enc s p q).symm u
  if i∈J.1.val ∧ J.1.val.erase i = K.1.val ∧ J.2=K.2 then KahlerForm.sign K.1.val i else 0

/-- The component of dbar f on a (p+1)-index is the signed sum of the
antiholomorphic derivatives of its p-index faces. -/
theorem dbar_apply (f : Section s (count s p q)) (J : AlternatingGram.Face s (p+1))
    (u : Fin q) (z : Z s) :
    firstOrder (symbol s p q) f (enc s (p+1) q (J,u)) z =
      ∑ i, if hi : i∈J.val then
        KahlerForm.sign (J.val.erase i) i * wirtinger true i
          (f (enc s p q (⟨J.val.erase i, by rw [Finset.card_erase_of_mem hi,J.property,Nat.succ_sub_one]⟩,u))) z
        else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  rw [← (enc s p q).sum_comp]
  by_cases hi : i∈J.val
  · let K : AlternatingGram.Face s p := ⟨J.val.erase i, by rw [Finset.card_erase_of_mem hi,J.property,Nat.succ_sub_one]⟩
    rw [dif_pos hi,Finset.sum_eq_single (K,u)]
    · simp [symbol,hi,K]
    · rintro ⟨L,v⟩ _ ne
      have h : ¬(i∈J.val ∧ J.val.erase i = L.val ∧ u=v) := by
        rintro ⟨_,eq,e⟩
        exact ne (Prod.ext (Subtype.ext eq.symm) e.symm)
      simp [symbol,h]
    · simp
  · simp [symbol,hi]

/-- Degree-by-degree Green identity for the affine chart of the manuscript,
in the true inverse-Hessian compound metrics and the rescaled twisted
Gram. All geometric matrix nondegeneracy and regularity conditions are proved. -/
theorem projective_form_green (p k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) {f : Section s (count s p q)} {g : Section s (count s (p+1) q)}
    (hf : ∀ u, Smooth (f u)) (cf : ∀ u, HasCompactSupport (f u)) (hg : ∀ u, Smooth (g u)) :
    let H := twistedGram k r F
    let A := formMetric p H
    let B := formMetric (p+1) H
    let L := symbol s p q
    (∫ z, pair B density (firstOrder L f) g z) = ∫ z, pair A density f (formAdjoint L A B density g) z :=
  form_green _ (formMetric_smooth _ (twistedGram_smooth k hr F)) (density_smooth s) density_ne
    (fun z => formMetric_det _ z (twisted_det k hr hF z)) hf cf hg

#print axioms formMetric_det
#print axioms dbar_apply
#print axioms projective_form_green
end ADMath.ProjectiveFormGreen
