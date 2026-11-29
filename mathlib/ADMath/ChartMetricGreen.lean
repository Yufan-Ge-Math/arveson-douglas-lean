import ADMath.ChartGreen
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Nondegeneracy of the manuscript's twisted Gram matrix at every point
of the affine chart, and the Green identity for its smooth sections. -/
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate ComplexOrder
namespace ADMath.ChartMetricGreen
open ProjectiveCurvature ChartGreen
variable {s t q : ℕ}

private def slotScale (r : ℝ) (z : Z s) : Matrix (Slot s) (Slot s) ℂ := transverse r z

private theorem proj_sq (z : Z s) :
    (Matrix.of (projector z)) * (Matrix.of (projector z)) = Matrix.of (projector z) := by
  ext i j
  exact projector_idempotent z i j

private theorem slotScale_expr (r : ℝ) (z : Z s) :
    slotScale r z = (r:ℂ) • (1 : Matrix (Slot s) (Slot s) ℂ) + (1-(r:ℂ)) • Matrix.of (projector z) := by
  ext i j
  simp only [slotScale,transverse,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    Matrix.of_apply]

private theorem slotScale_mul (r b : ℝ) (z : Z s) :
    slotScale r z * slotScale b z = slotScale (r*b) z := by
  simp only [slotScale_expr,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    proj_sq,smul_smul,Complex.ofReal_mul]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

private theorem slotScale_unit {r : ℝ} (hr : 0<r) (z : Z s) : IsUnit (slotScale r z) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_of_mul_eq_one _ (slotScale r⁻¹ z).det
  rw [← Matrix.det_mul,slotScale_mul,mul_inv_cancel₀ hr.ne']
  simp [slotScale_expr]

private def diag (r : ℝ) (i : Slot s) : ℂ := match i with
  | none => 1
  | some _ => (r:ℂ)⁻¹

private def oneSlot (r : ℝ) (z : Z s) : Matrix (Slot s) (Slot s) ℂ :=
  slotScale r z * Matrix.diagonal (diag r)

private theorem oneSlot_apply (r : ℝ) (z : Z s) (a b : Slot s) :
    oneSlot r z a b = transverse r z a b * diag r b := by
  rw [oneSlot,Matrix.mul_diagonal]; rfl

private theorem oneSlot_unit {r : ℝ} (hr : 0<r) (z : Z s) : IsUnit (oneSlot r z) := by
  apply (slotScale_unit hr z).mul (Matrix.isUnit_diagonal.mpr ?_)
  apply isUnit_of_mul_eq_one _ (fun i => (diag r i)⁻¹)
  funext i
  change diag r i * (diag r i)⁻¹ = 1
  refine mul_inv_cancel₀ ?_
  cases i with
  | none => exact one_ne_zero
  | some i => exact inv_ne_zero (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)

private def power (t : ℕ) (A : Matrix (Slot s) (Slot s) ℂ) : Matrix (Index s t) (Index s t) ℂ :=
  fun a b => ∏ i, A (a i) (b i)

private theorem power_mul (t : ℕ) (A B : Matrix (Slot s) (Slot s) ℂ) :
    power t A * power t B = power t (A*B) := by
  ext a b
  simp only [Matrix.mul_apply,power,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i k => A (a i) k * B k (b i)).symm

private theorem power_one (s t : ℕ) : power t (1 : Matrix (Slot s) _ ℂ) = 1 := by
  ext a b
  classical
  by_cases he : a=b
  · subst b
    simp [power,Matrix.one_apply]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    simp only [power,Matrix.one_apply,if_neg he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem power_unit (t : ℕ) {A : Matrix (Slot s) (Slot s) ℂ} (ha : IsUnit A) : IsUnit (power t A) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_of_mul_eq_one _ (power t A⁻¹).det
  rw [←Matrix.det_mul,power_mul,A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp ha),power_one,Matrix.det_one]

private def columns (r : ℝ) (F : Frame s t q) (z : Z s) : Matrix (Index s t) (Fin q) ℂ :=
  power t (oneSlot r z) * (Matrix.of F)

theorem physical_eq (r : ℝ) (F : Frame s t q) (z : Z s) :
    KahlerChern.matrix (physicalGram r F) z = (columns r F z).conjTranspose * columns r F z := by
  ext u v
  simp only [columns,KahlerChern.matrix,Matrix.mul_apply,Matrix.conjTranspose_apply,power,oneSlot_apply,diag,
    physicalGram]; rfl

private theorem column_injective {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (z : Z s) : Function.Injective (columns r F z).mulVec := by
  have ortho : (Matrix.of F).conjTranspose * (Matrix.of F) = 1 := by
    ext i j
    exact (hF i j).trans Matrix.one_apply.symm
  intro a b h
  change (power t (oneSlot r z) * (Matrix.of F)).mulVec a =
         (power t (oneSlot r z) * (Matrix.of F)).mulVec b at h
  simp only [←Matrix.mulVec_mulVec] at h
  have h' := Matrix.mulVec_injective_of_isUnit (power_unit t (oneSlot_unit hr z)) h
  simpa only [Matrix.mulVec_mulVec,ortho,Matrix.one_mulVec] using
    congrArg (Matrix.of F).conjTranspose.mulVec h'

/-- Rectangular coefficient inclusion in the physical holomorphic frame. -/
def physicalColumns (r : ℝ) (F : Frame s t q) (z : Z s) := columns r F z

theorem physicalColumns_apply (r : ℝ) (F : Frame s t q) (z : Z s) (a u) :
    physicalColumns r F z a u = ∑ b, (∏ l, (transverse r z (a l) (b l) *
      (match b l with | none => (1:ℂ) | some _ => (r:ℂ)⁻¹))) * F b u := by
  simp only [physicalColumns,columns,Matrix.mul_apply,power,oneSlot_apply,diag,Matrix.of_apply]

theorem physical_det {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (z : Z s) : IsUnit (KahlerChern.matrix (physicalGram r F) z).det := by
  rw [physical_eq,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro a b eq
  apply sub_eq_zero.mp
  apply column_injective hr hF z
  rw [Matrix.mulVec_zero]
  apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero (columns r F z) (a-b)).mp
  rw [Matrix.mulVec_sub,eq,sub_self]

def density (z : Z s) : ℂ := (fsDen z ^ (s+1))⁻¹

theorem density_ne (z : Z s) : density z ≠ 0 := by
  rw [density,fsDen_eq]
  exact inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (den_pos 1 z).ne'))

private theorem fsDen_smooth : Smooth (@fsDen s) := by
  apply contDiff_const.add
  apply ContDiff.sum
  intro i _
  exact (contDiff_apply ℝ ℂ i).mul (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i))

theorem density_smooth (s : ℕ) : Smooth (@density s) :=
  (fsDen_smooth.pow (s+1)).inv fun z => pow_ne_zero _ (by rw [fsDen_eq]; exact_mod_cast (den_pos 1 z).ne')

theorem twisted_det (k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (z : Z s) : IsUnit (KahlerChern.matrix (twistedGram k r F) z).det := by
  have h : KahlerChern.matrix (twistedGram k r F) z = lineMetric k z • KahlerChern.matrix (physicalGram r F) z := rfl
  rw [h,Matrix.det_smul]
  apply IsUnit.mul _ (physical_det hr hF z)
  apply IsUnit.pow
  rw [lineMetric,fsDen_eq]
  exact isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (den_pos 1 z).ne')))

/-- Integration by parts with the actual metric and explicit affine projective
volume factor (unnormalized). No a priori Green identity or determinant
condition is needed on any point in the chart. -/
theorem twisted_green (k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    {f g : Section s q} (hf : ∀ u, Smooth (f u)) (cf : ∀ u, HasCompactSupport (f u))
    (hg : ∀ u, Smooth (g u)) (i : Fin s) :
    (∫ z, pair (twistedGram k r F) density (KahlerChern.nablaBar i f) g z) =
    ∫ z, pair (twistedGram k r F) density f (adjoint (twistedGram k r F) density i g) z :=
  adjoint_green (twistedGram_smooth k hr F) (density_smooth s) (twisted_det k hr hF)
    density_ne hf cf hg i

#print axioms physical_det
#print axioms twisted_green
end ADMath.ChartMetricGreen
