import ADMath.FischerIdentity
import ADMath.ComplexDilation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Affine-coordinate integration for the ratio of Gaussian coordinates.
The radial integral is computed with the actual complex Lebesgue measure. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace ADMath.AffineGaussian
open FischerIdentity GaussianFischer
variable {s : ℕ}

def squareNorm (z : Fin s → ℂ) : ℝ := ∑ i, ‖z i‖^2

theorem sq_nonnegative (z : Fin s → ℂ) : 0 ≤ squareNorm z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gaussian_density (z : Fin s → ℂ) : density z = Real.exp (-squareNorm z) := by
  rw [density,←Real.exp_sum,Finset.sum_neg_distrib,squareNorm]

theorem scalar_radial (s : ℕ) {u : ℝ} (hu : 0 < u) :
    (∫ a : ℂ, ‖a‖^(2*s) * Real.exp (-‖a‖^2*u)) =
      discArea*s.factorial*(u^(s+1))⁻¹ := by
  let b := Real.sqrt u
  have hb : 0 < b := Real.sqrt_pos.mpr hu
  have sq : b^2 = u := Real.sq_sqrt hu.le
  let f := fun a : ℂ => ‖a‖^(2*s)*Real.exp (-‖a‖^2)
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) f b (hR := hb.le)
  have term (a : ℂ) : f (b • a) = u^s*(‖a‖^(2*s)*Real.exp (-‖a‖^2*u)) := by
    simp only [f,norm_smul,Real.norm_eq_abs,abs_of_pos hb,mul_pow,sq,←pow_mul]
    rw [pow_mul b 2 s,sq]
    rw [show -(u*‖a‖^2) = -‖a‖^2*u by ring]
    ring
  rw [Complex.finrank_real_complex,sq] at h
  simp_rw [term] at h
  rw [integral_const_mul] at h
  change u^s * _ = u⁻¹*(∫ a : ℂ, ‖a‖^(2*s)*Real.exp (-‖a‖^2)) at h
  rw [scalar_even_gaussian] at h
  apply (mul_left_cancel₀ (pow_ne_zero s hu.ne'))
  calc
    _ = _ := h
    _ = _ := by rw [pow_succ]; field_simp; ring

theorem radial_integrable (s : ℕ) :
    Integrable (fun a : ℂ => ‖a‖^(2*s)*Real.exp (-‖a‖^2)) := by
  by_contra h
  have eq := scalar_even_gaussian s
  rw [integral_undef h] at eq
  exact (mul_pos discArea_pos (by positivity : 0 < (s.factorial:ℝ))).ne' eq.symm

def ratio (v : Fin (s+1) → ℂ) : Fin s → ℂ := fun i => v i.succ/v 0

def joint (g : (Fin s → ℂ) → ℝ) (y : ℂ × (Fin s → ℂ)) :=
  ‖y.1‖^(2*s)*Real.exp (-‖y.1‖^2*(1+squareNorm y.2))*g y.2

theorem joint_integrable_measurable {g : (Fin s → ℂ) → ℝ} (hg : Measurable g) (gi : Integrable g) :
    Integrable (joint g) := by
  let f (a : ℂ) := ‖a‖^(2*s)*Real.exp (-‖a‖^2)
  have pos (a : ℂ) : 0 ≤ f a := by dsimp [f]; positivity
  have major := (radial_integrable s).mul_prod gi.norm
  have hs : Continuous (squareNorm (s := s)) := by unfold squareNorm; fun_prop
  have hj : Measurable (joint g) := by unfold joint; fun_prop
  apply major.mono' hj.aestronglyMeasurable
  filter_upwards with y
  change ‖joint g y‖ ≤ f y.1 * ‖g y.2‖
  unfold joint
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg (sq_nonneg ‖y.1‖) (sq_nonnegative y.2)]

theorem joint_integrable {g : (Fin s → ℂ) → ℝ} (hg : Continuous g) (gi : Integrable g) :
    Integrable (joint g) := joint_integrable_measurable hg.measurable gi

theorem integrable_density (n : ℕ) : Integrable (density (d := n)) := by
  have h : Integrable (fun a : ℂ => Real.exp (-‖a‖^2)) := by simpa using radial_integrable 0
  exact Integrable.fin_nat_prod (fun _ => h)

theorem ratio_integrable {g : (Fin s → ℂ) → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, ‖g x‖≤C) :
    Integrable (fun v : Fin (s+1) → ℂ => g (ratio v)*density v) := by
  have hm : Measurable (ratio (s := s)) := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i.succ).div (measurable_pi_apply 0)
  have hd : Continuous (density (d := s+1)) := by unfold density; fun_prop
  apply ((integrable_density (s+1)).const_mul C).mono' (((hg.comp hm).mul hd.measurable).aestronglyMeasurable)
  filter_upwards with v
  rw [norm_mul,Real.norm_eq_abs (density v),abs_of_nonneg (by rw [gaussian_density]; positivity : 0≤density v)]
  exact mul_le_mul_of_nonneg_right (hC _) (by rw [gaussian_density]; positivity)

def split (g : (Fin s → ℂ) → ℝ) (y : ℂ × (Fin s → ℂ)) : ℝ :=
  g (fun i => y.2 i / y.1) * Real.exp (-‖y.1‖^2) * density y.2

private theorem slice_formula (g : (Fin s → ℂ) → ℝ) {a : ℂ} (ha : a ≠ 0)
    (dilation : ∀ F : (Fin s → ℂ) → ℝ, (∫ x, F (a • x)) = (‖a‖^(2*s))⁻¹ * ∫ x, F x) :
    (∫ z, split g (a,z)) = ∫ z, joint g (a,z) := by
  have h := dilation (fun z => split g (a,z))
  have pos : ‖a‖^(2*s) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr ha)
  have eqn (z : Fin s → ℂ) : ‖a‖^(2*s) * split g (a,a • z) = joint g (a,z) := by
    have rad : squareNorm (a • z) = ‖a‖^2 * squareNorm z := by
      simp only [squareNorm,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]
    have cancel : (fun i => (a • z) i / a) = z := by
      funext i
      change a*z i / a = z i
      field_simp
    unfold split joint
    rw [cancel,gaussian_density,rad]
    rw [show -‖a‖^2*(1+squareNorm z) = -‖a‖^2 + -(‖a‖^2*squareNorm z) by ring,Real.exp_add]
    ring
  calc
    _ = ‖a‖^(2*s) * ∫ z, split g (a,a • z) := by rw [h,mul_inv_cancel_left₀ pos]
    _ = _ := by rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall eqn)

private theorem integral_ratio_aux {g : (Fin s → ℂ) → ℝ} (hg : Measurable g) (gi : Integrable g)
    {C : ℝ} (hC : ∀ x, ‖g x‖≤C)
    (dilation : ∀ a : ℂ, a ≠ 0 → ∀ F : (Fin s → ℂ) → ℝ, (∫ x, F (a • x)) = (‖a‖^(2*s))⁻¹ * ∫ x, F x) :
    (∫ v : Fin (s+1) → ℂ, g (ratio v)*density v) =
      (discArea*s.factorial) * ∫ z, g z*((1+squareNorm z)^(s+1))⁻¹ := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s+1) => ℂ) 0
  have H : MeasurePreserving E.symm := (volume_preserving_piFinSuccAbove (fun _ => ℂ) 0).symm
  let f := fun v : Fin (s+1) → ℂ => g (ratio v)*density v
  have eql : split g = f ∘ E.symm := by
    funext y
    change split g y = f ((0 : Fin (s+1)).insertNth (α := fun _ => ℂ) y.1 y.2)
    rw [Fin.insertNth_zero']
    simp only [f,split,ratio,density,Fin.cons_zero,Fin.cons_succ,Fin.prod_univ_succ]
    simp only [ratio,Fin.cons_zero,Fin.cons_succ,mul_assoc]
    rfl
  have hi : Integrable (split g) := by
    rw [eql]; exact (H.integrable_comp_emb E.symm.measurableEmbedding).mpr (ratio_integrable hg hC)
  calc
    _ = ∫ y : ℂ × (Fin s → ℂ), split g y := by rw [eql]; exact (H.integral_comp' f).symm
    _ = ∫ a : ℂ, ∫ z, split g (a,z) := integral_prod _ hi
    _ = ∫ a : ℂ, ∫ z, joint g (a,z) := by
      apply integral_congr_ae
      have nz : ∀ᵐ a : ℂ, a ≠ 0 := by simp [ae_iff]
      filter_upwards [nz] with a ha
      exact slice_formula _ ha (dilation a ha)
    _ = ∫ z : Fin s → ℂ, ∫ a, joint g (a,z) := integral_integral_swap (joint_integrable_measurable hg gi)
    _ = ∫ z : Fin s → ℂ, (discArea*s.factorial)*(g z*((1+squareNorm z)^(s+1))⁻¹) := by
      apply integral_congr_ae
      filter_upwards with z
      change (∫ a : ℂ, (‖a‖^(2*s)*Real.exp (-‖a‖^2*(1+squareNorm z)))*g z) = _
      rw [integral_mul_const,scalar_radial s (by linarith [sq_nonnegative z] : 0<1+squareNorm z)]
      ring
    _ = _ := integral_const_mul _ _

theorem integral_ratio_measurable {g : (Fin s → ℂ) → ℝ} (hg : Measurable g)
    (gi : Integrable g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    (∫ v : Fin (s+1) → ℂ, g (ratio v)*density v) =
      (discArea*s.factorial) * ∫ z, g z*((1+squareNorm z)^(s+1))⁻¹ :=
  integral_ratio_aux hg gi hC ComplexDilation.integral_smul

theorem integral_ratio {g : (Fin s → ℂ) → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    (∫ v : Fin (s+1) → ℂ, g (ratio v)*density v) =
      (discArea*s.factorial) * ∫ z, g z*((1+squareNorm z)^(s+1))⁻¹ := by
  obtain ⟨C,hC⟩ := (hs.isCompact_range hg).bddAbove_image continuous_norm.continuousOn
  exact integral_ratio_measurable hg.measurable (hg.integrable_of_hasCompactSupport hs)
    (fun x => hC (Set.mem_image_of_mem _ (Set.mem_range_self x)))

#print axioms integral_ratio
#print axioms scalar_radial
end ADMath.AffineGaussian
