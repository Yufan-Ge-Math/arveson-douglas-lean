import ADMath.KahlerChern
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Integration by parts for the Wirtinger derivatives in an affine chart.
The derivatives, volume, scalar coefficient functions, and varying Gram
matrices are the ones acting on smooth finite-dimensional sections. -/
noncomputable section
open scoped ContDiff
open MeasureTheory MvPolynomial
open scoped ComplexConjugate
namespace ADMath.ChartGreen
open ProjectiveCurvature
variable {s q t : ℕ}

abbrev Scalar (s : ℕ) := Z s → ℂ
abbrev Section (s q : ℕ) := Fin q → Scalar s
abbrev Smooth (f : Scalar s) := ContDiff ℝ ∞ f

private theorem dir_int {f : Scalar s} (hf : Smooth f) (cf : HasCompactSupport f) (v : Z s) :
    Integrable (fun z => fderiv ℝ f z v) := by
  exact (hf.continuous_fderiv (by simp) |>.clm_apply continuous_const).integrable_of_hasCompactSupport
    (cf.fderiv_apply ℝ v)

theorem integral_dir {f : Scalar s} (hf : Smooth f) (cf : HasCompactSupport f) (v : Z s) :
    (∫ z, fderiv ℝ f z v) = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : Z s => (1:ℂ)) (g := f) (v := v) (μ := volume)
    (by simp)
    (by simpa using dir_int hf cf v)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport cf)
    (differentiable_const _) (hf.differentiable (by simp))
  simpa using h

private theorem w_expand (b : Bool) (i : Fin s) (f : Scalar s) (z : Z s) :
    wirtinger b i f z = (2:ℂ)⁻¹ * (fderiv ℝ f z (Pi.single i 1) +
      (if b then Complex.I else -Complex.I) * fderiv ℝ f z (Pi.single i Complex.I)) := rfl

theorem integral_wirtinger {f : Scalar s} (hf : Smooth f) (cf : HasCompactSupport f) (b : Bool) (i : Fin s) :
    (∫ z, wirtinger b i f z) = 0 := by
  simp only [w_expand]
  rw [integral_const_mul,integral_add (dir_int hf cf _)
      ((dir_int hf cf _).const_mul _),integral_const_mul,integral_dir hf cf,integral_dir hf cf]
  ring

theorem wirtinger_conj {f : Scalar s} (hf : Smooth f) (i : Fin s) (z : Z s) :
    wirtinger false i (fun x => conj (f x)) z = conj (wirtinger true i f z) := by
  have eq : fderiv ℝ (fun x => conj (f x)) z = Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) :=
    (Complex.conjCLE.hasFDerivAt.comp z ((hf.differentiable (by simp) z).hasFDerivAt)).fderiv
  simp only [w_expand,eq,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply,map_mul,map_add,map_inv₀,map_ofNat,Complex.conj_I,if_false,if_true,
    Bool.false_eq_true]

theorem compact_w {f : Scalar s} (cf : HasCompactSupport f) (b : Bool) (i : Fin s) :
    HasCompactSupport (wirtinger b i f) := by
  exact ((cf.fderiv_apply ℝ _).add ((cf.fderiv_apply ℝ _).mul_left (f := fun _ => _))).mul_left

/-- In the scalar Green identity only the first section needs compact support. -/
theorem scalar_green {f g : Scalar s} (hf : Smooth f) (cf : HasCompactSupport f)
    (hg : Smooth g) (i : Fin s) :
    (∫ z, conj (wirtinger true i f z) * g z) = -∫ z, conj (f z) * wirtinger false i g z := by
  have hs : Smooth (fun z => conj (f z)) := Complex.conjCLE.contDiff.comp hf
  have hc : HasCompactSupport (fun z => conj (f z)) := cf.comp_left (map_zero _)
  have h := integral_wirtinger (hs.mul hg) hc.mul_right false i
  have e (z : Z s) : wirtinger false i (fun z => conj (f z)*g z) z =
      conj (wirtinger true i f z)*g z + conj (f z)*wirtinger false i g z := by
    rw [w_prod (hs.differentiable (by simp) z) (hg.differentiable (by simp) z),wirtinger_conj hf]
    ring
  change (∫ z, wirtinger false i (fun z => conj (f z)*g z) z) = 0 at h
  simp_rw [e] at h
  have h1 : Continuous (fun z => conj (wirtinger true i f z) * g z) :=
    ((Complex.conjCLE.contDiff.comp (w_smooth hf true i)).mul hg).continuous
  have h2 := (hs.mul (w_smooth hg false i)).continuous
  rw [integral_add (h1.integrable_of_hasCompactSupport (((compact_w cf true i).comp_left (map_zero _)).mul_right))
    (h2.integrable_of_hasCompactSupport hc.mul_right)] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The column of the metric dual, including the coordinate volume density. -/
def mass (H : KahlerChern.Metric s q) (ρ : Scalar s) (g : Section s q) (u : Fin q) (z : Z s) :=
  ρ z * ∑ v, H u v z * g v z

def pair (H : KahlerChern.Metric s q) (ρ : Scalar s) (f g : Section s q) (z : Z s) :=
  ∑ u, conj (f u z) * mass H ρ g u z

theorem mass_smooth {H : KahlerChern.Metric s q} {ρ : Scalar s} {g : Section s q}
    (hH : ∀ u v, Smooth (H u v)) (hρ : Smooth ρ) (hg : ∀ u, Smooth (g u)) (u : Fin q) :
    Smooth (mass H ρ g u) :=
  hρ.mul (ContDiff.sum fun v _ => (hH u v).mul (hg v))

/-- The negative holomorphic derivative of the metric dual is the
metric dual of the formal adjoint of the antiholomorphic derivative. -/
theorem dual_green {H : KahlerChern.Metric s q} {ρ : Scalar s} {f g : Section s q}
    (hH : ∀ u v, Smooth (H u v)) (hρ : Smooth ρ)
    (hf : ∀ u, Smooth (f u)) (cf : ∀ u, HasCompactSupport (f u)) (hg : ∀ u, Smooth (g u))
    (i : Fin s) :
    (∫ z, pair H ρ (KahlerChern.nablaBar i f) g z) =
      -∫ z, ∑ u, conj (f u z) * wirtinger false i (mass H ρ g u) z := by
  have hm := mass_smooth hH hρ hg
  have in₁ (u : Fin q) : Integrable (fun z => conj (wirtinger true i (f u) z) * mass H ρ g u z) :=
    (((Complex.conjCLE.contDiff.comp (w_smooth (hf u) true i)).mul (hm u)).continuous).integrable_of_hasCompactSupport
      (((compact_w (cf u) true i).comp_left (map_zero _)).mul_right)
  have in₂ (u : Fin q) : Integrable (fun z => conj (f u z) * wirtinger false i (mass H ρ g u) z) :=
    (((Complex.conjCLE.contDiff.comp (hf u)).mul (w_smooth (hm u) false i)).continuous).integrable_of_hasCompactSupport
      (((cf u).comp_left (map_zero _)).mul_right)
  unfold pair KahlerChern.nablaBar
  rw [integral_finset_sum _ (fun u _ => in₁ u), integral_finset_sum _ (fun u _ => in₂ u),
    ←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun u _ => scalar_green (hf u) (cf u) (hm u) i)

/-- With invertible metric and density, pulling the dual formula back to
columns yields the formal adjoint on actual sections. -/
def adjoint (H : KahlerChern.Metric s q) (ρ : Scalar s) (i : Fin s) (g : Section s q)
    (u : Fin q) (z : Z s) : ℂ :=
  (- (ρ z)⁻¹) * ((KahlerChern.matrix H z)⁻¹.mulVec
    (fun v => wirtinger false i (mass H ρ g v) z)) u

theorem mass_adjoint {H : KahlerChern.Metric s q} {ρ : Scalar s} (i : Fin s)
    (g : Section s q) (u : Fin q) (z : Z s)
    (det : IsUnit (KahlerChern.matrix H z).det) (pos : ρ z ≠ 0) :
    mass H ρ (adjoint H ρ i g) u z = -wirtinger false i (mass H ρ g u) z := by
  let A := KahlerChern.matrix H z
  let w := fun v => wirtinger false i (mass H ρ g v) z
  have undo : A.mulVec (A⁻¹.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ det, Matrix.one_mulVec]
  have eq : ∑ v, H u v z * adjoint H ρ i g v z = (-(ρ z)⁻¹) * A.mulVec (A⁻¹.mulVec w) u := by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change H u v z * (-(ρ z)⁻¹ * _) = -(ρ z)⁻¹ * (H u v z * _)
    ring
  rw [mass,eq,undo]
  change ρ z * (- (ρ z)⁻¹ * w u) = -w u
  field_simp <;> ring

theorem adjoint_green {H : KahlerChern.Metric s q} {ρ : Scalar s} {f g : Section s q}
    (hH : ∀ u v, Smooth (H u v)) (hρ : Smooth ρ)
    (hdet : ∀ z, IsUnit (KahlerChern.matrix H z).det) (hpos : ∀ z, ρ z ≠ 0)
    (hf : ∀ u, Smooth (f u)) (cf : ∀ u, HasCompactSupport (f u)) (hg : ∀ u, Smooth (g u))
    (i : Fin s) :
    (∫ z, pair H ρ (KahlerChern.nablaBar i f) g z) =
      ∫ z, pair H ρ f (adjoint H ρ i g) z := by
  rw [dual_green hH hρ hf cf hg i, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  simp only [pair, mass_adjoint i g _ z (hdet z) (hpos z), mul_neg, Finset.sum_neg_distrib]

#print axioms adjoint_green
#print axioms integral_wirtinger
#print axioms scalar_green
end ADMath.ChartGreen
