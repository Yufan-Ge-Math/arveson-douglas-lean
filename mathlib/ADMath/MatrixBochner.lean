import ADMath.ProjectiveProbabilityGreen

/-! The mixed Bochner commutators of a nonconstant Hermitian bundle metric
in an arbitrary-dimensional affine coordinate chart. -/
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate ContDiff
namespace ADMath.MatrixBochner
open ProjectiveCurvature ChartGreen KahlerChern ChartChernAdjoint ChartMetricGreen
variable {s q t : ℕ}

abbrev Regular (H : Metric s q) := ∀ u v, Smooth (H u v)
abbrev Nonsingular (H : Metric s q) := ∀ z, IsUnit (matrix H z).det
abbrev Hermitian (H : Metric s q) := ∀ u v z, conj (H u v z) = H v u z
abbrev Test (f : Section s q) := ∀ u, Smooth (f u)
abbrev Compact (f : Section s q) := ∀ u, HasCompactSupport (f u)

def point (H : Metric s q) (f g : Section s q) (z : Z s) : ℂ :=
  ∑ u, ∑ v, conj (f u z) * (H u v z * g v z)

def pairing (H : Metric s q) (f g : Section s q) := ∫ z, point H f g z

theorem point_eq (H : Metric s q) (f g : Section s q) (z : Z s) :
    point H f g z = pair H (fun _ => 1) f g z := by
  simp only [point,pair,mass,one_mul,Finset.mul_sum]

theorem pair_star (H : Metric s q) (hH : Hermitian H) (f g : Section s q) :
    conj (pairing H f g) = pairing H g f := by
  unfold pairing
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with z
  simp only [point,map_sum,map_mul,Complex.conj_conj,hH]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem inverse_smooth (H : Metric s q) (hH : Regular H) (nd : Nonsingular H) (u v : Fin q) :
    Smooth (inverse H u v) := by
  have detSmooth {B : Z s → Matrix (Fin q) (Fin q) ℂ} (hB : ∀ i j, Smooth fun z => B z i j) :
      Smooth (fun z => (B z).det) := by
    simp only [Matrix.det_apply']
    apply ContDiff.sum
    intro σ _
    exact contDiff_const.mul (contDiff_prod (fun k _ => hB _ _))
  unfold inverse
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,Matrix.adjugate_apply]
  apply ((detSmooth (B := matrix H) hH).inv (fun z => (nd z).ne_zero)).mul
  apply detSmooth
  intro i j
  by_cases hi : i=v
  · simp only [Matrix.updateRow_apply,if_pos hi]
    exact contDiff_const
  · simpa only [Matrix.updateRow_apply,if_neg hi] using hH i j

theorem connection_smooth (H : Metric s q) (hH : Regular H) (nd : Nonsingular H) (i : Fin s)
    (u v : Fin q) : Smooth (christoffel H i u v) :=
  ContDiff.sum (fun j _ => (inverse_smooth H hH nd u j).mul (w_smooth (hH j v) false i))

theorem nabla_smooth (H : Metric s q) (hH : Regular H) (nd : Nonsingular H) (i : Fin s)
    {f : Section s q} (hf : Test f) : Test (nabla H i f) := fun u =>
  (w_smooth (hf u) false i).add (ContDiff.sum fun j _ => (connection_smooth H hH nd i u j).mul (hf j))

private theorem sum_compact {ι : Type*} [Fintype ι] (f : ι → Scalar s) (cf : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (fun z => ∑ i, f i z) := by
  classical
  have h (S : Finset ι) : HasCompactSupport (fun z => ∑ i ∈ S, f i z) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (HasCompactSupport.zero : HasCompactSupport (0 : Scalar s))
    | insert i S hi ih => simp only [Finset.sum_insert hi]; exact (cf i).add ih
  exact h Finset.univ

theorem nabla_compact (H : Metric s q) (i : Fin s) {f : Section s q} (cf : Compact f) :
    Compact (nabla H i f) := fun u =>
  (compact_w (cf u) false i).add (sum_compact _ (fun j => (cf j).mul_left))

theorem bar_smooth (i : Fin s) {f : Section s q} (hf : Test f) : Test (nablaBar i f) :=
  fun u => w_smooth (hf u) true i

theorem point_integrable (H : Metric s q) (hH : Regular H) {f g : Section s q}
    (hf : Test f) (cf : Compact f) (hg : Test g) : Integrable (point H f g) := by
  apply integrable_finset_sum
  intro u _
  apply integrable_finset_sum
  intro v _
  exact ((Complex.conjCLE.contDiff.comp (hf u)).mul ((hH u v).mul (hg v))).continuous.integrable_of_hasCompactSupport
    (((cf u).comp_left (map_zero _)).mul_right)

/-- Integration by parts identifies the true Chern derivative as minus the
coordinate formal adjoint in the volume convention that absorbs density into H. -/
theorem green (H : Metric s q) (hH : Regular H) (nd : Nonsingular H) (i : Fin s)
    {f g : Section s q} (hf : Test f) (cf : Compact f) (hg : Test g) :
    pairing H (nablaBar i f) g = -pairing H f (nabla H i g) := by
  have h := adjoint_green (H := H) (ρ := fun _ => 1) hH contDiff_const nd
    (fun _ => one_ne_zero) hf cf hg i
  have e (u : Fin q) (z : Z s) : adjoint H (fun _ => 1) i g u z = -nabla H i g u z := by
    rw [adjoint_eq_chern hH (show Smooth (fun _ : Z s => (1:ℂ)) from contDiff_const) hg i u z (nd z) one_ne_zero]
    have zero : wirtinger false i (fun _ : Z s => (1:ℂ)) z = 0 := by
      change (2:ℂ)⁻¹ * (fderiv ℝ (fun _ : Z s => (1:ℂ)) z _ + _ * fderiv ℝ (fun _ : Z s => (1:ℂ)) z _) = 0
      simp
    rw [zero,mul_zero,zero_mul,add_zero]
  unfold pairing
  simp_rw [point_eq]
  rw [h,← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  simp only [pair,mass,e,mul_neg,Finset.sum_neg_distrib]

/-- Curvature as the antiholomorphic derivative of the actual matrix H⁻¹∂H. -/
def curvature (H : Metric s q) (j i : Fin s) (g : Section s q) (u : Fin q) (z : Z s) : ℂ :=
  -∑ v, (wirtinger true i (christoffel H j u v) z) * g v z

theorem commutator (H : Metric s q) (hH : Regular H) (nd : Nonsingular H) (i j : Fin s)
    {g : Section s q} (hg : Test g) (u : Fin q) (z : Z s) :
    nabla H j (nablaBar i g) u z - nablaBar i (nabla H j g) u z = curvature H j i g u z := by
  unfold nabla nablaBar curvature
  rw [w_add ((w_smooth (hg u) false j).differentiable (by simp) z)
    ((ContDiff.sum (fun v _ => (connection_smooth H hH nd j u v).mul (hg v))).differentiable (by simp) z),
    w_sum (fun v => ((connection_smooth H hH nd j u v).mul (hg v)).differentiable (by simp) z)]
  simp only [w_prod ((connection_smooth H hH nd j u _).differentiable (by simp) z)
      ((hg _).differentiable (by simp) z),Finset.sum_add_distrib]
  rw [wirtinger_commute (hg u) false true]
  simp only [mul_comm (g _ z),mul_comm (wirtinger true i (g _) z)]
  ring

theorem polarized (H : Metric s q) (hH : Regular H) (nd : Nonsingular H) (hs : Hermitian H)
    (i j : Fin s) {f g : Section s q} (hf : Test f) (cf : Compact f)
    (hg : Test g) (cg : Compact g) :
    pairing H (nabla H i f) (nabla H j g) = pairing H (nablaBar j f) (nablaBar i g) +
      pairing H f (curvature H j i g) := by
  have a := congrArg (fun z : ℂ => conj z)
    (green H hH nd i (nabla_smooth H hH nd j hg) (nabla_compact H j cg) hf)
  simp only [map_neg,pair_star H hs] at a
  have rev : pairing H (nabla H i f) (nabla H j g) = -pairing H f (nablaBar i (nabla H j g)) := by
    rw [a,neg_neg]
  rw [rev,green H hH nd j hf cf (bar_smooth i hg)]
  have eq : pairing H f (curvature H j i g) =
      pairing H f (nabla H j (nablaBar i g)) - pairing H f (nablaBar i (nabla H j g)) := by
    unfold pairing
    rw [←integral_sub (point_integrable H hH hf cf (nabla_smooth H hH nd j (bar_smooth i hg)))
      (point_integrable H hH hf cf (bar_smooth i (nabla_smooth H hH nd j hg)))]
    apply integral_congr_ae
    filter_upwards with z
    simp only [point,←commutator H hH nd i j hg,mul_sub,Finset.sum_sub_distrib]
  rw [eq]
  ring

theorem twisted_hermitian (k : ℕ) (r : ℝ) (F : Frame s t q) : Hermitian (twistedGram k r F) := by
  intro u v z
  unfold twistedGram physicalGram lineMetric
  simp only [map_mul,map_sum,Complex.conj_conj,fsDen_eq,map_inv₀,map_pow,Complex.conj_ofReal]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem twisted_polarized (k : ℕ) {r : ℝ} (hr : 0 < r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (i j : Fin s) {f g : Section s q} (hf : Test f) (cf : Compact f) (hg : Test g) (cg : Compact g) :
    let H := twistedGram k r F
    pairing H (nabla H i f) (nabla H j g) = pairing H (nablaBar j f) (nablaBar i g) +
      pairing H f (curvature H j i g) :=
  polarized _ (twistedGram_smooth k hr F) (twisted_det k hr hF) (twisted_hermitian k r F) i j hf cf hg cg

#print axioms twisted_polarized
end ADMath.MatrixBochner
