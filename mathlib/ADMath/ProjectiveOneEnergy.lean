import ADMath.ProjectiveTorsion

/-! Bochner's energy identity for one-forms with the actual Fubini–Study
base metric and actual nonconstant Hermitian coefficient metric. -/
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate ContDiff
namespace ADMath.ProjectiveOneEnergy
open ProjectiveCurvature ChartGreen KahlerChern MatrixBochner MatrixOneBochner ChartMetricGreen
open ProjectiveRaisedOne ProjectiveTorsion ProjectiveOneForms
variable {s q t : ℕ}

abbrev Two (s q : ℕ) := Fin s → One s q

def flip (U : Two s q) : Two s q := fun i j => U j i

/-- Product Hermitian metric on a pair of antiholomorphic covector indices. -/
def tensorPoint (W : Metric s q) (U V : Two s q) (z : Z s) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, (cotangent z i k * cotangent z j l) * point W (U i j) (V k l) z

theorem tensor_flip (W : Metric s q) (U V : Two s q) (z : Z s) :
    tensorPoint W (flip U) (flip V) z = tensorPoint W U V z := by
  unfold tensorPoint flip
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm (cotangent z j l) (cotangent z i k)]

private theorem point_sub_sub (W : Metric s q) (u v f g : Section s q) (z : Z s) :
    point W (u-v) (f-g) z =
      point W u f z-point W u g z - (point W v f z-point W v g z) := by
  simp only [point,Pi.sub_apply,map_sub,mul_sub,sub_mul,Finset.sum_sub_distrib]
  ring

theorem tensor_skew (W : Metric s q) (V : Two s q) (z : Z s) :
    (2:ℂ)⁻¹ * tensorPoint W (V-flip V) (V-flip V) z +
      tensorPoint W V (flip V) z = tensorPoint W V V z := by
  have ex : tensorPoint W (V-flip V) (V-flip V) z = tensorPoint W V V z -
      tensorPoint W V (flip V) z - (tensorPoint W (flip V) V z - tensorPoint W (flip V) (flip V) z) := by
    unfold tensorPoint
    simp only [Pi.sub_apply,point_sub_sub,mul_sub,Finset.sum_sub_distrib]
  have eq := tensor_flip W V (flip V) z
  have f : flip (flip V) = V := rfl
  rw [f] at eq
  rw [ex,tensor_flip,eq]
  ring

private theorem scaled_point (W : Metric s q) (a b : Scalar s) (u v : Section s q) (z : Z s) :
    point W (fun l y => a y*u l y) (fun l y => b y*v l y) z = conj (a z)*b z*point W u v z := by
  simp only [point,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem raised_point (W : Metric s q) (f g : One s q) (i j : Fin s) (z : Z s) :
    point W (raise f i) (raise g j) z = ∑ l, ∑ k,
      cotangent z l i * cotangent z j k * point W (f l) (g k) z := by
  have eq (v : One s q) (a : Fin s) : raise v a =
      ∑ l : Fin s, (fun b y => cotangent y a l*v l b y : Section s q) := by
    funext b y
    simp only [Finset.sum_apply,raise]
  rw [eq f i,eq g j,point_sum_left]
  simp_rw [point_sum_right,scaled_point,cot_hermitian]

private theorem cycle_four {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  exact Finset.sum_comm

theorem raised_cross (W : Metric s q) (u : One s q) (z : Z s) :
    (∑ i, ∑ j, point W (nablaBar j (raise u i)) (nablaBar i (raise u j)) z) =
      tensorPoint W (covariant u) (flip (covariant u)) z := by
  simp_rw [←raise_covariant u,raised_point]
  rw [cycle_four]
  unfold tensorPoint flip
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm (cotangent z j l) (cotangent z i k)]

theorem local_energy (W : Metric s q) (u : One s q) (hu : ∀ i, Test (u i)) (z : Z s) :
    (2:ℂ)⁻¹ * tensorPoint W (exterior u) (exterior u) z +
    (∑ i, ∑ j, point W (nablaBar j (raise u i)) (nablaBar i (raise u j)) z) =
      tensorPoint W (covariant u) (covariant u) z := by
  have h : exterior u = covariant u - flip (covariant u) := by
    funext i j; exact torsion_free u hu i j
  rw [h,raised_cross]
  exact tensor_skew .. 

theorem tensor_integrable (W : Metric s q) (hW : Regular W) (U V : Two s q)
    (hU : ∀ i j, Test (U i j)) (cU : ∀ i j, Compact (U i j)) (hV : ∀ i j, Test (V i j)) :
    Integrable (tensorPoint W U V) := by
  apply integrable_finset_sum; intro i _
  apply integrable_finset_sum; intro j _
  apply integrable_finset_sum; intro k _
  apply integrable_finset_sum; intro l _
  simp only [point,Finset.mul_sum]
  apply integrable_finset_sum; intro a _
  apply integrable_finset_sum; intro b _
  apply (ContDiff.continuous (n := (∞ : WithTop ℕ∞))
    (((cot_smooth i k).mul (cot_smooth j l)).mul
      ((Complex.conjCLE.contDiff.comp (hU i j a)).mul ((hW a b).mul (hV k l b))))).integrable_of_hasCompactSupport
  exact (((cU i j a).comp_left (map_zero _)).mul_right).mul_left

def curl (W : Metric s q) (u : One s q) : ℂ := (2:ℂ)⁻¹ * ∫ z, tensorPoint W (exterior u) (exterior u) z
def rough (W : Metric s q) (u : One s q) : ℂ := ∫ z, tensorPoint W (covariant u) (covariant u) z

/-- This is the full (0,1) basic identity on an actual Fubini–Study
chart, with the adjoint from the geometric Green theorem. -/
theorem bochner (H : Metric s q) (hH : Regular H) (nd : Nonsingular H) (hs : Hermitian H)
    (u : One s q) (hu : ∀ i, Test (u i)) (cu : ∀ i, Compact (u i)) :
    let W := weighted H
    curl W u + pairing W (actualStar H u) (actualStar H u) = rough W u + curvatureEnergy W (raise u) := by
  let W := weighted H
  have mw : Regular W := weighted_smooth hH
  have t (i j) : Test (exterior u i j) := fun v => (w_smooth (hu j v) true i).sub (w_smooth (hu i v) true j)
  have c (i j) : Compact (exterior u i j) := by
    intro v
    change HasCompactSupport (wirtinger true i (u j v) - wirtinger true j (u i v))
    rw [sub_eq_add_neg]
    exact (compact_w (cu j v) true i).add ((compact_w (cu i v) true j).comp_left (g := fun w : ℂ => -w) neg_zero)
  have e := tensor_integrable W mw (exterior u) (exterior u) t c t
  have mix (i j) := point_integrable W mw (bar_smooth j (raised_smooth hu i))
    (fun v => compact_w (raised_compact cu i v) true j) (bar_smooth i (raised_smooth hu j))
  have ie : Integrable (fun z => ∑ i, ∑ j, point W (nablaBar j (raise u i)) (nablaBar i (raise u j)) z) :=
    integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => mix i j))
  have m : mixed W (raise u) = ∫ z, ∑ i, ∑ j, point W (nablaBar j (raise u i)) (nablaBar i (raise u j)) z := by
    unfold mixed pairing
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => mix i j))]
    exact Finset.sum_congr rfl (fun i _ => (integral_finset_sum _ (fun j _ => mix i j)).symm)
  have eq : curl W u + mixed W (raise u) = rough W u := by
    rw [curl,m,←integral_const_mul,←integral_add (e.const_mul _) ie]
    exact integral_congr_ae (ae_of_all _ (local_energy W u hu))
  dsimp only
  rw [adjoint_energy H hH nd hs u hu cu,←add_assoc]
  exact congrArg (· + curvatureEnergy W (raise u)) eq

theorem twisted_bochner (k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (u : One s q) (hu : ∀ i, Test (u i)) (cu : ∀ i, Compact (u i)) :
    let H := twistedGram k r F
    let W := weighted H
    curl W u + pairing W (actualStar H u) (actualStar H u) = rough W u + curvatureEnergy W (raise u) :=
  bochner _ (twistedGram_smooth k hr F) (twisted_det k hr hF) (twisted_hermitian k r F) u hu cu

#print axioms twisted_bochner
end ADMath.ProjectiveOneEnergy
