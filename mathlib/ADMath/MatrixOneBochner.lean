import ADMath.MatrixBochner

/-! The Euclidean Morrey–Kohn identity for bundle-valued (0,1)-forms
with nonconstant Hermitian fiber metric in every base dimension. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ContDiff
namespace ADMath.MatrixOneBochner
open ProjectiveCurvature ChartGreen KahlerChern MatrixBochner ChartMetricGreen
variable {s q t : ℕ}
abbrev One (s q : ℕ) := Fin s → Section s q

theorem point_add_left (H : Metric s q) (f g v : Section s q) (z : Z s) :
    point H (f+g) v z = point H f v z + point H g v z := by
  simp only [point,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

theorem point_add_right (H : Metric s q) (f g v : Section s q) (z : Z s) :
    point H v (f+g) z = point H v f z + point H v g z := by
  simp only [point,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem point_sum_left {ι : Type*} [Fintype ι] (H : Metric s q) (f : ι → Section s q)
    (g : Section s q) (z : Z s) : point H (∑ a, f a) g z = ∑ a, point H (f a) g z := by
  classical
  have e (T : Finset ι) : point H (∑ a ∈ T, f a) g z = ∑ a ∈ T, point H (f a) g z := by
    induction T using Finset.induction_on with
    | empty => simp [point]
    | insert a T ha ih => simp only [Finset.sum_insert ha,point_add_left,ih]
  exact e Finset.univ

theorem point_sum_right {ι : Type*} [Fintype ι] (H : Metric s q) (f : ι → Section s q)
    (g : Section s q) (z : Z s) : point H g (∑ a, f a) z = ∑ a, point H g (f a) z := by
  classical
  have e (T : Finset ι) : point H g (∑ a ∈ T, f a) z = ∑ a ∈ T, point H g (f a) z := by
    induction T using Finset.induction_on with
    | empty => simp [point]
    | insert a T ha ih => simp only [Finset.sum_insert ha,point_add_right,ih]
  exact e Finset.univ

theorem pairing_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (H : Metric s q) (hH : Regular H)
    (f : ι → Section s q) (g : κ → Section s q) (hf : ∀ i, Test (f i)) (cf : ∀ i, Compact (f i))
    (hg : ∀ j, Test (g j)) :
    pairing H (∑ i, f i) (∑ j, g j) = ∑ i, ∑ j, pairing H (f i) (g j) := by
  have h (i j) := point_integrable H hH (hf i) (cf i) (hg j)
  unfold pairing
  simp_rw [point_sum_left H f,point_sum_right H g]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => h i j))]
  exact Finset.sum_congr rfl (fun i _ => integral_finset_sum _ (fun j _ => h i j))

theorem pairing_sub_square (H : Metric s q) (hH : Regular H) {f g : Section s q}
    (hf : Test f) (cf : Compact f) (hg : Test g) (cg : Compact g) :
    pairing H (f-g) (f-g) = pairing H f f + pairing H g g - pairing H f g - pairing H g f := by
  let A := point H f f
  let B := point H f g
  let C := point H g f
  let D := point H g g
  have eq (z : Z s) :
      point H (f-g) (f-g) z = (point H f f z-point H f g z) - (point H g f z-point H g g z) := by
    simp only [point,Pi.sub_apply,map_sub,sub_mul,mul_sub,Finset.sum_sub_distrib]
    ring
  unfold pairing
  simp_rw [eq]
  have ab : Integrable (fun z => A z - B z) := (point_integrable H hH hf cf hf).sub (point_integrable H hH hf cf hg)
  have cd : Integrable (fun z => C z - D z) := (point_integrable H hH hg cg hf).sub (point_integrable H hH hg cg hg)
  rw [integral_sub ab cd,
    integral_sub (point_integrable H hH hf cf hf) (point_integrable H hH hf cf hg),
    integral_sub (point_integrable H hH hg cg hf) (point_integrable H hH hg cg hg)]
  ring

def gradient (u : One s q) (i j : Fin s) := nablaBar i (u j)

/-- The antisymmetric components of the actual exterior derivative. -/
def exterior (u : One s q) (i j : Fin s) := gradient u i j - gradient u j i

/-- The sign of the adjoint is the usual negative divergence. -/
def divergence (H : Metric s q) (u : One s q) : Section s q := -∑ i, nabla H i (u i)

def curlEnergy (H : Metric s q) (u : One s q) : ℂ :=
  (2:ℂ)⁻¹ * ∑ i, ∑ j, pairing H (exterior u i j) (exterior u i j)

def roughEnergy (H : Metric s q) (u : One s q) : ℂ :=
  ∑ i, ∑ j, pairing H (gradient u i j) (gradient u i j)

def curvatureEnergy (H : Metric s q) (u : One s q) : ℂ :=
  ∑ i, ∑ j, pairing H (u i) (curvature H j i (u j))

theorem curl_formula (H : Metric s q) (hH : Regular H) (u : One s q)
    (hu : ∀ i, Test (u i)) (cu : ∀ i, Compact (u i)) :
    curlEnergy H u = roughEnergy H u -
      ∑ i, ∑ j, pairing H (gradient u j i) (gradient u i j) := by
  have hh (i j) : Test (gradient u i j) := bar_smooth i (hu j)
  have hc (i j) : Compact (gradient u i j) := fun v => compact_w (cu j v) true i
  let G (i j : Fin s) := pairing H (gradient u i j) (gradient u i j)
  let M (i j : Fin s) := pairing H (gradient u j i) (gradient u i j)
  calc
    _ = (2:ℂ)⁻¹ * ∑ i, ∑ j, (G i j+G j i-M j i-M i j) := by
      unfold curlEnergy
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact pairing_sub_square H hH (hh i j) (hc i j) (hh j i) (hc j i)
    _ = (∑ i, ∑ j, G i j) - (∑ i, ∑ j, M i j) := by
      simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
      rw [show (∑ i, ∑ j, G j i) = ∑ i, ∑ j, G i j from Finset.sum_comm,
        show (∑ i, ∑ j, M j i) = ∑ i, ∑ j, M i j from Finset.sum_comm]
      ring
    _ = _ := rfl

theorem paired_neg (H : Metric s q) (f g : Section s q) : pairing H (-f) (-g) = pairing H f g := by
  simp only [pairing,point,Pi.neg_apply,map_neg,mul_neg,neg_mul,neg_neg]

/-- Exact integrated Bochner identity, including every off-diagonal
curvature coefficient and no first-order error or assumed Kähler identity. -/
theorem bochner (H : Metric s q) (hH : Regular H) (nd : Nonsingular H) (hs : Hermitian H)
    (u : One s q) (hu : ∀ i, Test (u i)) (cu : ∀ i, Compact (u i)) :
    curlEnergy H u + pairing H (divergence H u) (divergence H u) =
      roughEnergy H u + curvatureEnergy H u := by
  rw [curl_formula H hH u hu cu,divergence,paired_neg,
    pairing_sum H hH _ _ (fun i => nabla_smooth H hH nd i (hu i))
      (fun i => nabla_compact H i (cu i)) (fun i => nabla_smooth H hH nd i (hu i))]
  simp only [curvatureEnergy,polarized H hH nd hs _ _ (hu _) (cu _) (hu _) (cu _),Finset.sum_add_distrib,gradient]
  ring

theorem twisted_bochner (k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (u : One s q) (hu : ∀ i, Test (u i)) (cu : ∀ i, Compact (u i)) :
    let H := twistedGram k r F
    curlEnergy H u + pairing H (divergence H u) (divergence H u) =
      roughEnergy H u + curvatureEnergy H u :=
  bochner _ (twistedGram_smooth k hr F) (twisted_det k hr hF) (twisted_hermitian k r F) u hu cu

#print axioms twisted_bochner
end ADMath.MatrixOneBochner
