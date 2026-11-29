import ADMath.TranslatedPhysicalHessian

/-! A center-free curvature lower bound in the true physical fiber norm.
Differentiating HΓ = ∂H makes the connection-square term a single
positive square after summing the Nakano indices. -/
noncomputable section
open Matrix
open scoped ComplexConjugate ContDiff
namespace ADMath.AffinePhysicalNakano
open ProjectiveCurvature KahlerChern ChartGreen MatrixBochner TranslatedPhysicalHessian
variable {s q t : ℕ}

abbrev Vec (q : ℕ) := Fin q → ℂ
abbrev Mat (q : ℕ) := Matrix (Fin q) (Fin q) ℂ

def first (H : Metric s q) (b : Bool) (i : Fin s) (z : Z s) : Mat q :=
  fun u v => wirtinger b i (H u v) z
def second (H : Metric s q) (j i : Fin s) (z : Z s) : Mat q :=
  fun u v => wirtinger true i (wirtinger false j (H u v)) z
def gamma (H : Metric s q) (j : Fin s) (z : Z s) : Mat q := fun u v => christoffel H j u v z
def R (H : Metric s q) (j i : Fin s) (z : Z s) : Mat q :=
  fun u v => -wirtinger true i (christoffel H j u v) z

theorem curvature_vector (H : Metric s q) (j i : Fin s) (g : Section s q) (z : Z s) :
    (fun u => curvature H j i g u z) = (R H j i z).mulVec (fun u => g u z) := by
  funext u
  simp only [R,curvature,Matrix.mulVec,dotProduct,neg_mul,Finset.sum_neg_distrib]

theorem mul_gamma {H : Metric s q} (nd : Nonsingular H) (j : Fin s) (z : Z s) :
    matrix H z * gamma H j z = first H false j z := by
  change matrix H z * ((matrix H z)⁻¹ * first H false j z) = _
  rw [←Matrix.mul_assoc,(matrix H z).mul_nonsing_inv (nd z),one_mul]

theorem first_star {H : Metric s q} (hH : Regular H) (hs : Hermitian H) (i : Fin s) (z : Z s) :
    (first H false i z).conjTranspose = first H true i z := by
  ext u v
  have sw : (fun y => conj (H u v y)) = H v u := funext (hs u v)
  have e := ChartGreen.wirtinger_conj (hH u v) i z
  rw [sw] at e
  change conj (wirtinger false i (H v u) z) = _
  rw [e,Complex.conj_conj]
  rfl

theorem matrix_star {H : Metric s q} (hs : Hermitian H) (z : Z s) :
    (matrix H z).conjTranspose = matrix H z := by
  ext u v; exact hs v u z

theorem lowered_R {H : Metric s q} (hH : Regular H) (nd : Nonsingular H) (hs : Hermitian H)
    (j i : Fin s) (z : Z s) : matrix H z * R H j i z =
      (gamma H i z).conjTranspose * matrix H z * gamma H j z - second H j i z := by
  have p : (gamma H i z).conjTranspose * matrix H z = first H true i z := by
    rw [←matrix_star hs z,←Matrix.conjTranspose_mul,mul_gamma nd,first_star hH hs]
  rw [p]
  ext u v
  have eq : (fun y => ∑ a, H u a y * christoffel H j a v y) = wirtinger false j (H u v) :=
    funext (fun y => congrArg (fun M : Mat q => M u v) (mul_gamma nd j y))
  have g (a) := connection_smooth H hH nd j a v
  have d := congrArg (fun f : Scalar s => wirtinger true i f z) eq
  change wirtinger true i (fun y => ∑ a, H u a y*christoffel H j a v y) z = _ at d
  rw [w_sum (fun a => ((hH u a).mul (g a)).differentiable (by simp) z)] at d
  simp only [w_prod ((hH u _).differentiable (by simp) z) ((g _).differentiable (by simp) z),
    Finset.sum_add_distrib] at d
  simp only [Matrix.mul_apply,Matrix.sub_apply,first,gamma,R,second,matrix,mul_neg,Finset.sum_neg_distrib]
  simp_rw [mul_comm (christoffel H j _ v z) _] at d
  linear_combination -d

def form (A : Mat q) (x y : Vec q) := star x ⬝ᵥ A.mulVec y

theorem form_sub (A B : Mat q) (x y : Vec q) :
    form (A-B) x y = form A x y - form B x y := by rw [form,Matrix.sub_mulVec,dotProduct_sub]; rfl

theorem form_gh (G H K : Mat q) (x y : Vec q) :
    form (G.conjTranspose*H*K) x y = form H (G.mulVec x) (K.mulVec y) := by
  simp only [form,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star]

private theorem linear_w {H : Metric s q} (hH : Regular H) (x y : Vec q) (b : Bool) (i : Fin s) :
    wirtinger b i (scalarPair H x y) = fun z => form (first H b i z) x y := by
  have eq : scalarPair H x y = fun z => ∑ u, ∑ v, (conj (x u)*y v)*H u v z := by
    funext z
    simp only [scalarPair,KahlerChern.matrix,Matrix.mulVec,dotProduct,Pi.star_apply,Complex.star_def,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _; ring
  rw [eq]
  funext z
  have reg (u v) : Smooth (fun z => (conj (x u)*y v)*H u v z) := contDiff_const.mul (hH u v)
  rw [w_sum (fun u => (ContDiff.sum fun v _ => reg u v).differentiable (by simp) z)]
  simp only [w_sum (fun v => (reg _ v).differentiable (by simp) z),ScalarChernTwist.const_w _ (hH _ _)]
  simp only [form,first,Matrix.mulVec,dotProduct,Pi.star_apply,Complex.star_def,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _; ring

theorem second_form {H : Metric s q} (hH : Regular H) (j i : Fin s) (z : Z s) (x y : Vec q) :
    form (second H j i z) x y = wirtinger true i (wirtinger false j (scalarPair H x y)) z := by
  rw [linear_w hH x y false j]
  let J : Metric s q := fun u v => wirtinger false j (H u v)
  exact (congrFun (linear_w (H:=J) (fun u v => w_smooth (hH u v) false j) x y true i) z).symm

theorem form_sum {ι : Type*} [Fintype ι] (H : Mat q) (a : ι → Vec q) :
    (∑ i, ∑ j, form H (a i) (a j)) = form H (∑ i, a i) (∑ i, a i) := by
  have left (y : Vec q) : (∑ i, form H (a i) y) = form H (∑ i, a i) y := by
    simp only [form,dotProduct,Pi.star_apply,Complex.star_def,Finset.sum_apply,map_sum,Finset.sum_mul]
    exact Finset.sum_comm
  have right (x : Vec q) : (∑ j, form H x (a j)) = form H x (∑ j, a j) := by
    simp only [form,Matrix.mulVec,dotProduct,Finset.sum_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm]
  simp_rw [right,left]

def nakano (H : Metric s q) (z : Z s) (x : Fin s → Vec q) : ℂ :=
  ∑ i, ∑ j, form (matrix H z * R H j i z) (x i) (x j)

theorem nakano_identity {H : Metric s q} (hH : Regular H) (nd : Nonsingular H) (hs : Hermitian H)
    (z : Z s) (x : Fin s → Vec q) :
    nakano H z x =
      scalarPair H (∑ i, (gamma H i z).mulVec (x i)) (∑ i, (gamma H i z).mulVec (x i)) z -
      ∑ i, ∑ j, wirtinger true i (wirtinger false j (scalarPair H (x i) (x j))) z := by
  simp only [nakano,lowered_R hH nd hs,form_sub,form_gh,second_form hH,Finset.sum_sub_distrib,form_sum]
  rfl

/-- Intrinsic sum of squared pointwise fiber norms in the original rectangular gauge. -/
def mass (r : ℝ) (F : Frame s t q) (z : Z s) (x : Fin s → Vec q) : ℝ :=
  ∑ i, ∑ a, ‖(ChartMetricGreen.physicalColumns r F z).mulVec (x i) a‖^2

theorem gram_self (r : ℝ) (F : Frame s t q) (z : Z s) (v : Vec q) :
    scalarPair (physicalGram r F) v v z = ((∑ a, ‖(ChartMetricGreen.physicalColumns r F z).mulVec v a‖^2 : ℝ):ℂ) := by
  rw [scalarPair_columns]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem mass_nonneg (r : ℝ) (F : Frame s t q) (z : Z s) (x : Fin s → Vec q) :
    0 ≤ mass r F z x := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg fun a _ => sq_nonneg _)

theorem col_le_mass (r : ℝ) (F : Frame s t q) (z : Z s) (x : Fin s → Vec q) (i : Fin s) :
    ‖(ChartMetricGreen.physicalColumns r F z).mulVec (x i)‖ ≤ Real.sqrt (mass r F z x) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro a
  apply Real.le_sqrt_of_sq_le
  exact (Finset.single_le_sum (f:= fun a => ‖(ChartMetricGreen.physicalColumns r F z).mulVec (x i) a‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans (Finset.single_le_sum
      (f:=fun i => ∑ a, ‖(ChartMetricGreen.physicalColumns r F z).mulVec (x i) a‖^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- A single constant works for all centers of the complete affine chart,
rank of the frame, frame orientations, and scales 0 < r ≤ 1. -/
theorem physical_nakano_lower (s t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℕ} {r : ℝ}, 0<r → r≤1 → ∀ {F : Frame s t q},
      IsOrthonormalFrame F → ∀ (z : Z s) (x : Fin s → Vec q),
      -(C/r^2) * mass r F z x ≤ (nakano (physicalGram r F) z x).re := by
  obtain ⟨B,b0,bound⟩ := physical_hessian_uniform s t
  refine ⟨(s:ℝ)*(s:ℝ)*B,by positivity,?_⟩
  intro q r hr h1 F hF z x
  let H := physicalGram r F
  let E := mass r F z x
  let φ := fun i j : Fin s => wirtinger true i (wirtinger false j (scalarPair H (x i) (x j))) z
  have e0 : 0 ≤ E := mass_nonneg .. 
  have br (i j : Fin s) : (φ i j).re ≤ (B/r^2)*E := by
    apply (Complex.re_le_norm _).trans
    rw [show B/r^2*E = B*E/r^2 by ring]
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [mul_comm]
    apply (bound hr h1 F z (x i) (x j) j i).trans
    calc
      _ ≤ B * Real.sqrt E * Real.sqrt E := by
        gcongr
        · exact col_le_mass r F z x i
        · exact col_le_mass r F z x j
      _ = B*E := by rw [mul_assoc,Real.mul_self_sqrt e0]
  have sumbr : (∑ i, ∑ j, φ i j).re ≤ (s:ℝ)*(s:ℝ)*B/r^2*E := by
    simp only [Complex.re_sum]
    calc
      _ ≤ ∑ _i : Fin s, ∑ _j : Fin s, B/r^2*E := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => br i j
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hs : Hermitian H := by
    intro u v y
    exact congrArg (fun M : Mat q => M v u) (by
      rw [show matrix H y = _ from ChartMetricGreen.physical_eq r F y,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose] : (matrix H y).conjTranspose = matrix H y)
  let v := ∑ i, (gamma H i z).mulVec (x i)
  have pos : 0 ≤ (scalarPair H v v z).re := by
    change 0 ≤ (scalarPair (physicalGram r F) v v z).re
    rw [gram_self,Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  change -(_/r^2)*E ≤ (nakano H z x).re
  rw [nakano_identity (physicalGram_smooth hr F) (ChartMetricGreen.physical_det hr hF) hs]
  change _ ≤ (scalarPair H v v z - ∑ i, ∑ j, φ i j).re
  rw [Complex.sub_re]
  linarith

#print axioms physical_nakano_lower
#print axioms nakano_identity
end ADMath.AffinePhysicalNakano
