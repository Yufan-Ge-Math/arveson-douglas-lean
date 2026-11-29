import ADMath.PenalizedNakano
import ADMath.MatrixExteriorBochner
import ADMath.FormCurvature

/-! The actual Euclidean differential and matrix adjoint have an order-n
spectral gap on compactly supported smooth forms in every positive degree.
The exterior symbols and curvature are contracted in the same ordered basis. -/
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate ContDiff
namespace ADMath.PenalizedExteriorGap
open ProjectiveCurvature KahlerChern KahlerForm ChartGreen MatrixBochner MatrixExteriorBochner
open ExteriorIncidence AffinePhysicalNakano TranslatedPhysicalHessian PenalizedNakano
variable {s q t : ℕ}

abbrev Face (s : ℕ) := Finset (Fin s)
def C (i : Fin s) := (wedge i).conjTranspose
def coeff (u : Forms s q) (z : Z s) (J : Face s) : Vec q := fun v => u J v z
def contracted (u : Forms s q) (z : Z s) (K : Face s) (i : Fin s) : Vec q :=
  fun v => (C i).mulVec (fun J => coeff u z J v) K

private theorem form_left {ι : Type*} [Fintype ι] (A : Mat q) (x : ι → Vec q) (y : Vec q) (c : ι → ℂ) :
    form A (fun k => ∑ J, c J*x J k) y = ∑ J, conj (c J)*form A (x J) y := by
  simp only [form,dotProduct,Pi.star_apply,Complex.star_def,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

private theorem form_right {ι : Type*} [Fintype ι] (A : Mat q) (x : Vec q) (y : ι → Vec q) (c : ι → ℂ) :
    form A x (fun k => ∑ J, c J*y J k) = ∑ J, c J*form A x (y J) := by
  simp only [form,Matrix.mulVec,dotProduct,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro J _
  ring

private theorem contracted_form (A : Mat q) (u : Forms s q) (z : Z s) (K : Face s) (i j : Fin s) :
    form A (contracted u z K i) (contracted u z K j) =
      ∑ J, ∑ L, (conj (C i K J)*C j K L)*form A (coeff u z J) (coeff u z L) := by
  change form A (fun v => ∑ J, C i K J*coeff u z J v) (fun v => ∑ L, C j K L*coeff u z L v) = _
  rw [form_left]
  simp only [form_right,Finset.mul_sum,mul_assoc]

theorem point_curv (H : Metric s q) (u : Forms s q) (z : Z s) (i j : Fin s) (J L : Face s) :
    form (matrix H z * R H j i z) (coeff u z J) (coeff u z L) =
      point H (u J) (curvature H j i (u L)) z := by
  rw [form,←Matrix.mulVec_mulVec,show (R H j i z).mulVec (coeff u z L) = _ from (curvature_vector H j i (u L) z).symm]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Matrix.mulVec,point,coeff,matrix,Finset.mul_sum]

abbrev Term (s : ℕ) := Fin s × Fin s × Face s × Face s
def kernelTerm (H : Metric s q) (u : Forms s q) (J : Term s) (z : Z s) : ℂ :=
  symbolGram C J.1 J.2.1 J.2.2.1 J.2.2.2 * point H (u J.2.2.1) (curvature H J.2.1 J.1 (u J.2.2.2)) z

theorem contraction_expansion (H : Metric s q) (u : Forms s q) (z : Z s) :
    (∑ K, AffinePhysicalNakano.nakano H z (contracted u z K)) = ∑ J : Term s, kernelTerm H u J z := by
  let f := fun (K : Face s) (J : Term s) => (conj (C J.1 K J.2.2.1)*C J.2.1 K J.2.2.2) *
    point H (u J.2.2.1) (curvature H J.2.1 J.1 (u J.2.2.2)) z
  have one (K : Face s) : AffinePhysicalNakano.nakano H z (contracted u z K) = ∑ J : Term s, f K J := by
    simp only [AffinePhysicalNakano.nakano,contracted_form,point_curv,Fintype.sum_prod_type,f]
  rw [show (∑ K, AffinePhysicalNakano.nakano H z (contracted u z K)) = ∑ K, ∑ J : Term s, f K J from
    Finset.sum_congr rfl fun K _ => one K,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  simp only [f,←Finset.sum_mul,kernelTerm,symbolGram,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]

theorem curvature_test {H : Metric s q} (hH : Regular H) (nd : Nonsingular H)
    (i j : Fin s) {g : ChartGreen.Section s q} (hg : Test g) : Test (curvature H j i g) := fun u =>
  (ContDiff.sum (fun v _ => (w_smooth (connection_smooth H hH nd j u v) true i).mul (hg v))).neg

theorem kernel_integrable {H : Metric s q} (hH : Regular H) (nd : Nonsingular H) {u : Forms s q}
    (hu : ∀ J, Test (u J)) (cu : ∀ J, Compact (u J)) (J : Term s) :
    Integrable (kernelTerm H u J) :=
  (point_integrable H hH (hu _) (cu _) (curvature_test hH nd _ _ (hu _))).const_mul _

theorem curvature_integral {H : Metric s q} (hH : Regular H) (nd : Nonsingular H) {u : Forms s q}
    (hu : ∀ J, Test (u J)) (cu : ∀ J, Compact (u J)) :
    curv H u = ∫ z, ∑ K, AffinePhysicalNakano.nakano H z (contracted u z K) := by
  simp_rw [contraction_expansion,integral_finset_sum _ (fun J _ => kernel_integrable hH nd hu cu J)]
  simp only [curv,bracket,symbolGram,curvKernel,Fintype.sum_prod_type,kernelTerm,integral_const_mul,pairing,C]

def homogeneous (p : ℕ) (u : Forms s q) : Prop := ∀ J : Face s, J.card ≠ p → u J = 0

theorem face_count (p : ℕ) (H : Metric s q) (u : Forms s q) (hp : homogeneous (p+1) u) (z : Z s) :
    (∑ K, ∑ i, (scalarPair H (contracted u z K i) (contracted u z K i) z).re) =
    ((p:ℝ)+1) * ∑ J, (scalarPair H (coeff u z J) (coeff u z J) z).re := by
  let e := fun J : Face s => (scalarPair H (coeff u z J) (coeff u z J) z).re
  have zero (J : Face s) (hJ : J.card ≠ p+1) : e J = 0 := by
    have hv : coeff u z J = 0 := by funext v; simp [coeff,hp J hJ]
    simp [e,hv,scalarPair]
  have rule (K : Face s) (i : Fin s) : contracted u z K i =
      if i∈K then 0 else (sign K i) • coeff u z (insert i K) := by
    funext v
    rw [contracted,C,contraction_mulVec,contract]
    by_cases hi : i∈K <;> simp [hi]
  have term (K : Face s) (i : Fin s) : (scalarPair H (contracted u z K i) (contracted u z K i) z).re =
      if K.card=p ∧ i∉K then e (insert i K) else 0 := by
    rw [rule]
    by_cases hi : i∈K
    · simp [hi,scalarPair]
    · rw [if_neg hi]
      have sg : star (sign K i) = sign K i := sign_conj K i
      have eq : (scalarPair H ((sign K i) • coeff u z (insert i K)) ((sign K i) • coeff u z (insert i K)) z).re = e (insert i K) := by
        simp only [scalarPair,star_smul,sg,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
          ←mul_assoc,sign_sq,one_mul,e]
      rw [eq]
      by_cases h : K.card=p
      · simp [h,hi]
      · simp only [h,false_and,if_false]
        exact zero (insert i K) (by simpa [Finset.card_insert_of_not_mem hi] using h)
  simp_rw [term]
  rw [FormCurvature.incidence]
  congr 1
  apply Finset.sum_congr rfl
  intro J _
  by_cases h : J.card=p+1 <;> simp [h,zero,e] at *

theorem scalar_point (H : Metric s q) (u : Forms s q) (z : Z s) (J : Face s) :
    scalarPair H (coeff u z J) (coeff u z J) z = point H (u J) (u J) z := by
  simp only [scalarPair,coeff,point,Matrix.mulVec,dotProduct,Pi.star_apply,Complex.star_def,matrix,Finset.mul_sum]

theorem pairing_nonneg (k n : ℕ) {r : ℝ} (hr : 0<r) (F : Frame s t q) {v : ChartGreen.Section s q}
    (hv : Test v) (cv : Compact v) : 0 ≤ (pairing (metric k n r F) v v).re := by
  let H := metric k n r F
  have int := point_integrable H (metric_smooth k n hr F) hv cv hv
  change 0 ≤ RCLike.re (∫ z, point H v v z)
  rw [← integral_re int]
  apply integral_nonneg
  intro z
  have e : point H v v z = scalarPair H (fun i => v i z) (fun i => v i z) z := by
    simpa only [point,scalarPair,Matrix.mulVec,dotProduct,Pi.star_apply,Complex.star_def,matrix,Finset.mul_sum]
  change 0 ≤ (point H v v z).re
  rw [e,metric_self,Complex.ofReal_re]
  exact mul_nonneg (scale_pos ..).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem test_gap_tail (s t d : ℕ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∃ N : ℕ, ∀ n ≥ N, ∀ {q : ℕ} {F : Frame s t q}, IsOrthonormalFrame F →
      ∀ (p : ℕ) (u : Forms s q), homogeneous (p+1) u → (∀ J, Test (u J)) → (∀ J, Compact (u J)) →
      let H := metric (n-d) n (R/Real.sqrt n) F
      ((n:ℝ)*AffineCurvatureBarrier.uniformConstant/4)*((p:ℝ)+1)*(normSquare H u).re ≤
        (normSquare H (dbar u)).re + (normSquare H (dbarStar H u)).re := by
  obtain ⟨R₀,r0,tail⟩ := critical_tail s t d
  refine ⟨R₀,r0,?_⟩
  intro R hR
  obtain ⟨N,low⟩ := tail R hR
  refine ⟨N,?_⟩
  intro n hn q F hF p u hp hu cu
  obtain ⟨hr,hb⟩ := low n hn
  let H := metric (n-d) n (R/Real.sqrt n) F
  let A := (n:ℝ)*AffineCurvatureBarrier.uniformConstant/4
  let Zx := fun z : Z s => ∑ J, point H (u J) (u J) z
  let Zc := fun z : Z s => ∑ K, AffinePhysicalNakano.nakano H z (contracted u z K)
  have hH := metric_smooth (n-d) n hr F
  have nd := metric_nd (n-d) n hr hF
  have ix (J) := point_integrable H hH (hu J) (cu J) (hu J)
  have iX : Integrable Zx := integrable_finset_sum _ fun J _ => ix J
  have iC : Integrable Zc := by
    change Integrable (fun z => ∑ K, AffinePhysicalNakano.nakano H z (contracted u z K))
    simp_rw [contraction_expansion]
    exact integrable_finset_sum _ fun J _ => kernel_integrable hH nd hu cu J
  have ne : normSquare H u = ∫ z, Zx z := by
    rw [show (∫ z, Zx z) = _ from integral_finset_sum _ (fun J _ => ix J)]
    rfl
  have ce : curv H u = ∫ z, Zc z := curvature_integral hH nd hu cu
  have mon (z : Z s) : A*((p:ℝ)+1)*(Zx z).re ≤ (Zc z).re := by
    have e := Finset.sum_le_sum (s:=Finset.univ) (fun (K : Face s) _ => hb hF z (contracted u z K))
    change (∑ K, A * ∑ i, (scalarPair H (contracted u z K i) (contracted u z K i) z).re) ≤ _ at e
    rw [←Finset.mul_sum,face_count p H u hp z] at e
    simp only [Zx,Zc,Complex.re_sum,scalar_point,mul_assoc] at e ⊢
    exact e
  have integrated : A*((p:ℝ)+1)*(normSquare H u).re ≤ (curv H u).re := by
    rw [ne,ce]
    change A*((p:ℝ)+1)*RCLike.re (∫ z, Zx z) ≤ RCLike.re (∫ z, Zc z)
    rw [← integral_re iX,← integral_re iC,← integral_const_mul]
    exact integral_mono (iX.re.const_mul _) iC.re mon
  have rnon : 0 ≤ (rough H u).re := by
    simp only [rough,Complex.re_sum]
    apply Finset.sum_nonneg
    intro i _
    exact Finset.sum_nonneg (fun J _ => pairing_nonneg _ _ hr F (bar_smooth i (hu J))
      (fun v => compact_w (cu J v) true i))
  have eq := congrArg Complex.re (euclidean_bkn H hH nd (metric_hermitian (n-d) n (R/Real.sqrt n) F) u hu cu)
  simp only [Complex.add_re] at eq
  change A*((p:ℝ)+1)*(normSquare H u).re ≤ (normSquare H (dbar u)).re + (normSquare H (dbarStar H u)).re
  linarith

theorem test_gap (s t d : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ {q : ℕ} {F : Frame s t q}, IsOrthonormalFrame F →
      ∀ (p : ℕ) (u : Forms s q), homogeneous (p+1) u → (∀ J, Test (u J)) → (∀ J, Compact (u J)) →
      let H := metric (n-d) n (R/Real.sqrt n) F
      ((n:ℝ)*AffineCurvatureBarrier.uniformConstant/4)*((p:ℝ)+1)*(normSquare H u).re ≤
        (normSquare H (dbar u)).re + (normSquare H (dbarStar H u)).re := by
  obtain ⟨R,hR,h⟩ := test_gap_tail s t d
  exact ⟨R,hR,h R le_rfl⟩

#print axioms test_gap
#print axioms curvature_integral
#print axioms face_count
end ADMath.PenalizedExteriorGap
