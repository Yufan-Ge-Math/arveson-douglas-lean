import ADMath.AffinePhysicalNakano

/-! Critical-scale Nakano positivity throughout the complete affine space,
for the true localized projective bundle metric with the smooth penalty. -/
noncomputable section
open Matrix
open scoped ComplexConjugate ContDiff
namespace ADMath.PenalizedNakano
open ProjectiveCurvature KahlerChern ChartGreen MatrixBochner TranslatedPhysicalHessian
open AffinePhysicalNakano AffineCurvatureBarrier ScalarChernTwist FubiniStudyChart
variable {s t q : ℕ}

def metric (k n : ℕ) (r : ℝ) (F : Frame s t q) :=
  change (attenuation n) (ProjectiveRaisedOne.weighted (twistedGram k r F))

def scale (k n : ℕ) (z : Z s) : ℝ :=
  Real.exp (-(n:ℝ)*penalty z) * (den 1 z ^ (s+1))⁻¹ * (den 1 z ^ k)⁻¹

theorem scale_pos (k n : ℕ) (z : Z s) : 0 < scale k n z := by
  unfold scale
  have hd := den_pos 1 z
  positivity

theorem metric_matrix (k n : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) :
    matrix (metric k n r F) z = (scale k n z : ℂ) • matrix (physicalGram r F) z := by
  ext u v
  simp only [metric,change,ProjectiveRaisedOne.weighted,twistedGram,ChartMetricGreen.density,lineMetric,
    fsDen_eq,attenuation,scale,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,Matrix.smul_apply,
    smul_eq_mul,matrix,mul_assoc]

theorem metric_smooth (k n : ℕ) {r : ℝ} (hr : 0<r) (F : Frame s t q) : Regular (metric k n r F) :=
  change_smooth (attenuation_smooth n) (ProjectiveRaisedOne.weighted_smooth (twistedGram_smooth k hr F))

theorem metric_nd (k n : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F) :
    Nonsingular (metric k n r F) := change_det (attenuation_ne n)
      (ProjectiveRaisedOne.weighted_nonsing (ChartMetricGreen.twisted_det k hr hF))

theorem metric_hermitian (k n : ℕ) (r : ℝ) (F : Frame s t q) : Hermitian (metric k n r F) := by
  intro u v z
  change conj (attenuation n z * _) = attenuation n z * _
  rw [map_mul,show conj (attenuation n z) = attenuation n z from Complex.conj_ofReal _,
    ProjectiveRaisedOne.weighted_hermitian (twisted_hermitian k r F)]

def line (k n : ℕ) (z : Z s) : Mat s :=
  ((k+s+1:ℕ):ℂ) • hessian z + (n:ℂ) • levi z

def bearing (H : Metric s q) (D : Mat s) (x : Fin s → Vec q) (z : Z s) : ℂ :=
  ∑ i, ∑ j, D j i * scalarPair H (x i) (x j) z

theorem decomposed (k n : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) (z : Z s) (x : Fin s → Vec q) :
    AffinePhysicalNakano.nakano (metric k n r F) z x = (scale k n z : ℂ) *
      (AffinePhysicalNakano.nakano (physicalGram r F) z x + bearing (physicalGram r F) (line k n z) x z) := by
  let H := physicalGram r F
  let W := metric k n r F
  let K := line k n z
  have e (j i : Fin s) (v : Vec q) : (R W j i z).mulVec v =
      (R H j i z).mulVec v + K j i • v := by
    funext u
    have w := projective_penalty_curvature k n hr hF j i (fun v' _ => v v') u z
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,R,Matrix.mulVec,dotProduct,neg_mul,
      Finset.sum_neg_distrib,curvature,K,line,Matrix.add_apply,Matrix.smul_apply] using w
  have p (i j : Fin s) : form (matrix W z * R W j i z) (x i) (x j) =
      (scale k n z:ℂ) * (form (matrix H z * R H j i z) (x i) (x j) + K j i * scalarPair H (x i) (x j) z) := by
    unfold form scalarPair
    rw [←Matrix.mulVec_mulVec,e,show matrix W z = _ from metric_matrix k n r F z,Matrix.smul_mulVec_assoc,
      Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_smul,dotProduct_add,dotProduct_smul,←Matrix.mulVec_mulVec]
    rfl
  simp only [AffinePhysicalNakano.nakano,bearing,Finset.mul_sum,Finset.sum_add_distrib,mul_add]
  change (∑ i, ∑ j, form (matrix W z * R W j i z) (x i) (x j)) = _
  simp only [p,mul_add,Finset.sum_add_distrib,H,K]

def rows (r : ℝ) (F : Frame s t q) (z : Z s) (x : Fin s → Vec q) (a : Index s t) : Z s :=
  fun i => (ChartMetricGreen.physicalColumns r F z).mulVec (x i) a

theorem bearing_rows (r : ℝ) (F : Frame s t q) (D : Mat s) (x : Fin s → Vec q) (z : Z s) :
    bearing (physicalGram r F) D x z = ∑ a, quadratic D (rows r F z x a) := by
  simp only [bearing,scalarPair_columns,dotProduct,Pi.star_apply,Complex.star_def,Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold quadratic rows
  apply Eq.trans _ (Finset.sum_comm (f:=fun j a => ∑ i, D j i * _ * conj (_)))
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem line_lower (k n : ℕ) (hn : (n:ℝ)/2 ≤ (k+s+1:ℕ)) (z v : Z s) :
    ((n:ℝ)/2*uniformConstant)*normSum v ≤ (quadratic (line k n z) v).re := by
  have de : quadratic (line k n z) v =
      ((k+s+1:ℕ):ℂ)*quadratic (hessian z) v + (n:ℂ)*quadratic (levi z) v := by
    simp only [quadratic,line,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_mul,Finset.mul_sum,
      Finset.sum_add_distrib,mul_assoc]
  have hbase := fs_lower z v
  have hlev := levi_lower z v
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have b : 0 ≤ (quadratic (hessian z) v).re :=
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (normSum_nonneg _)).trans hbase
  have l : 0 ≤ (quadratic (levi z) v).re :=
    (mul_nonneg (slope_nonneg _) (normSum_nonneg _)).trans hlev
  rw [de,show ((k+s+1:ℕ):ℂ) = (((k+s+1:ℕ):ℝ):ℂ) by norm_num,
    show (n:ℂ) = ((n:ℝ):ℂ) by norm_num,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  calc
    _ ≤ (n:ℝ)/2*((quadratic (hessian z) v).re+(quadratic (levi z) v).re) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (uniform_levi_lower z v) (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) b,mul_nonneg hn0 l]

theorem bearing_lower (k n : ℕ) (hn : (n:ℝ)/2 ≤ (k+s+1:ℕ)) (r : ℝ) (F : Frame s t q)
    (z : Z s) (x : Fin s → Vec q) :
    ((n:ℝ)/2*uniformConstant)*AffinePhysicalNakano.mass r F z x ≤
      (bearing (physicalGram r F) (line k n z) x z).re := by
  rw [bearing_rows,Complex.re_sum]
  have m : AffinePhysicalNakano.mass r F z x = ∑ a, normSum (rows r F z x a) := Finset.sum_comm
  rw [m,Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => line_lower k n hn z _

theorem metric_self (k n : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) (v : Vec q) :
    scalarPair (metric k n r F) v v z =
      (↑(scale k n z * (∑ a, ‖(ChartMetricGreen.physicalColumns r F z).mulVec v a‖^2)):ℂ) := by
  unfold scalarPair
  rw [metric_matrix,Matrix.smul_mulVec_assoc,dotProduct_smul,Complex.ofReal_mul]
  change _ * scalarPair (physicalGram r F) v v z = _
  rw [gram_self]

theorem critical_tail (s t d : ℕ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∃ N : ℕ, ∀ n ≥ N, 0 < R/Real.sqrt n ∧ ∀ {q : ℕ} {F : Frame s t q},
      IsOrthonormalFrame F → ∀ (z : Z s) (x : Fin s → Vec q),
      ((n:ℝ)*uniformConstant/4) * (∑ i, (scalarPair (metric (n-d) n (R/Real.sqrt n) F) (x i) (x i) z).re) ≤
        (AffinePhysicalNakano.nakano (metric (n-d) n (R/Real.sqrt n) F) z x).re := by
  obtain ⟨B,b0,lower⟩ := physical_nakano_lower s t
  let c := uniformConstant
  have c0 : 0<c := constant_pos
  let R₀ := 2*Real.sqrt ((B+1)/c)
  have h₀ : 0<R₀ := by dsimp [R₀]; positivity
  have sq₀ : R₀^2 = 4*((B+1)/c) := by dsimp [R₀]; rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  refine ⟨R₀,h₀,?_⟩
  intro R hR₀
  have hR := h₀.trans_le hR₀
  have sqR : 4*((B+1)/c) ≤ R^2 := sq₀ ▸ (sq_le_sq₀ h₀.le hR.le).mpr hR₀
  obtain ⟨N,hN⟩ := exists_nat_gt (R^2+2*(d:ℝ)+1)
  refine ⟨N,?_⟩
  intro n hn
  have hN' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have n0 : 0 < (n:ℝ) := by linarith [sq_nonneg R]
  have sn := Real.sqrt_pos.mpr n0
  let r := R/Real.sqrt n
  have rp : 0<r := div_pos hR sn
  have r1 : r≤1 := (div_le_one sn).mpr ((Real.le_sqrt hR.le n0.le).mpr (by linarith))
  have est : B/r^2 ≤ (n:ℝ)*c/4 := by
    dsimp [r]
    rw [div_pow,Real.sq_sqrt n0.le,div_div_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left sqR (show 0 ≤ (n:ℝ)*c/4 by positivity))
    have ar : (n:ℝ)*c/4 * (4*((B+1)/c)) = (n:ℝ)*(B+1) := by field_simp [c0.ne']; ring
    rw [ar]
    nlinarith
  have dn : d≤n := by exact_mod_cast (show (d:ℝ)≤n by linarith [sq_nonneg R])
  have nn : (n:ℝ)/2 ≤ (n-d+s+1:ℕ) := by
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub dn,Nat.cast_one]
    have hs0 : 0≤(s:ℝ) := Nat.cast_nonneg _
    linarith [sq_nonneg R]
  refine ⟨rp,?_⟩
  intro q F hF z x
  let E := AffinePhysicalNakano.mass r F z x
  let a := scale (n-d) n z
  have b := lower rp r1 hF z x
  have h := bearing_lower (n-d) n nn r F z x
  rw [decomposed _ _ rp hF,Complex.re_ofReal_mul,Complex.add_re]
  simp only [metric_self,Complex.ofReal_re,←Finset.mul_sum]
  change ((n:ℝ)*c/4)*(a*E) ≤ a*_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (scale_pos ..).le
  change - (B/r^2)*E ≤ _ at b
  change (n/2*c)*E ≤ _ at h
  nlinarith [mul_nonneg (sub_nonneg.mpr est) (AffinePhysicalNakano.mass_nonneg r F z x)]

theorem critical (s t d : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < R/Real.sqrt n ∧ ∀ {q : ℕ} {F : Frame s t q},
      IsOrthonormalFrame F → ∀ (z : Z s) (x : Fin s → Vec q),
      ((n:ℝ)*uniformConstant/4) * (∑ i, (scalarPair (metric (n-d) n (R/Real.sqrt n) F) (x i) (x i) z).re) ≤
        (AffinePhysicalNakano.nakano (metric (n-d) n (R/Real.sqrt n) F) z x).re := by
  obtain ⟨R,hR,h⟩ := critical_tail s t d
  exact ⟨R,hR,h R le_rfl⟩

#print axioms critical
end ADMath.PenalizedNakano
