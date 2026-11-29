import ADMath.HilbertGauge
import ADMath.ProjectiveProbabilityGreen

/-! An explicit rectangular isometric realization of every exterior degree of
the moving bundle, including the normalized Fubini–Study volume density.
All ambient L² spaces below use ordinary Lebesgue measure. -/
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate
namespace ADMath.ProjectiveHilbertGauge
open ProjectiveCurvature ChartMetricGreen AlternatingGram ProjectiveFormGreen ProjectiveChartVolume
variable {s t q p : ℕ}
abbrev Rows (s t p : ℕ) := (Fin p → Slot s) × Index s t
abbrev Cols (s q p : ℕ) := Fin (count s p q)

def factor (p k : ℕ) (z : Z s) := Real.sqrt
  (weight z*(den 1 z)^p / (Fintype.card (Equiv.Perm (Fin p)):ℝ) / (den 1 z)^k)

def gauge (p k : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) :
    Matrix (Rows s t p) (Cols s q p) ℂ := fun a j =>
  (factor p k z:ℂ) * alternates z a.1 ((enc s p q).symm j).1 *
    physicalColumns r F z a.2 ((enc s p q).symm j).2

theorem factor_sq (p k : ℕ) (z : Z s) :
    (factor p k z:ℂ) * (factor p k z:ℂ) =
    (weight z:ℂ)*(fsDen z)^p / (Fintype.card (Equiv.Perm (Fin p)):ℂ) * lineMetric k z := by
  have hn : 0 ≤ weight z * (den 1 z)^p /
      (Fintype.card (Equiv.Perm (Fin p)):ℝ) / (den 1 z)^k := by
    have := weight_pos z; have := den_pos 1 z; positivity
  rw [←Complex.ofReal_mul,←sq,factor,Real.sq_sqrt hn,fsDen_eq,lineMetric,fsDen_eq]
  push_cast; ring

theorem gram (p k : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) :
    (gauge p k r F z).conjTranspose * gauge p k r F z =
      (weight z : ℂ) • KahlerChern.matrix (formMetric p (twistedGram k r F)) z := by
  classical
  ext i j
  let a := (enc s p q).symm i
  let b := (enc s p q).symm j
  have minor := congrFun (congrFun (minor_gram_formula (p := p) z) a.1) b.1
  have col := congrFun (congrFun (physical_eq r F z) a.2) b.2
  change physicalGram r F a.2 b.2 z =
    ∑ l, conj (physicalColumns r F z l a.2)*physicalColumns r F z l b.2 at col
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.conjTranspose_apply] at minor
  change (∑ l, conj (gauge p k r F z l i) * gauge p k r F z l j) =
    (weight z : ℂ) * (minorGram z a.1 b.1 * (lineMetric k z * physicalGram r F a.2 b.2 z))
  rw [minor,col,Fintype.sum_prod_type]
  simp only [gauge,map_mul,Complex.conj_ofReal]
  simp only [Complex.star_def] at *
  have entry (w : Fin p → Slot s) (l : Index s t) :
      ((factor p k z:ℂ) * conj (alternates z w a.1) * conj (physicalColumns r F z l a.2)) *
      ((factor p k z:ℂ) * alternates z w b.1 * physicalColumns r F z l b.2) =
      ((factor p k z:ℂ)*(factor p k z:ℂ)) *
      (conj (alternates z w a.1) * alternates z w b.1) *
      (conj (physicalColumns r F z l a.2) * physicalColumns r F z l b.2) := by ring
  change (∑ w, ∑ l, ((factor p k z:ℂ) * conj (alternates z w a.1) *
    conj (physicalColumns r F z l a.2)) * ((factor p k z:ℂ) * alternates z w b.1 *
    physicalColumns r F z l b.2)) = _
  simp_rw [entry,←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,factor_sq]
  ring

def decoder (p k : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) :=
  ((gauge p k r F z).conjTranspose * gauge p k r F z)⁻¹ * (gauge p k r F z).conjTranspose

theorem detUnit (p k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) (z : Z s) :
    IsUnit ((gauge p k r F z).conjTranspose * gauge p k r F z).det := by
  rw [gram,Matrix.det_smul]
  have nz : (weight z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weight_pos z).ne'
  exact (isUnit_iff_ne_zero.mpr nz).pow _ |>.mul (formMetric_det p z (twisted_det k hr hF z))

theorem left_inverse (p k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) (z : Z s) : decoder p k r F z * gauge p k r F z = 1 := by
  rw [decoder,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (detUnit p k hr hF z)]

theorem continuous_den : Continuous (den 1 (s := s)) := by
  unfold den; fun_prop

theorem continuous_column (r : ℝ) (F : Frame s t q) (a u) :
    Continuous (fun z => physicalColumns r F z a u) := by
  have affcont (i : Slot s) : Continuous (fun z : Z s => aff z i) := by
    cases i with
    | none => exact continuous_const
    | some i => exact Complex.continuous_conj.comp (continuous_apply i)
  have proj (i j : Slot s) : Continuous (fun z : Z s => projector z i j) :=
    ((affcont i).mul (Complex.continuous_conj.comp (affcont j))).div
      (Complex.continuous_ofReal.comp continuous_den) (fun z => Complex.ofReal_ne_zero.mpr (den_pos 1 z).ne')
  simp only [physicalColumns_apply,transverse]
  exact continuous_finset_sum _ fun b _ => (continuous_finset_prod _ fun l _ =>
    (continuous_const.add (continuous_const.mul (proj _ _))).mul continuous_const).mul continuous_const

theorem continuous_alt (w : Fin p → Slot s) (J : Face s p) :
    Continuous (fun z => alternates z w J) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  change Continuous (fun z : Z s => graph z (w i) (order J j))
  cases h : w i with
  | none => exact Complex.continuous_conj.comp (continuous_apply (order J j))
  | some b => simp only [h,graph]; exact continuous_const

theorem continuous_gauge (p k : ℕ) (r : ℝ) (F : Frame s t q) :
    Continuous (gauge p k r F) := by
  have hc : Continuous (factor (s := s) p k) := Real.continuous_sqrt.comp
    ((((continuous_weight s).mul (continuous_den.pow p)).div_const _).div
      (continuous_den.pow k) (fun z => pow_ne_zero _ (den_pos 1 z).ne'))
  exact continuous_matrix fun a j => ((Complex.continuous_ofReal.comp hc).mul
    (continuous_alt _ _)).mul (continuous_column r F _ _)

theorem continuous_decoder (p k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) : Continuous (decoder p k r F) := by
  let G := gauge p k r F
  have hg : Continuous G := continuous_gauge p k r F
  have ha : Continuous (fun z => (G z).conjTranspose * G z) :=
    hg.matrix_conjTranspose.matrix_mul hg
  have hi : Continuous (fun z => ((G z).conjTranspose * G z)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    let M := (G z).conjTranspose * G z
    have hrinv : ContinuousAt (Ring.inverse : ℂ → ℂ) M.det := by
      have eq : (Ring.inverse : ℂ → ℂ) = Inv.inv := funext Ring.inverse_eq_inv
      rw [eq]
      exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp (detUnit p k hr hF z))
    exact (continuousAt_matrix_inv M hrinv).comp (f := fun z => (G z).conjTranspose * G z) ha.continuousAt
  exact hi.matrix_mul hg.matrix_conjTranspose

def lin {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℂ) :
    EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)

theorem continuous_lin {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] :
    Continuous (lin (ι := ι) (κ := κ)) := by
  let e : Matrix ι κ ℂ ≃ₗ[ℂ] (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ι) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  exact e.toLinearMap.continuous_of_finiteDimensional

abbrev Space (s t q p k : ℕ) (r : ℝ) (F : Frame s t q) :=
  HilbertGauge.sections volume (fun z => lin (gauge p k r F z))

theorem reconstruct (p k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) (z : Z s) (v : EuclideanSpace ℂ (Cols s q p)) :
    lin (decoder p k r F z) (lin (gauge p k r F z) v) = v := by
  apply (WithLp.equiv 2 _).injective
  change WithLp.equiv 2 _ ((Matrix.toEuclideanLin _) ((Matrix.toEuclideanLin _) v)) = _
  simp only [Matrix.piLp_equiv_toEuclideanLin_apply,Matrix.mulVec_mulVec,left_inverse p k hr hF,
    Matrix.one_mulVec]

theorem gram_inner {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℂ)
    (x y : EuclideanSpace ℂ κ) :
    inner (𝕜 := ℂ) (lin M x) (lin M y) =
      dotProduct (star (fun i => x i)) ((M.conjTranspose*M).mulVec (fun i => y i)) := by
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,←Matrix.star_mulVec]
  change (∑ i, inner (𝕜 := ℂ) (M.mulVec (fun j => x j) i) (M.mulVec (fun j => y j) i)) = _
  simp only [dotProduct,RCLike.inner_apply,Pi.star_apply,Complex.star_def,mul_comm]

def formPair (H : KahlerChern.Metric s (count s p q)) (z : Z s) (x y : EuclideanSpace ℂ (Cols s q p)) :=
  dotProduct (star (fun i => x i)) ((KahlerChern.matrix H z).mulVec (fun i => y i))

theorem point_pair (p k : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s)
    (x y : EuclideanSpace ℂ (Cols s q p)) :
    inner (𝕜 := ℂ) (lin (gauge p k r F z) x) (lin (gauge p k r F z) y) =
      (weight z:ℂ) * formPair (formMetric p (twistedGram k r F)) z x y := by
  rw [gram_inner,gram,Matrix.smul_mulVec_assoc,dotProduct_smul]; rfl

def coeff (p k : ℕ) (r : ℝ) (F : Frame s t q) :=
  HilbertGauge.decode volume (fun z => lin (gauge p k r F z)) (fun z => lin (decoder p k r F z))

theorem hilbert_pair (p k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (u v : Space s t q p k r F) :
    inner (𝕜 := ℂ) u v = ∫ z, formPair (formMetric p (twistedGram k r F)) z
      (coeff p k r F u z) (coeff p k r F v z) ∂ProjectiveChartTransport.chartMeasure s := by
  let G := fun z => lin (gauge p k r F z)
  let T := fun z => lin (decoder p k r F z)
  have realiz := HilbertGauge.realizes volume G T (reconstruct p k hr hF)
  rw [ProjectiveChartTransport.chartMeasure,integral_withDensity_eq_integral_toReal_smul
    ((continuous_weight s).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change inner (𝕜 := ℂ) u.val v.val = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [realiz u,realiz v] with z hu hv
  rw [←hu,←hv,ENNReal.toReal_ofReal (weight_pos z).le,Complex.real_smul]
  exact point_pair p k r F z _ _

#print axioms hilbert_pair
#print axioms gram
#print axioms left_inverse
end ADMath.ProjectiveHilbertGauge
