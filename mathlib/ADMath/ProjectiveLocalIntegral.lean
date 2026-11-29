import ADMath.ProjectivePacking

/-! Center-independent integral estimates for genuine projective balls.
All integrals use the normalized Hopf measure. -/
noncomputable section
open Set Metric MeasureTheory MvPolynomial
open scoped ADMath.ProjectiveMeasure ADMath.ProjectiveChordal ENNReal
namespace ADMath.ProjectiveLocalIntegral
open ProjectiveMeasure ProjectiveInvariance ProjectiveChordal ProjectiveAtlas MovingTensorNorm
open ProjectiveChartTransport ProjectiveNeighborhoodVolume ProjectiveChartVolume
open SphereLift SphereMoments
variable {s n : ℕ}

theorem has_center (x : Base s) : ∃ U : Unitary s, center U = x := by
  obtain ⟨v,rfl⟩ := hopf_surjective s x
  obtain ⟨U,hU⟩ := choose_unitary v
  exact ⟨U,congrArg hopf (show rotate U (north s)=v from Subtype.ext hU)⟩

def unitVolume (s : ℕ) := volume.real (ball (0 : Fin s → ℂ) 1)

theorem unitVolume_pos (s : ℕ) : 0 < unitVolume s :=
  ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

theorem coordinate_ball (s : ℕ) {t : ℝ} (ht : 0<t) :
    volume.real (ball (0 : Fin s → ℂ) t) = t^(2*s)*unitVolume s := by
  have dim : Module.finrank ℝ (Fin s → ℂ) = 2*s := by
    rw [←Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,Module.finrank_pi]; simp
  rw [measureReal_def,Measure.addHaar_ball_of_pos volume _ ht,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ht.le _),dim,unitVolume,measureReal_def]

theorem ball_subset_cube (U : Unitary s) {r : ℝ} (hr : r≤1) :
    ball (center U) r ⊆ neighborhood U.symm r := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := ball_to_chart U hr hx
  change rotateBase U.symm (rotateBase U (affine z)) ∈
    HopfCoordinates.domain s ∩ HopfCoordinates.coords ⁻¹' ball (0 : Fin s → ℂ) r
  rw [show rotateBase U.symm (rotateBase U (affine z)) = affine z from inverse_rotate U.symm _]
  refine ⟨affine_mem _,?_⟩
  simp only [Set.mem_preimage,coords_affine,mem_ball,dist_zero_right]
  rw [MovingFrame.hilb_norm] at hz
  exact (EuclideanDivision.sup_le_euclidean z).trans_lt hz

theorem ball_volume (x : Base s) {t : ℝ} (ht : 0<t) (ht1 : t≤1) :
    (projectiveVolume s).real (ball x t) ≤ normalization s * (t^(2*s)*unitVolume s) := by
  obtain ⟨U,rfl⟩ := has_center x
  have top : (ENNReal.ofReal (normalization s) *
      (ENNReal.ofReal (t^(2*s)) * volume (ball (0:Fin s → ℂ) 1))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
  have e := ENNReal.toReal_mono top ((volume_bounds U.symm ht ht1).2)
  have nn := (weight_pos (0 : Fin s → ℂ)).le.trans (weight_le _)
  refine (measureReal_mono (ball_subset_cube U ht1)).trans ?_
  simpa only [measureReal_def,unitVolume,ENNReal.toReal_mul,ENNReal.toReal_ofReal nn,
    ENNReal.toReal_ofReal (pow_nonneg ht.le _)] using e

theorem chart_preserving (U : Unitary s) :
    MeasurePreserving (chart U) (chartMeasure s) (projectiveVolume s) :=
  (rotate_preserves_projectiveVolume U).comp (affine_preserving s)

theorem polynomial_nonneg (h : Poly (s+1)) (x : Base s) : 0 ≤ descend (SphereLift.valueSq h) x := sq_nonneg _

/-- Every point in the smaller ball obeys the same local submean bound
against an enlarged ball about its original center. -/
theorem local_submean {h : Poly (s+1)} (hom : h.IsHomogeneous n) {r b R : ℝ}
    (hr : 0<r) (hr1 : r≤1) (scale : (n:ℝ)*r^2≤R^2)
    (x y : Base s) (hy : y∈ball x (b*r)) :
    lowerWeight s * (descend (SphereLift.valueSq h) y * (r^(2*s)*unitVolume s)) ≤
      Real.exp ((s:ℝ)*R^2) * ∫ p in ball x ((b+2*((s:ℝ)+1))*r),
        descend (SphereLift.valueSq h) p ∂projectiveVolume s := by
  obtain ⟨U,hU⟩ := has_center y
  let f := descend (SphereLift.valueSq h)
  let V := ball x ((b+2*((s:ℝ)+1))*r)
  have fc : Continuous f := continuous_descend (phase_valueSq hom) (continuous_valueSq h)
  have fi : Integrable f (projectiveVolume s) :=
    fc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have mc := chart_preserving U
  have ci := (mc.integrable_comp fc.aestronglyMeasurable).mpr fi
  have subset : ball (0:Fin s → ℂ) r ⊆ (chart U) ⁻¹' V := by
    intro z hz
    have hsup : ‖z‖<r := by simpa only [mem_ball,dist_zero_right] using hz
    have euc := EuclideanDivision.euclidean_le_sup z
    rw [←MovingFrame.hilb_norm,Nat.cast_add,Nat.cast_one] at euc
    have zball := chart_to_ball U (euc.trans_lt (mul_lt_mul_of_pos_left hsup (by positivity)))
    rw [mem_ball,hU] at zball
    change dist (chart U z) x < _
    rw [mem_ball] at hy
    linarith [dist_triangle (chart U z) y x]
  have mono := setIntegral_mono_set ci.integrableOn
    (Filter.Eventually.of_forall fun z => polynomial_nonneg h (chart U z)) (Filter.Eventually.of_forall subset)
  have eq : (∫ p in V, f p ∂projectiveVolume s) = ∫ z in (chart U) ⁻¹' V, f (chart U z) ∂chartMeasure s := by
    rw [←mc.map_eq]
    exact setIntegral_map isOpen_ball.measurableSet fc.aestronglyMeasurable mc.measurable.aemeasurable
  have est := ProjectiveSubmean.chart_submean U hom hr1 scale
  rw [center_chart_zero,hU,coordinate_ball s hr] at est
  exact est.trans (mul_le_mul_of_nonneg_left (mono.trans_eq eq.symm) (Real.exp_pos _).le)

private instance : SecondCountableTopology (Base s) := ProjectiveChordal.isEmbedding.secondCountableTopology

def average (t : ℝ) (f : Base s → ℝ) (x : Base s) := ∫ y in ball x t, f y ∂projectiveVolume s

private def kernel (t : ℝ) (f : Base s → ℝ) : Base s × Base s → ℝ :=
  {p : Base s × Base s | dist p.2 p.1<t}.indicator (fun p => f p.2)

private theorem kernel_integrable {f : Base s → ℝ} (hf : Continuous f) (t : ℝ) :
    Integrable (kernel t f) ((projectiveVolume s).prod (projectiveVolume s)) := by
  apply Integrable.indicator
  · exact (hf.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact isOpen_lt (continuous_snd.dist continuous_fst) continuous_const |>.measurableSet

private theorem kernel_inner (t : ℝ) (f : Base s → ℝ) (x : Base s) :
    (∫ y, kernel t f (x,y) ∂projectiveVolume s) = average t f x := by
  exact integral_indicator isOpen_ball.measurableSet

private theorem kernel_outer (t : ℝ) (f : Base s → ℝ) (y : Base s) :
    (∫ x, kernel t f (x,y) ∂projectiveVolume s) = (projectiveVolume s).real (ball y t) * f y := by
  have eq : (fun x => kernel t f (x,y)) = (ball y t).indicator (fun _ => f y) := by
    funext x; simp only [kernel,Set.indicator,Set.mem_setOf_eq,mem_ball,dist_comm y x]
  rw [eq,integral_indicator_const (f y) isOpen_ball.measurableSet,smul_eq_mul]

theorem integrable_average {f : Base s → ℝ} (hf : Continuous f) (t : ℝ) :
    Integrable (average t f) (projectiveVolume s) := by
  have hh := (kernel_integrable hf t).integral_prod_left
  simpa only [kernel_inner] using hh

/-- Exact reversal of the two projective-ball integrals. -/
theorem fubini_average {f : Base s → ℝ} (hf : Continuous f) (t : ℝ) :
    (∫ x, average t f x ∂projectiveVolume s) =
      ∫ y, (projectiveVolume s).real (ball y t) * f y ∂projectiveVolume s := by
  have eq := integral_integral_swap (f := fun x y => kernel t f (x,y)) (kernel_integrable hf t)
  simpa only [kernel_inner,kernel_outer] using eq

theorem average_bound {f : Base s → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0≤f x)
    {t : ℝ} (ht : 0<t) (ht1 : t≤1) :
    (∫ x, average t f x ∂projectiveVolume s) ≤
      normalization s * (t^(2*s)*unitVolume s) * ∫ x, f x ∂projectiveVolume s := by
  have fi : Integrable f (projectiveVolume s) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have inner := (kernel_integrable hf t).integral_prod_right
  simp only [kernel_outer] at inner
  rw [fubini_average hf,←integral_const_mul]
  exact integral_mono inner (fi.const_mul _) fun x => mul_le_mul_of_nonneg_right (ball_volume x ht ht1) (hf0 x)

/-- Local maximum function on open chordal balls. -/
def localSup (f : Base s → ℝ) (t : ℝ) (x : Base s) := sSup (f '' ball x t)

private theorem sup_measurable {f : Base s → ℝ} {A t : ℝ} (hA : ∀ x, f x≤A) (ht : 0<t) :
    Measurable (localSup f t) := by
  apply measurable_of_Ioi
  intro a
  have eq : (localSup f t) ⁻¹' Ioi a = ⋃ (y : {y : Base s // a < f y}), ball y.val t := by
    ext x
    have hb : BddAbove (f '' ball x t) := ⟨A,by rintro _ ⟨y,_,rfl⟩; exact hA y⟩
    rw [mem_preimage,mem_Ioi,localSup,lt_csSup_iff hb ((nonempty_ball.mpr ht).image f),mem_iUnion]
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,ha⟩
      exact ⟨⟨y,ha⟩,by simpa only [mem_ball,dist_comm x y] using hy⟩
    · rintro ⟨⟨y,ha⟩,hy⟩
      exact ⟨_,⟨y,by simpa only [mem_ball,dist_comm x y] using hy,rfl⟩,ha⟩
  rw [eq]
  exact (isOpen_iUnion (fun _ => isOpen_ball)).measurableSet

theorem integrable_localSup {f : Base s → ℝ} (hf : Continuous f) (h0 : ∀ x, 0≤f x)
    {t : ℝ} (ht : 0<t) : Integrable (localSup f t) (projectiveVolume s) := by
  obtain ⟨A,hA⟩ := (isCompact_univ : IsCompact (univ : Set (Base s))).exists_bound_of_continuousOn hf.continuousOn
  have upper (x : Base s) : f x≤A := (le_abs_self _).trans (hA x (mem_univ _))
  apply (integrable_const (μ:=projectiveVolume s) A).mono' (sup_measurable upper ht).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have bdd : BddAbove (f '' ball x t) := ⟨A,by rintro _ ⟨y,_,rfl⟩; exact upper y⟩
  have lo : 0 ≤ localSup f t x := (h0 x).trans (le_csSup bdd ⟨x,mem_ball_self ht,rfl⟩)
  rw [Real.norm_eq_abs,abs_of_nonneg lo]
  apply csSup_le ((nonempty_ball.mpr ht).image f)
  rintro _ ⟨y,_,rfl⟩
  exact upper y

/-- The L¹ norm of the local supremum of the squared norm of a homogeneous
section is uniformly controlled by its global L² norm squared at the
critical scale. The constant has no dependence on its homogeneous degree. -/
theorem integrated_local_sup {h : Poly (s+1)} (hom : h.IsHomogeneous n) {r b R : ℝ}
    (hr : 0<r) (hr1 : r≤1) (hb : 0<b)
    (scale : (n:ℝ)*r^2≤R^2) (small : (b+2*((s:ℝ)+1))*r ≤ 1) :
    let f := descend (SphereLift.valueSq h)
    (∫ x, localSup f (b*r) x ∂projectiveVolume s) ≤
      (Real.exp ((s:ℝ)*R^2) * normalization s * (b+2*((s:ℝ)+1))^(2*s) / lowerWeight s) *
        ∫ x, f x ∂projectiveVolume s := by
  intro f
  let L := lowerWeight s
  let V := unitVolume s
  let C := b+2*((s:ℝ)+1)
  let E := Real.exp ((s:ℝ)*R^2)
  let k := 2*s
  have hp : 0<L*(r^k*V) := mul_pos (lowerWeight_pos s) (mul_pos (pow_pos hr _) (unitVolume_pos s))
  have cp : 0<C := by dsimp [C]; positivity
  have cn : Continuous f := continuous_descend (phase_valueSq hom) (continuous_valueSq h)
  have f0 := polynomial_nonneg h
  have per (x : Base s) : localSup f (b*r) x ≤ (E/(L*(r^k*V)))*average (C*r) f x := by
    apply csSup_le ((nonempty_ball.mpr (mul_pos hb hr)).image f)
    rintro _ ⟨y,hy,rfl⟩
    have est := local_submean hom hr hr1 scale x y hy
    change L * (f y * (r^k*V)) ≤ E * average (C*r) f x at est
    have e : f y * (L*(r^k*V)) ≤ E*average (C*r) f x := by linarith only [est]
    calc
      _ ≤ (E*average (C*r) f x)/(L*(r^k*V)) := (le_div_iff₀ hp).mpr e
      _ = _ := by ring
  have aBound := average_bound cn f0 (mul_pos cp hr) small
  calc
    _ ≤ ∫ x, (E/(L*(r^k*V)))*average (C*r) f x ∂projectiveVolume s :=
      integral_mono (integrable_localSup cn f0 (mul_pos hb hr)) ((integrable_average cn _).const_mul _) per
    _ = _ := integral_const_mul _ _
    _ ≤ (E/(L*(r^k*V))) * (normalization s * ((C*r)^k * V) * ∫ x, f x ∂projectiveVolume s) :=
      mul_le_mul_of_nonneg_left aBound (div_nonneg (Real.exp_pos _).le hp.le)
    _ = _ := by
      change _ = (E * normalization s * C^k / L) * _
      have hn := (unitVolume_pos s).ne'
      have hn' := (lowerWeight_pos s).ne'
      dsimp only [V,L]
      rw [mul_pow]
      field_simp [hn,hn',hr.ne']
      ring

#print axioms integrated_local_sup
#print axioms fubini_average
#print axioms local_submean
#print axioms ball_volume
end ADMath.ProjectiveLocalIntegral
