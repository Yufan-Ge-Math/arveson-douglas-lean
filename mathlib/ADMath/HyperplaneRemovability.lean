import ADMath.HyperplaneCutoff
import Mathlib.MeasureTheory.Function.L2Space

/-! Removability of a coordinate hypersurface for first-order weak Dolbeault
equations with locally square integrable coefficients. The endpoint is the
codimension-two bound on the cost of a transversely shrinking cutoff. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal
namespace ADMath.HyperplaneRemovability
open ProjectiveCurvature ChartGreen HyperplaneCutoff WeakExteriorDolbeault WeightedAffineDegree
variable {s q : ℕ}

theorem cs_set {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X)
    (fin : μ S < ⊤) {f : X → ℂ} (hf : MemLp f 2 μ) :
    (∫ z in S, ‖f z‖ ∂μ) ≤ Real.sqrt (∫ z in S, ‖f z‖^2 ∂μ) * Real.sqrt (μ.real S) := by
  letI : IsFiniteMeasure (μ.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact fin⟩
  have cs := integral_mul_norm_le_Lp_mul_Lq (μ := μ.restrict S)
    (f := f) (g := fun _ => (1:ℂ)) (p := 2) (q := 2)
    (Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩)
    (by simpa using hf.restrict S) (memLp_const _)
  simpa only [norm_one,mul_one,←Real.sqrt_eq_rpow,Real.rpow_two,one_pow,integral_const,
    smul_eq_mul,Measure.real,Measure.restrict_apply_univ] using cs

theorem ae_off (i : Fin (s+1)) : ∀ᵐ z : Z (s+1), z i ≠ 0 := by
  simp only [ae_iff,not_ne_iff]
  exact Measure.pi_eval_preimage_null (i := i) (fun _ : Fin (s+1) => (volume : Measure ℂ))
    (measure_singleton (0:ℂ))

theorem cylinder_meas (i : Fin (s+1)) (n : ℕ) (R : ℝ) : MeasurableSet (cylinder i n R) :=
  (MeasurableEquiv.piFinSuccAbove _ i).measurable
    (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet)

theorem cylinder_finite (i : Fin (s+1)) (n : ℕ) (R : ℝ) : volume (cylinder i n R) < ⊤ := by
  rw [cylinder,(volume_preserving_piFinSuccAbove (fun _ : Fin (s+1) => ℂ) i).measure_preimage
    ((isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet).nullMeasurableSet)]
  change (volume.prod volume) (_ ×ˢ _) < ⊤
  rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top

theorem tube_integral_zero (i : Fin (s+1)) (R : ℝ) {f : Scalar (s+1)} (hf : MemLp f 2 volume) :
    Tendsto (fun n => ∫ z in cylinder i n R, ‖f z‖^2) atTop (𝓝 0) := by
  let F := fun n => (cylinder i n R).indicator (fun z => ‖f z‖^2)
  have hi := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  have upper (n : ℕ) : ∀ᵐ z, ‖F n z‖ ≤ ‖f z‖^2 := by
    filter_upwards with z
    by_cases hz : z ∈ cylinder i n R <;> simp [F,hz,Real.norm_of_nonneg (sq_nonneg _)]
  have pt : ∀ᵐ z, Tendsto (fun n => F n z) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [ae_off i] with z hz
    apply tendsto_const_nhds.congr'
    have lim : Tendsto (fun n => 2/scale n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using inverse_scale.const_mul 2
    filter_upwards [lim.eventually_lt_const (norm_pos_iff.mpr hz)] with n hn
    have out : z ∉ cylinder i n R := fun hh => not_le_of_gt hn
      (by simpa only [mem_closedBall,dist_zero_right] using hh.1)
    simp [F,out]
  simpa only [F,integral_indicator (cylinder_meas ..),integral_zero] using
    tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℝ)) (fun z => ‖f z‖^2)
      (fun n => (hf.1.norm.pow 2).indicator (cylinder_meas i n R)) hi upper pt

theorem derivative_pair_zero (i j : Fin (s+1)) {f : Scalar (s+1)} (hf : MemLp f 2 volume)
    (hc : HasCompactSupport f) :
    Tendsto (fun n => ∫ z, f z * wirtinger true j (small i n) z) atTop (𝓝 0) := by
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
  obtain ⟨C,hC,bnd⟩ := derivative_bound (s := s+1)
  let V := volume.real (closedBall (0:Z s) R)
  have vpos : 0 ≤ V := measureReal_nonneg
  let M := (2*C)*Real.sqrt (Real.pi*V)
  have ub (n : ℕ) : ‖∫ z, f z * wirtinger true j (small i n) z‖ ≤
      M*Real.sqrt (∫ z in cylinder i n R, ‖f z‖^2) := by
    let S := cylinder i n R
    have off (z : Z (s+1)) (out : z ∉ S) : f z * wirtinger true j (small i n) z = 0 := by
      by_cases nz : f z = 0
      · rw [nz,zero_mul]
      have big := hR (subset_tsupport f (show z ∈ Function.support f from nz))
      have belong : 2/scale n < ‖z i‖ := by
        by_contra! hn
        apply out
        refine ⟨?_,?_⟩
        · exact (mem_closedBall_zero_iff).mpr hn
        · apply mem_closedBall_zero_iff.mpr
          have normall := mem_closedBall_zero_iff.mp big
          apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans normall)).mpr
          intro a; exact (norm_le_pi_norm z (i.succAbove a)).trans normall
      rw [derivative_zero i j n belong,mul_zero]

    have fin := cylinder_finite i n R
    have c : IntegrableOn (fun z => (C * scale n)*‖f z‖) S := by
      letI : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact fin⟩
      exact ((hf.restrict S).integrable (by norm_num)).norm.const_mul _
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero off]
    have h0 := norm_integral_le_integral_norm (μ := volume.restrict S)
      (fun z => f z * wirtinger true j (small i n) z)
    refine h0.trans ?_
    have le : (∫ z in S, ‖f z * wirtinger true j (small i n) z‖) ≤
        ∫ z in S, (C*scale n)*‖f z‖ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) c
      filter_upwards with z
      rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (bnd i j n z) (norm_nonneg _)
    refine le.trans ?_
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (cs_set volume S fin hf) (mul_nonneg hC (scale_pos _).le)).trans_eq
    rw [show volume.real S = (2/scale n)^2 * (Real.pi*V) by rw [measure_cylinder]; ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_nonneg (by norm_num) (scale_pos _).le)]
    dsimp only [M]; field_simp [(scale_pos n).ne']; ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) ub
  simpa using ((Real.continuous_sqrt.tendsto 0).comp (tube_integral_zero i R hf)).const_mul M

theorem small_integral_zero (i : Fin (s+1)) {f : Scalar (s+1)} (hf : Integrable f) :
    Tendsto (fun n => ∫ z, f z*small i n z) atTop (𝓝 0) := by
  have upper (n) : ∀ᵐ z, ‖f z*small i n z‖ ≤ ‖f z‖ := by
    filter_upwards with z
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (bound i n z)
  have lim : ∀ᵐ z, Tendsto (fun n => f z*small i n z) atTop (𝓝 (0:ℂ)) := by
    filter_upwards [ae_off i] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_small_zero i hz] with n hn
    simp [hn]
  simpa using tendsto_integral_of_dominated_convergence (f := fun _ => (0:ℂ))
    (fun z => ‖f z‖) (fun n => hf.1.mul (smooth_small i n).continuous.aestronglyMeasurable) hf.norm upper lim

theorem away_limit (i : Fin (s+1)) {f : Scalar (s+1)} (hf : Integrable f) :
    Tendsto (fun n => ∫ z, f z*away i n z) atTop (𝓝 (∫ z, f z)) := by
  have le (n) : Integrable (fun z => f z*small i n z) :=
    hf.norm.mono' (hf.1.mul (smooth_small i n).continuous.aestronglyMeasurable)
      (.of_forall fun z => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (bound ..))
  simpa only [away,mul_sub,mul_one,integral_sub hf (le _),sub_zero] using
    (show Tendsto (fun n => (∫ z, f z) - (∫ z, f z * small i n z)) atTop (𝓝 ((∫ z, f z)-0)) from
      tendsto_const_nhds.sub (small_integral_zero i hf))

theorem square_test {U : Set (Z (s+1))} {f ψ : Scalar (s+1)}
    (hf : ∀ K ⊆ U, IsCompact K → MemLp f 2 (volume.restrict K)) (hψ : Test U ψ) :
    MemLp (fun z => f z*ψ z) 2 volume := by
  let K := tsupport ψ
  have hK : MeasurableSet K := (isClosed_tsupport ψ).measurableSet
  have hlocal := (memLp_indicator_iff_restrict hK).mpr (hf K hψ.2.2 hψ.2.1)
  have product : MemLp (fun z => K.indicator f z * ψ z) 2 volume :=
    (hψ.1.continuous.memLp_of_hasCompactSupport (p := ⊤) hψ.2.1).mul' hlocal
  apply product.ae_eq (.of_forall fun z => ?_)
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz]
  · simp [indicator_of_not_mem hz,image_eq_zero_of_nmem_tsupport hz]

theorem weak_test_limit (i j : Fin (s+1)) {U : Set (Z (s+1))} {f ψ : Scalar (s+1)}
    (loc : LocallyIntegrableOn f U volume)
    (hf : ∀ K ⊆ U, IsCompact K → MemLp f 2 (volume.restrict K)) (hψ : Test U ψ) :
    Tendsto (fun n => Pair f (wirtinger true j (fun z => away i n z * ψ z))) atTop
      (𝓝 (Pair f (wirtinger true j ψ))) := by
  let d := wirtinger true j
  let u := fun z => f z*d ψ z
  let v := fun z => f z*ψ z
  have ui : Integrable u := integrable_pair loc (derivative_test hψ j)
  have vi : MemLp v 2 volume := square_test hf hψ
  have vc : HasCompactSupport v := hψ.2.1.mul_left
  have deriv (n z) : d (away i n) z = -d (small i n) z := by
    have eq : fderiv ℝ (away i n) z = 0 - fderiv ℝ (small i n) z :=
      ((hasFDerivAt_const (x := z) (1:ℂ)).sub (((smooth_small i n).differentiable (by simp) z).hasFDerivAt)).fderiv
    change (2:ℂ)⁻¹*(fderiv ℝ (away i n) z _ + Complex.I*fderiv ℝ (away i n) z _) =
      -((2:ℂ)⁻¹*(fderiv ℝ (small i n) z _ + Complex.I*fderiv ℝ (small i n) z _))
    rw [eq]; simp; ring
  have eps (n) : Integrable (fun z => v z*d (small i n) z) := by
    have test : Test U (fun z => ψ z*d (small i n) z) :=
      ⟨hψ.1.mul (w_smooth (smooth_small i n) true j),hψ.2.1.mul_right,tsupport_mul_subset_left.trans hψ.2.2⟩
    simpa only [v,mul_assoc] using integrable_pair loc test
  have cut (n) : Integrable (fun z => u z*away i n z) := by
    have test : Test U (fun z => d ψ z*away i n z) :=
      ⟨(derivative_test hψ j).1.mul (smooth_away i n),(derivative_test hψ j).2.1.mul_right,
        tsupport_mul_subset_left.trans (derivative_test hψ j).2.2⟩
    simpa only [u,mul_assoc] using integrable_pair loc test
  have eqn (n) : Pair f (d (fun z => away i n z * ψ z)) =
      (∫ z, u z*away i n z) - ∫ z, v z*d (small i n) z := by
    rw [←integral_sub (cut n) (eps n)]; apply integral_congr_ae
    filter_upwards with z
    change f z * wirtinger true j _ z = _
    rw [w_prod ((smooth_away i n).differentiable (by simp) z) (hψ.1.differentiable (by simp) z)]
    change f z*(away i n z*d ψ z + ψ z*d (away i n) z) = _
    rw [deriv]; dsimp only [u,v]; ring
  change Tendsto (fun n => Pair f (d (fun z => away i n z * ψ z))) _ _
  simp_rw [eqn]
  simpa only [sub_zero] using (away_limit i ui).sub (derivative_pair_zero i j vi vc)

theorem removable (i : Fin (s+1)) {U : Set (Z (s+1))} {u v : ExteriorDolbeault.Field (s+1) q}
    (hu : Loc U u) (hv : Loc U v)
    (square : ∀ J m K, K ⊆ U → IsCompact K → MemLp (fun z => u z J m) 2 (volume.restrict K))
    (known : HasWeakOn (U ∩ {z | z i ≠ 0}) u v) : HasWeakOn U u v := by
  refine ⟨hu,hv,?_⟩
  intro J m ψ hψ
  let cut := fun n z => away i n z * ψ z
  have test (n) : Test (U ∩ {z | z i ≠ 0}) (cut n) :=
    ⟨(smooth_away i n).mul hψ.1,hψ.2.1.mul_left,subset_inter
      (tsupport_mul_subset_right.trans hψ.2.2) (tsupport_mul_subset_left.trans (support_away i n))⟩
  have left := tendsto_finset_sum Finset.univ (fun j _ => (weak_test_limit i j
    (hu (J.erase j) m) (square _ _) hψ).const_mul (incidence j J))
  have right := (away_limit i (integrable_pair (hv J m) hψ)).neg
  have pairEq (n) : (∫ z, (v z J m * ψ z) * away i n z) = Pair (fun z => v z J m) (cut n) := by
    apply integral_congr_ae; filter_upwards with z; unfold cut; ring
  simp_rw [pairEq] at right
  exact tendsto_nhds_unique (left.congr (fun n => known.test J m (cut n) (test n))) right

#print axioms removable
#print axioms derivative_pair_zero
end ADMath.HyperplaneRemovability
