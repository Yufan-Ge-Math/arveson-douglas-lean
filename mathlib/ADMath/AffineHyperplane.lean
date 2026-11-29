import ADMath.AffineShear

/-! Removability for all nonempty-complement affine hyperplanes. The
normalization of a nonzero pivot is achieved by a complex affine shear
preserving Lebesgue measure. The original graph is tested in its own
coordinates; no covariance of weak exterior forms is assumed. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate ENNReal
namespace ADMath.AffineHyperplane
open ProjectiveCurvature ChartGreen WeakExteriorDolbeault WeightedAffineDegree
variable {s q : ℕ}

structure Change (s : ℕ) where
  E : Z s ≃ₜ Z s
  preserving : MeasurePreserving E volume volume
  J : Z s →L[ℂ] Z s
  deriv : ∀ z, HasFDerivAt E J z
  smooth : ContDiff ℝ ∞ E

def small (P : Change s) (i : Fin s) (n : ℕ) (z : Z s) := HyperplaneCutoff.small i n (P.E z)
def away (P : Change s) (i : Fin s) (n : ℕ) (z : Z s) := 1-small P i n z

theorem smooth_small (P : Change s) (i : Fin s) (n : ℕ) : Smooth (small P i n) :=
  (HyperplaneCutoff.smooth_small i n).comp P.smooth
theorem smooth_away (P : Change s) (i : Fin s) (n : ℕ) : Smooth (away P i n) := contDiff_const.sub (smooth_small ..)

theorem support_away (P : Change s) (i : Fin s) (n : ℕ) :
    tsupport (away P i n) ⊆ {z | P.E z i ≠ 0} := by
  intro z hz h
  have off := not_mem_tsupport_iff_eventuallyEq.mp
    (fun ht => HyperplaneCutoff.support_away i n ht h)
  apply (not_mem_tsupport_iff_eventuallyEq.mpr ?_) hz
  change (fun x => HyperplaneCutoff.away i n (P.E x)) =ᶠ[𝓝 z] fun _ => 0
  exact off.comp_tendsto (P.E.continuous.continuousAt : Tendsto P.E (𝓝 z) (𝓝 (P.E z)))

theorem away_limit (P : Change (s+1)) (i : Fin (s+1)) {f : Scalar (s+1)} (hf : Integrable f) :
    Tendsto (fun n => ∫ z, f z*away P i n z) atTop (𝓝 (∫ z, f z)) := by
  let e := P.E.toMeasurableEquiv
  have inv := P.preserving.symm e
  have lim := HyperplaneRemovability.away_limit i ((inv.integrable_comp hf.1).mpr hf)
  have eqn (n) := P.preserving.integral_comp e.measurableEmbedding
    (fun z => f (P.E.symm z)*HyperplaneCutoff.away i n z)
  simp only [P.E.symm_apply_apply] at eqn
  change Tendsto (fun n => ∫ z, f (P.E.symm z) * HyperplaneCutoff.away i n z) atTop
    (𝓝 (∫ z, f (P.E.symm z))) at lim
  have invEq : (∫ z, f (P.E.symm z)) = ∫ z, f z := inv.integral_comp e.symm.measurableEmbedding f
  rw [invEq] at lim
  exact lim.congr (fun n => (eqn n).symm)

theorem derivative_pair_zero (P : Change (s+1)) (i j : Fin (s+1)) {f : Scalar (s+1)}
    (hf : MemLp f 2 volume) (hc : HasCompactSupport f) :
    Tendsto (fun n => ∫ z, f z * wirtinger true j (small P i n) z) atTop (𝓝 0) := by
  let e := P.E.toMeasurableEquiv
  have inv := P.preserving.symm e
  let g := f ∘ P.E.symm
  have hg : MemLp g 2 volume := hf.comp_measurePreserving inv
  have gc : HasCompactSupport g := hc.comp_homeomorph P.E.symm
  let b := fun k => conj (P.J (Pi.single j 1) k)
  have deriv (n z) : wirtinger true j (small P i n) z =
      ∑ k, b k*wirtinger true k (HyperplaneCutoff.small i n) (P.E z) := by
    change ExteriorDolbeault.gradient _ _ _ = _
    rw [←DirectionalCochains.antiDir_basis,show small P i n = (fun y => HyperplaneCutoff.small i n (P.E y)) from rfl,
      DirectionalCochains.antiDir_comp ((HyperplaneCutoff.smooth_small i n).differentiable (by simp) _) (P.deriv _).differentiableAt,
      (P.deriv _).fderiv,ExteriorFrameChange.anti_coordinates]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)
  have ae (n k) := P.preserving.integral_comp e.measurableEmbedding
    (fun z => g z*wirtinger true k (HyperplaneCutoff.small i n) z)
  have gi (n k) : Integrable (fun z => g z*wirtinger true k (HyperplaneCutoff.small i n) z) := by
    have supp : HasCompactSupport g := gc
    have L := hg.locallyIntegrable (by norm_num : 1 ≤ (2:ℝ≥0∞))
    apply (integrableOn_iff_integrable_of_support_subset (s:=tsupport g) ?_).mp
    · exact (L.integrableOn_isCompact supp).mul_continuousOn (w_smooth
        (HyperplaneCutoff.smooth_small i n) true k).continuous.continuousOn supp
    · exact (Function.support_mul_subset_left ..).trans (subset_tsupport g)
  have eqn (n) : (∫ z, f z*wirtinger true j (small P i n) z) =
      ∑ k, b k*∫ z, g z*wirtinger true k (HyperplaneCutoff.small i n) z := by
    simp_rw [←ae n,←integral_const_mul]
    rw [←integral_finset_sum]
    · apply integral_congr_ae
      filter_upwards with z
      simp only [deriv,Finset.mul_sum,Finset.sum_apply,g,Function.comp_apply,P.E.symm_apply_apply]
      apply Finset.sum_congr rfl
      intro k _; ring
    · intro k _
      exact ((P.preserving.integrable_comp (gi n k).1).mpr (gi n k)).const_mul _
  have lim := tendsto_finset_sum Finset.univ (fun k _ =>
    (HyperplaneRemovability.derivative_pair_zero i k hg gc).const_mul (b k))
  simpa only [eqn,mul_zero,Finset.sum_const_zero] using lim

theorem weak_test_limit (P : Change (s+1)) (i j : Fin (s+1)) {U : Set (Z (s+1))} {f ψ : Scalar (s+1)}
    (loc : LocallyIntegrableOn f U volume)
    (hf : ∀ K ⊆ U, IsCompact K → MemLp f 2 (volume.restrict K)) (hψ : Test U ψ) :
    Tendsto (fun n => Pair f (wirtinger true j (fun z => away P i n z * ψ z))) atTop
      (𝓝 (Pair f (wirtinger true j ψ))) := by
  let d := wirtinger true j
  let u := fun z => f z*d ψ z
  let v := fun z => f z*ψ z
  have ui : Integrable u := integrable_pair loc (derivative_test hψ j)
  have vi : MemLp v 2 volume := HyperplaneRemovability.square_test hf hψ
  have vc : HasCompactSupport v := hψ.2.1.mul_left
  have deriv (n z) : d (away P i n) z = -d (small P i n) z := by
    have eq : fderiv ℝ (away P i n) z = 0 - fderiv ℝ (small P i n) z :=
      ((hasFDerivAt_const (x := z) (1:ℂ)).sub (((smooth_small P i n).differentiable (by simp) z).hasFDerivAt)).fderiv
    change (2:ℂ)⁻¹*(fderiv ℝ (away P i n) z _ + Complex.I*fderiv ℝ (away P i n) z _) =
      -((2:ℂ)⁻¹*(fderiv ℝ (small P i n) z _ + Complex.I*fderiv ℝ (small P i n) z _))
    rw [eq]; simp; ring
  have eps (n) : Integrable (fun z => v z*d (small P i n) z) := by
    have test : Test U (fun z => ψ z*d (small P i n) z) :=
      ⟨hψ.1.mul (w_smooth (smooth_small P i n) true j),hψ.2.1.mul_right,tsupport_mul_subset_left.trans hψ.2.2⟩
    simpa only [v,mul_assoc] using integrable_pair loc test
  have cut (n) : Integrable (fun z => u z*away P i n z) := by
    have test : Test U (fun z => d ψ z*away P i n z) :=
      ⟨(derivative_test hψ j).1.mul (smooth_away P i n),(derivative_test hψ j).2.1.mul_right,
        tsupport_mul_subset_left.trans (derivative_test hψ j).2.2⟩
    simpa only [u,mul_assoc] using integrable_pair loc test
  have eqn (n) : Pair f (d (fun z => away P i n z * ψ z)) =
      (∫ z, u z*away P i n z) - ∫ z, v z*d (small P i n) z := by
    rw [←integral_sub (cut n) (eps n)]; apply integral_congr_ae
    filter_upwards with z
    change f z * wirtinger true j _ z = _
    rw [w_prod ((smooth_away P i n).differentiable (by simp) z) (hψ.1.differentiable (by simp) z)]
    change f z*(away P i n z*d ψ z + ψ z*d (away P i n) z) = _
    rw [deriv]; dsimp only [u,v]; ring
  change Tendsto (fun n => Pair f (d (fun z => away P i n z * ψ z))) _ _
  simp_rw [eqn]
  simpa only [sub_zero] using (away_limit P i ui).sub (derivative_pair_zero P i j vi vc)

theorem removable_change (P : Change (s+1)) (i : Fin (s+1)) {U : Set (Z (s+1))} {u v : ExteriorDolbeault.Field (s+1) q}
    (hu : Loc U u) (hv : Loc U v)
    (square : ∀ J m K, K ⊆ U → IsCompact K → MemLp (fun z => u z J m) 2 (volume.restrict K))
    (known : HasWeakOn (U ∩ {z | P.E z i ≠ 0}) u v) : HasWeakOn U u v := by
  refine ⟨hu,hv,?_⟩
  intro J m ψ hψ
  let cut := fun n z => away P i n z * ψ z
  have test (n) : Test (U ∩ {z | P.E z i ≠ 0}) (cut n) :=
    ⟨(smooth_away P i n).mul hψ.1,hψ.2.1.mul_left,subset_inter
      (tsupport_mul_subset_right.trans hψ.2.2) (tsupport_mul_subset_left.trans (support_away P i n))⟩
  have left := tendsto_finset_sum Finset.univ (fun j _ => (weak_test_limit P i j
    (hu (J.erase j) m) (square _ _) hψ).const_mul (incidence j J))
  have right := (away_limit P i (integrable_pair (hv J m) hψ)).neg
  have pairEq (n) : (∫ z, (v z J m * ψ z) * away P i n z) = Pair (fun z => v z J m) (cut n) := by
    apply integral_congr_ae; filter_upwards with z; unfold cut; ring
  simp_rw [pairEq] at right
  exact tendsto_nhds_unique (left.congr (fun n => known.test J m (cut n) (test n))) right


def flatten {s : ℕ} (i : Fin (s+1)) (a : ℂ) (L : Z s →L[ℂ] ℂ) : Change (s+1) where
  E := AffineShear.homeo i (fun v => a+L v) (continuous_const.add L.continuous)
  preserving := AffineShear.preserve .. 
  J := AffineShear.linearShift i L
  deriv := AffineShear.affine_deriv i a L
  smooth := by
    change ContDiff ℝ ∞ (AffineShear.shift i (fun v => a+L v))
    rw [funext (AffineShear.affine_formula i a L)]
    exact contDiff_const.add ((AffineShear.linearShift i L).restrictScalars ℝ).contDiff

theorem removable (a : ℂ) (b : Fin s → ℂ) (nontriv : a ≠ 0 ∨ b ≠ 0)
    {U : Set (Z s)} {u v : ExteriorDolbeault.Field s q} (hu : Loc U u) (hv : Loc U v)
    (square : ∀ J m K, K ⊆ U → IsCompact K → MemLp (fun z => u z J m) 2 (volume.restrict K))
    (known : HasWeakOn (U ∩ {z | a + ∑ i, b i*z i ≠ 0}) u v) : HasWeakOn U u v := by
  by_cases zero : b=0
  · have nz := nontriv.resolve_right (not_ne_iff.mpr zero)
    simpa [zero,nz] using known
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! h; exact zero (funext h)
  cases s with
  | zero => exact Fin.elim0 i
  | succ s =>
    let L : Z s →L[ℂ] ℂ := ∑ k, (b (i.succAbove k)/b i) • ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin s => ℂ) k
    let P := flatten i (a/b i) L
    have eq (z : Z (s+1)) : P.E z i = (a+∑ k,b k*z k)/b i := by
      change AffineShear.shift i (fun w => a/b i + L w) z i = _
      simp only [AffineShear.shift,if_pos rfl,L,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply,smul_eq_mul,AffineShear.rest]
      rw [i.sum_univ_succAbove (fun k => b k*z k)]
      simp only [div_eq_mul_inv,Finset.sum_mul,mul_right_comm _ (b i)⁻¹]
      rw [←Finset.sum_mul]
      field_simp [hi]; ring
    apply removable_change P i hu hv square
    have equiv : {z : Z (s+1) | P.E z i ≠ 0} = {z | a + ∑ k,b k*z k ≠ 0} := by
      ext z; simp [eq,hi]
    rwa [equiv]

#print axioms removable
end ADMath.AffineHyperplane
