import ADMath.FlatHilbertPair
import ADMath.ChartTestLimits

/-! Every maximal affine Dolbeault graph with locally square-integrable
components can be approximated in both graph coordinates on a prescribed
compact set. No adjoint-domain hypothesis enters this local construction. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace ADMath.CompactDolbeaultApprox
open ProjectiveCurvature ChartGreen MatrixBochner MatrixExteriorBochner ChernJointCore ChernWeightedExhaustion
open AffineMollifierCore AffineJointCore MollifierL2 FlatHilbertPair
variable {s q : ℕ}

def LocalSquare (u : ExteriorDolbeault.Field s q) := ∀ K : Set (Z s), IsCompact K →
  ∀ J m, MemLp (fun z => u z J m) 2 (volume.restrict K)

theorem times_local {f χ : Scalar s} (hχ : Continuous χ) (cχ : HasCompactSupport χ)
    (h : MemLp f 2 (volume.restrict (tsupport χ))) : MemLp (fun z => χ z*f z) 2 volume := by
  let S := tsupport χ
  have hf := (memLp_indicator_iff_restrict (isClosed_tsupport χ).measurableSet).mpr h
  obtain ⟨B,hB⟩ := cχ.exists_bound_of_continuous hχ
  have m : MemLp (fun z => χ z * S.indicator f z) 2 volume := hf.of_le_mul
    (hχ.aestronglyMeasurable.mul hf.1)
    (ae_of_all _ (fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)))
  apply (memLp_congr_ae ?_).mp m
  filter_upwards with z
  by_cases e : z∈S
  · rw [indicator_of_mem e]
  · simp [S,e,image_eq_zero_of_nmem_tsupport e]

theorem localized {u v : ExteriorDolbeault.Field s q} (h : WeakExteriorDolbeault.HasWeakOn univ u v)
    (u2 : LocalSquare u) (v2 : LocalSquare v) {K : Set (Z s)} (kc : IsCompact K) :
    ∃ (a b : ExteriorDolbeault.Field s q) (f : ℕ → ExteriorDolbeault.Field s q),
      (∀ z∈K, a z = u z ∧ b z = v z) ∧ (∀ n J m, Smooth (fun z => f n z J m)) ∧
      (∀ J m, Small (fun n z => f n z J m-a z J m)) ∧
      (∀ J m, Small (fun n z => ExteriorDolbeault.dbar (f n) z J m-b z J m)) ∧
      (∀ J m, MemLp (fun z => a z J m) 2 volume) ∧ (∀ J m, MemLp (fun z => b z J m) 2 volume) := by
  obtain ⟨B,_,hB⟩ := kc.isBounded.subset_ball_lt 0 0
  obtain ⟨N,hN⟩ := exists_nat_gt B
  let χ := AffineExhaustion.cutoff s N
  have reg := AffineExhaustion.smooth s N
  have supp := AffineExhaustion.compact s N
  have one (z) (hz : z∈K) : χ =ᶠ[𝓝 z] fun _ => 1 := by
    have e := hB hz
    rw [mem_ball,dist_zero_right] at e
    have ev : ∀ᶠ y in 𝓝 z, ‖y‖ < AffineExhaustion.radius N :=
      continuous_norm.continuousAt (gt_mem_nhds (by dsimp [AffineExhaustion.radius]; linarith))
    exact ev.mono fun y hy => AffineExhaustion.one hy.le
  let U : Forms s q := fun J m z => u z J m
  let V : Forms s q := fun J m z => v z J m
  let A := multiply χ U
  let B := multiply χ V + escape true (insertion s) χ U
  have wh : WeakDbar U V := FlatHilbertPair.weak_of_exterior h
  have w : WeakDbar A B := by
    have a := WeakSymbolCutoff.weak_times wh reg
    rw [comm_pack] at a
    exact a
  have am (J m) : MemLp (A J m) 2 volume := times_local reg.continuous supp (u2 _ supp J m)
  have bm (J m) : MemLp (B J m) 2 volume := by
    apply (times_local reg.continuous supp (v2 _ supp J m)).add
    apply memLp_finset_sum
    intro i _
    apply memLp_finset_sum
    intro L _
    exact (times_local (w_smooth reg true i).continuous (compact_w supp true i)
      (u2 _ (compact_w supp true i) L m)).const_mul _
  let f (n : ℕ) : Forms s q := fun J m => moll n (A J m)
  have compactA (J m) : HasCompactSupport (A J m) := supp.mul_right
  have sm (n J m) : Smooth (f n J m) :=
    WeakDolbeault.diff_regularize ((am J m).locallyIntegrable (by norm_num))
      (WeakPolynomial.kernel_smooth s n) (WeakPolynomial.kernel_compact s n)
  have lim J m := graph_small w (fun _ _ => continuous_const) (fun j => am _ _) (fun j => compactA _ _)
    (fun j => bm _ _) (ChartFormsGreen.coding s q (J,m))
  refine ⟨field A,field B,fun n => field (f n),?_,sm,fun J m => moll_small (am J m),?_,am,bm⟩
  · intro z hz
    have e := (one z hz).self_of_nhds
    have dd (i : Fin s) : wirtinger true i χ z = 0 := by
      rw [ExteriorDolbeault.wirtinger_congr (one z hz) i]
      change (2:ℂ)⁻¹*(fderiv ℝ (fun _ : Z s => (1:ℂ)) z _ + _*fderiv ℝ _ z _) = 0
      simp
    constructor <;> funext J m <;> simp [field,A,B,multiply,e,escape,dd,U,V]
  · intro J m
    simp only [←FlatHilbertPair.exterior_agrees]
    have hpack (n) : (fun m => moll n (pack A m)) = pack (f n) := rfl
    have g := lim J m
    change Small (fun n z => differential true (lift (insertion s)) 0 (pack (f n))
      (ChartFormsGreen.coding s q (J,m)) z - pack B (ChartFormsGreen.coding s q (J,m)) z) at g
    simpa only [dbar_form,pack,Equiv.symm_apply_apply,field] using g

#print axioms localized
end ADMath.CompactDolbeaultApprox
