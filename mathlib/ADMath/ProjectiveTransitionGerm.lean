import ADMath.SmoothExteriorPullback
import ADMath.TranslatedSlotScale
import ADMath.ProjectiveLocalIntegral

/-! A global smooth representative of a projective coordinate change on a
neighborhood of any compact subset of its overlap. Changes preserve the
positive probability density and preserve Lebesgue null sets. -/
noncomputable section
open Matrix Filter Set MeasureTheory
open scoped ComplexConjugate ContDiff Topology ADMath.ProjectiveMeasure
namespace ADMath.ProjectiveTransitionGerm
open ProjectiveCurvature ProjectiveAtlas ProjectiveInvariance ProjectiveCochainSections
open ProjectiveChartVolume ProjectiveChartTransport
variable {s : ℕ}

theorem preserving (U V : Unitary s) : MeasurePreserving (transitionMap U V) (chartMeasure s) (chartMeasure s) :=
  (coords_preserving s).comp (ProjectiveLocalIntegral.chart_preserving _)

theorem equivalent_volume (s : ℕ) : volume ≪ chartMeasure s ∧ chartMeasure s ≪ volume :=
  ⟨withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp (continuous_weight s).measurable).aemeasurable
    (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (weight_pos z)).ne'), withDensity_absolutelyContinuous ..⟩

theorem preserves_null (U V : Unitary s) : Measure.QuasiMeasurePreserving (transitionMap U V) volume volume := by
  let T := transitionMap U V
  have h := preserving U V
  refine ⟨h.measurable,?_⟩
  have a := ((equivalent_volume s).1.map h.measurable)
  rw [h.map_eq] at a
  exact a.trans (equivalent_volume s).2

theorem numerator_smooth (U : Unitary s) (i : Fin (s+1)) : ChartGreen.Smooth (numerator U i) := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (s+1) => ℂ)
  have hd : ContDiff ℝ ∞ (fun z : Z s => (Fin.cons 1 z : Fin (s+1) → ℂ)) := by
    apply contDiff_pi.mpr
    intro j
    cases j using Fin.cases with
    | zero => exact contDiff_const
    | succ j => exact contDiff_apply ℝ ℂ j
  exact (contDiff_apply ℝ ℂ i).comp ((e.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
    (((U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff).comp ((e.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp hd)))

def sqDen (U : Unitary s) (z : Z s) : ℝ := Complex.normSq (numerator U 0 z)

theorem sqDen_smooth (U : Unitary s) : ContDiff ℝ ∞ (sqDen U) := by
  change ContDiff ℝ ∞ (fun z => (numerator U 0 z).re*(numerator U 0 z).re +
    (numerator U 0 z).im*(numerator U 0 z).im)
  have r := Complex.reCLM.contDiff.comp (numerator_smooth U 0)
  have i := Complex.imCLM.contDiff.comp (numerator_smooth U 0)
  exact (r.mul r).add (i.mul i)

def extended (U : Unitary s) (δ : ℝ) (z : Z s) : Z s := fun i =>
  numerator U i.succ z * conj (numerator U 0 z) * (TranslatedSlotScale.safeInv (sqDen U z / δ) / δ : ℝ)

theorem extended_smooth (U : Unitary s) (δ : ℝ) : ContDiff ℝ ∞ (extended U δ) := by
  apply contDiff_pi.mpr
  intro i
  exact ((numerator_smooth U i.succ).mul (Complex.conjCLE.contDiff.comp (numerator_smooth U 0))).mul
    (Complex.ofRealCLM.contDiff.comp ((TranslatedSlotScale.safe_smooth.comp ((sqDen_smooth U).div_const δ)).div_const δ))

theorem extended_eq {U V : Unitary s} {δ : ℝ} (d0 : 0<δ) {z : Z s} (h : δ/2 ≤ sqDen (U.trans V.symm) z) :
    transitionMap U V z = extended (U.trans V.symm) δ z := by
  let W := U.trans V.symm
  have nn : sqDen W z ≠ 0 := by change δ/2 ≤ sqDen W z at h; linarith
  have ne : numerator W 0 z ≠ 0 := fun e => nn (by simp [sqDen,e])
  have d : 1/2 ≤ sqDen W z/δ := (le_div_iff₀ d0).mpr (by change δ/2 ≤ sqDen W z at h; linarith)
  funext i
  rw [show transitionMap U V z = _ from transition W z]
  change numerator W i.succ z / numerator W 0 z = _ * conj (numerator W 0 z) * (TranslatedSlotScale.safeInv (sqDen W z/δ)/δ:ℝ)
  rw [TranslatedSlotScale.safe_eq d,show (sqDen W z/δ)⁻¹/δ=(sqDen W z)⁻¹ by field_simp [nn,d0.ne']; ring]
  change _ = _ * conj (numerator W 0 z) * ((Complex.normSq (numerator W 0 z))⁻¹:ℝ)
  rw [Complex.ofReal_inv,←Complex.mul_conj]
  field_simp [ne]
  dsimp only [W]
  ring

theorem compact_extension (U V : Unitary s) {K : Set (Z s)} (hK : IsCompact K) (sub : K ⊆ overlapSet U V) :
    ∃ S : Z s → Z s, ContDiff ℝ ∞ S ∧ ∀ z∈K, transitionMap U V =ᶠ[𝓝 z] S := by
  by_cases em : K.Nonempty
  · let W := U.trans V.symm
    obtain ⟨w,hw,hm⟩ := hK.exists_isMinOn em (sqDen_smooth W).continuous.continuousOn
    let δ := sqDen W w
    have d0 : 0<δ := Complex.normSq_pos.mpr (sub hw)
    refine ⟨extended W δ,extended_smooth W δ,?_⟩
    intro z hz
    have lb : δ ≤ sqDen W z := hm hz
    have ev : ∀ᶠ y in 𝓝 z, δ/2 < sqDen W y :=
      (sqDen_smooth W).continuous.continuousAt (lt_mem_nhds (by linarith))
    exact ev.mono fun y hy => extended_eq d0 hy.le
  · exact ⟨fun _ => 0,contDiff_const,fun z hz => (em ⟨z,hz⟩).elim⟩

theorem natural (p : ℕ) (U V : Unitary s) (u : ExteriorDolbeault.Field s q)
    (hu : ∀ J m, ChartGreen.Smooth (fun y => u y J m)) {z : Z s} (hz : z∈overlapSet U V)
    (K : AlternatingGram.Face s (p+1)) (m : Fin q) :
    ExteriorDolbeault.dbar (SmoothExteriorPullback.transport p (transitionMap U V) u) z K.val m =
    ∑ J : AlternatingGram.Face s (p+1), CompoundJacobian.pull (p+1)
      (SmoothExteriorPullback.jac (transitionMap U V) z) K J * ExteriorDolbeault.dbar u (transitionMap U V z) J.val m := by
  obtain ⟨S,hS,g⟩ := compact_extension U V (isCompact_singleton (x:=z)) (singleton_subset_iff.mpr hz)
  exact SmoothExteriorPullback.natural_germ p u hu hS (g z (mem_singleton z)) (transition_hol U V hz) K m

#print axioms natural
#print axioms preserving
end ADMath.ProjectiveTransitionGerm
