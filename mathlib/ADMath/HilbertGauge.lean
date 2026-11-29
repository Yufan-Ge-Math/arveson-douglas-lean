import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A concrete Hilbert space of measurable sections in a rectangular local
gauge, realized as a closed subspace of ordinary L². The test pairings below
are continuous for the ambient L² norm, even for a point-dependent change of
frame which is bounded only on compact sets. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace ADMath.HilbertGauge
variable {X E F : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (μ : Measure X) (G : X → E →L[ℂ] F)

def sections : Submodule ℂ (Lp F 2 μ) where
  carrier := {u | ∀ᵐ z ∂μ, u z ∈ LinearMap.range (G z).toLinearMap}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero F 2 μ] with z hz
    rw [hz]; exact Submodule.zero_mem _
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf,hg,Lp.coeFn_add f g] with z hx hy h
    rw [h]; exact Submodule.add_mem _ hx hy
  smul_mem' := by
    intro c f hf
    filter_upwards [hf,Lp.coeFn_smul c f] with z hx h
    rw [h]; exact Submodule.smul_mem _ c hx

omit [CompleteSpace F] in
theorem closed_sections : IsClosed (sections μ G : Set (Lp F 2 μ)) := by
  apply IsSeqClosed.isClosed
  intro v u hv conv
  obtain ⟨n,_,ae⟩ := (tendstoInMeasure_of_tendsto_Lp conv).exists_seq_tendsto_ae
  have all : ∀ᵐ z ∂μ, ∀ k, v k z ∈ LinearMap.range (G z).toLinearMap := ae_all_iff.mpr hv
  filter_upwards [all,ae] with z hz lim
  exact (LinearMap.range (G z).toLinearMap).closed_of_finiteDimensional.mem_of_tendsto
    lim (Eventually.of_forall (fun k => hz (n k)))

instance : CompleteSpace (sections μ G) := (closed_sections μ G).completeSpace_coe

def ofFunction (u : X → E) (h : MemLp (fun z => G z (u z)) 2 μ) : sections μ G :=
  ⟨h.toLp _, by
    filter_upwards [h.coeFn_toLp] with z hz
    exact ⟨u z,hz.symm⟩⟩

def decode (L : X → F →L[ℂ] E) (u : sections μ G) (z : X) : E := L z (u.val z)

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
theorem realizes (L : X → F →L[ℂ] E) (left : ∀ z v, L z (G z v) = v) (u : sections μ G) :
    (fun z => G z (decode μ G L u z)) =ᵐ[μ] u.val := by
  filter_upwards [u.property] with z hz
  obtain ⟨v,hv⟩ := hz
  change G z v = u.val z at hv
  simp only [decode,←hv,left]

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
theorem decode_ofFunction (L : X → F →L[ℂ] E) (left : ∀ z v, L z (G z v) = v)
    (u : X → E) (h : MemLp (fun z => G z (u z)) 2 μ) :
    decode μ G L (ofFunction μ G u h) =ᵐ[μ] u := by
  filter_upwards [h.coeFn_toLp] with z hz
  exact (congrArg (L z) hz).trans (left z _)

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
theorem decode_add_ae (L : X → F →L[ℂ] E) (u v : sections μ G) :
    decode μ G L (u+v) =ᵐ[μ] (fun z => decode μ G L u z + decode μ G L v z) := by
  filter_upwards [Lp.coeFn_add u.val v.val] with z hz
  exact (congrArg (L z) hz).trans (map_add ..)

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
theorem decode_smul_ae (L : X → F →L[ℂ] E) (c : ℂ) (u : sections μ G) :
    decode μ G L (c • u) =ᵐ[μ] (fun z => c • decode μ G L u z) := by
  filter_upwards [Lp.coeFn_smul c u.val] with z hz
  exact (congrArg (L z) hz).trans (map_smul ..)

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
theorem decode_zero_ae (L : X → F →L[ℂ] E) : decode μ G L 0 =ᵐ[μ] 0 := by
  filter_upwards [Lp.coeFn_zero F 2 μ] with z hz
  exact (congrArg (L z) hz).trans (map_zero _)

section Pairing
variable [TopologicalSpace X] [BorelSpace X] [IsLocallyFiniteMeasure μ]
variable [SecondCountableTopology X] [LocallyCompactSpace X] [T2Space X]
variable (L : X → F →L[ℂ] E) (hL : Continuous L)
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

include hL in
theorem continuous_pairing (φ : X → E) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Continuous (fun u : sections μ G => ∫ z, ⟪φ z,decode μ G L u z⟫ ∂μ) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let ψ := fun z => (L z).adjoint (φ z)
  have smooth : Continuous ψ := (ContinuousLinearMap.adjoint.continuous.comp hL).clm_apply hφ
  have supp : HasCompactSupport ψ := hc.mono (fun z hz hzero => hz (by simp only [ψ,hzero,map_zero]))
  have mem : MemLp ψ 2 μ := smooth.memLp_of_hasCompactSupport supp
  let p := mem.toLp ψ
  have ident (u : sections μ G) : ⟪p,u.val⟫ = ∫ z, ⟪φ z,decode μ G L u z⟫ ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [mem.coeFn_toLp] with z hz
    exact (congrArg (fun x => ⟪x,u.val z⟫) hz).trans ((L z).adjoint_inner_left _ _)
  simpa only [←ident] using (innerSL ℂ p).continuous.comp
    (continuous_subtype_val : Continuous (fun u : sections μ G => u.val))
include hL in
theorem decode_locallySquare (u : sections μ G) {K : Set X} (hK : IsCompact K) :
    MemLp (decode μ G L u) 2 (μ.restrict K) := by
  obtain ⟨C,hC⟩ := hK.bddAbove_image hL.norm.continuousOn
  apply MemLp.of_le_mul ((Lp.memLp u.val).restrict K)
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      hL.aestronglyMeasurable (Lp.memLp u.val).1).restrict (c := C)
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  exact ((L z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hC (mem_image_of_mem _ hz)) (norm_nonneg _))

include hL in
theorem decode_locallyIntegrable (u : sections μ G) : LocallyIntegrable (decode μ G L u) μ := by
  apply locallyIntegrable_iff.mpr
  intro S hS
  obtain ⟨C,hC⟩ := hS.bddAbove_image hL.norm.continuousOn
  have base := (Lp.memLp u.val).locallyIntegrable (by norm_num : 1 ≤ (2:ℝ≥0∞))
  apply ((base.integrableOn_isCompact hS).norm.const_mul C).mono'
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
      hL.aestronglyMeasurable (Lp.memLp u.val).1).restrict
  filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
  exact ((L z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC (mem_image_of_mem _ hz)) (norm_nonneg _))

end Pairing
#print axioms closed_sections
#print axioms continuous_pairing
end ADMath.HilbertGauge
