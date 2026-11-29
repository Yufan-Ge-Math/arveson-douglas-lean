import ADMath.HilbertGauge
import ADMath.SmoothTestAudit
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Density of compactly supported smooth coefficient tests in a rectangular
gauge. Orthogonality is tested against a fixed finite basis and arbitrary
scalar smooth test functions. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ADMath.GaugeDensity
open ProjectiveCurvature HilbertGauge
variable {s : ℕ} {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (G : Z s → E →L[ℂ] F)
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

theorem mem_encode (hG : Continuous G) (f : Z s → E) (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp (fun z => G z (f z)) 2 volume := by
  exact (hG.clm_apply hf).memLp_of_hasCompactSupport (hc.mono (fun z hz he =>
    hz (by simp only [he,map_zero])))

theorem dense_of_scalar_tests (hG : Continuous G) (D : Submodule ℂ (sections volume G))
    (tests : ∀ (v : E) (g : Z s → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g),
      ∀ h : MemLp (fun z => G z ((g z:ℂ) • v)) 2 volume,
        ofFunction volume G (fun z => (g z:ℂ) • v) h ∈ D) : Dense (D : Set (sections volume G)) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro u hu
  let L := fun z => (G z).adjoint
  have hl : Continuous L := ContinuousLinearMap.adjoint.continuous.comp hG
  let b := Module.finBasis ℂ E
  have loc := decode_locallyIntegrable volume G L hl u
  have vanish (i : Fin (Module.finrank ℂ E)) :
      ∀ᵐ z, ⟪b i,decode volume G L u z⟫ = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · apply locallyIntegrable_iff.mpr
      intro S hS
      exact (innerSL ℂ (b i)).integrable_comp (loc.integrableOn_isCompact hS)
    intro g hg hc
    let f := fun z => (g z:ℂ) • b i
    have hf : Continuous f := (Complex.continuous_ofReal.comp hg.continuous).smul continuous_const
    have cf : HasCompactSupport f := hc.mono fun z hz he => hz (by simp only [f,he,Complex.ofReal_zero,zero_smul])
    let h := mem_encode G hG f hf cf
    let v := ofFunction volume G f h
    have orth : ⟪v.val,u.val⟫ = 0 := D.inner_right_of_mem_orthogonal (tests (b i) g hg hc h) hu
    rw [MeasureTheory.L2.inner_def] at orth
    refine Eq.trans (integral_congr_ae ?_) orth
    filter_upwards [h.coeFn_toLp] with z hz
    change g z • ⟪b i,(G z).adjoint (u.val z)⟫ = ⟪v.val z,u.val z⟫
    rw [(G z).adjoint_inner_right]
    change _ = ⟪h.toLp _ z,u.val z⟫
    rw [hz]
    simp only [f,map_smul,inner_smul_left,Complex.conj_ofReal,Complex.real_smul]
  have all := ae_all_iff.mpr vanish
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [all,u.property,Lp.coeFn_zero F 2 volume] with z hz hmem zero
  change u.val z = (0 : Lp F 2 (volume : Measure (Z s))) z
  rw [zero]; change u.val z = 0
  obtain ⟨w,hw⟩ := hmem
  change G z w = u.val z at hw
  have adjzero : (G z).adjoint (u.val z) = 0 :=
    InnerProductSpace.ext_inner_left_basis b (fun i => (hz i).trans (inner_zero_right _).symm)
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  calc
    ⟪u.val z,u.val z⟫ = ⟪G z w,u.val z⟫ := by rw [hw]
    _ = ⟪w,(G z).adjoint (u.val z)⟫ := ((G z).adjoint_inner_right ..).symm
    _ = 0 := by rw [adjzero,inner_zero_right]

#print axioms dense_of_scalar_tests
end ADMath.GaugeDensity
