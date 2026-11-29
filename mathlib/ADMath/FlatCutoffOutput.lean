import ADMath.FlatProjectiveInput

/-! The affine primitive and the Leibniz error, multiplied by a member
of the fixed partition, define genuine projective Hilbert sections of the
same chart. Both projective energies are controlled by the solved flat
energy with the same normalization constant. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ADMath.FlatCutoffOutput
open ProjectiveCurvature ProjectiveFormGreen ProjectiveHilbertGauge
open AffineProjectiveComparison ProjectiveChartVolume ChartGaugeTransfer FlatGaugeMaximal FlatProjectiveInput
variable {s t q p : ℕ}
local instance (ι : Type*) [Fintype ι] : MeasurableSpace (EuclideanSpace ℂ ι) := borel _
local instance (ι : Type*) [Fintype ι] : BorelSpace (EuclideanSpace ℂ ι) := ⟨rfl⟩

def wedgeValue {p : ℕ} (χ : ChartGreen.Scalar s) (x : Z s → E s q p) (z : Z s) : E s q (p+1) :=
  (WithLp.equiv 2 _).symm (FixedCutoffResidual.image (fun i => wirtinger true i χ z) (fun j => x z j))

theorem wedge_measurable {χ : ChartGreen.Scalar s} (hχ : ChartGreen.Smooth χ) {x : Z s → E s q p}
    (hx : Measurable x) : Measurable (wedgeValue χ x) := by
  apply (EuclideanSpace.equiv _ ℂ).symm.continuous.measurable.comp
  apply measurable_pi_lambda; intro j
  let J := (enc s (p+1) q).symm j
  change Measurable (fun z => ∑ i, if hi : i∈J.1.val then _ else 0)
  apply Finset.measurable_sum; intro i _
  by_cases hi : i∈J.1.val
  · simp only [dif_pos hi]
    exact (measurable_const.mul (w_smooth hχ true i).continuous.measurable).mul
      ((EuclideanSpace.proj (𝕜 := ℂ) _).continuous.measurable.comp hx)
  · simp only [dif_neg hi]; exact measurable_const

theorem output (s p : ℕ) :
    ∃ F : Finset (ProjectiveMeasure.Base s), ∃ C : ℝ, 0≤C ∧
      (∀ z, ∑ a∈F, ProjectiveCutoffs.partition F FixedAffinePartition.radius a z=1) ∧
      (∀ a : F, ChartGreen.Smooth (FixedAffinePartition.cutAt F a) ∧ HasCompactSupport (FixedAffinePartition.cutAt F a)) ∧
      (∀ a x, 0≤ProjectiveCutoffs.partition F FixedAffinePartition.radius a x ∧ ProjectiveCutoffs.partition F FixedAffinePartition.radius a x≤1) ∧
      ∀ (a : F) {t q : ℕ} (k n : ℕ) {r : ℝ} (hr : 0<r) {P : Frame s t q} (hP : IsOrthonormalFrame P),
      let A := FlatGaugeMaximal.gauge (PenalizedFlatSolve.model k n hr hP) p
      let B := ProjectiveMaximal.actual p k hr hP
      let B' := ProjectiveMaximal.actual (p+1) k hr hP
      let χ := FixedAffinePartition.cutAt F a
      ∀ u : WeakGaugeGraph.Space A, ∃ f : WeakGaugeGraph.Space B, ∃ h : WeakGaugeGraph.Space B',
        coeffs B f =ᵐ[volume] (fun z => χ z • coeffs A u z) ∧
        coeffs B' h =ᵐ[volume] wedgeValue χ (coeffs A u) ∧
        ‖f‖^2 ≤ C*(normalization s*‖u‖^2) ∧ ‖h‖^2 ≤ C*(normalization s*‖u‖^2) := by
  obtain ⟨F,C,c0,unit,sm,bdd,bound⟩ := FixedCutoffResidual.partition_bounds_smooth s p
  refine ⟨F,C,c0,unit,sm,bdd,?_⟩
  intro a t q k n r hr P hP
  let A := FlatGaugeMaximal.gauge (PenalizedFlatSolve.model k n hr hP) p
  let B := ProjectiveMaximal.actual p k hr hP
  let B' := ProjectiveMaximal.actual (p+1) k hr hP
  let χ := FixedAffinePartition.cutAt F a
  dsimp only
  intro u
  let x := coeffs A u
  have mx : Measurable x := decoded_measurable A u
  have iq := flat_input p k n hr hP u
  have bb := bound a k n r P (fun z j => x z j)
    (fun j => (EuclideanSpace.proj (𝕜 := ℂ) j).continuous.measurable.comp mx) iq.1
  have hχ : ChartGreen.Smooth χ := by
    exact (sm a).1
  have mχ : Measurable (fun z => χ z • x z) := hχ.continuous.measurable.smul mx
  obtain ⟨f,hf,ef⟩ := projective_realize p k hr hP (fun z => χ z • x z) mχ bb.1
  obtain ⟨e,he,ee⟩ := projective_realize (p+1) k hr hP (wedgeValue χ x) (wedge_measurable hχ mx) bb.2.1
  refine ⟨f,e,hf,he,ef.le.trans (bb.2.2.1.trans_eq ?_),ee.le.trans (bb.2.2.2.trans_eq ?_)⟩
  all_goals exact congrArg (fun y => C*y) iq.2

end ADMath.FlatCutoffOutput
