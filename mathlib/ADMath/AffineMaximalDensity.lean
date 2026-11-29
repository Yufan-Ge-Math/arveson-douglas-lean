import ADMath.GaugeDensity
import ADMath.ProjectiveMaximal

/-! Dense definition of the actual maximal Dolbeault operator in all degrees.
The argument applies also with the purely Euclidean exterior metric. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ADMath.AffineMaximalDensity
open ProjectiveCurvature ProjectiveHilbertGauge ProjectiveMaximal ProjectiveFormGreen
open WeakGaugeGraph ExteriorDolbeault WeakExteriorDolbeault
variable {s q p : ℕ}

def pack (p : ℕ) (u : KahlerForm.Face s → Fin q → ℂ) : EuclideanSpace ℂ (Cols s q p) :=
  (WithLp.equiv 2 _).symm (fun i => u ((enc s p q).symm i).1.val ((enc s p q).symm i).2)

theorem unpack (u : KahlerForm.Face s → Fin q → ℂ)
    (pure : ∀ J m, J.card≠p → u J m = 0) (J m) : ProjectiveMaximal.component p J m (pack p u) = u J m := by
  by_cases h : J.card=p
  · simp only [ProjectiveMaximal.component,dif_pos h]
    change u ((enc s p q).symm ((enc s p q) (⟨J,h⟩,m))).1.val _ = _
    simp
  · simp [ProjectiveMaximal.component,h,pure J m h]

theorem dbar_pure {u : Field s q} (h : ∀ z J m, J.card≠p → u z J m = 0)
    (z J m) (ne : Finset.card J ≠ p+1) : ExteriorDolbeault.dbar u z J m = 0 := by
  rw [dbar_component]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i∈J
  · have he : (J.erase i).card ≠ p := by
      have := Finset.card_erase_add_one hi; omega
    have eq : (fun z => u z (J.erase i) m) = 0 := funext (fun z => h z _ m he)
    rw [eq]
    change incidence i J * ((2:ℂ)⁻¹*(fderiv ℝ (fun _ : Z s => (0:ℂ)) z _ +
      Complex.I*fderiv ℝ (fun _ : Z s => (0:ℂ)) z _)) = 0
    simp
  · simp [incidence,hi]

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
variable (A : Gauge s q (EuclideanSpace ℂ (Cols s q p)) F)
    (B : Gauge s q (EuclideanSpace ℂ (Cols s q (p+1))) F')

theorem dense (hA : Continuous A.encode) (hB : Continuous B.encode)
    (ca : A.coord = ProjectiveMaximal.component p) (cb : B.coord = ProjectiveMaximal.component (p+1)) :
    Dense ((maximal A B).domain : Set (WeakGaugeGraph.Space A)) := by
  classical
  apply GaugeDensity.dense_of_scalar_tests A.encode hA
  intro v g hg hc h
  let u := fun z : Z s => (g z:ℂ) • v
  let raw : Field s q := fun z J m => ProjectiveMaximal.component p J m (u z)
  have sm (J m) : ChartGreen.Smooth (fun z => raw z J m) := by
    simp only [raw,u,map_smul,smul_eq_mul]
    exact (Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const
  have supp (J m) : tsupport (fun z => raw z J m) ⊆ tsupport g :=
    closure_mono (show Function.support (fun z => raw z J m) ⊆ Function.support g from
      fun z hz he => hz (by simp [raw,u,he]))
  have pure (z J m) (hne : Finset.card J ≠ p) : raw z J m = 0 := by simp [raw,ProjectiveMaximal.component,hne]
  let der := ExteriorDolbeault.dbar raw
  let w := fun z => pack (p+1) (der z)
  have cont (J m) : Continuous (fun z => der z J m) := by
    simp only [der,dbar_component]; apply continuous_finset_sum
    intro i _; exact continuous_const.mul (w_smooth (sm _ _) true i).continuous
  have hcont : Continuous w := by
    apply (EuclideanSpace.equiv _ ℂ).symm.continuous.comp
    exact continuous_pi fun i => cont _ _
  have cder : HasCompactSupport w := by
    apply hc.mono'
    intro z hz
    by_contra out
    apply hz
    ext i
    change der z _ _ = 0
    rw [show der = ExteriorDolbeault.dbar raw from rfl,dbar_component]
    apply Finset.sum_eq_zero
    intro j _
    rw [w_off (f := _) (i := j) (fun h => out (supp _ _ h)),mul_zero]
  let hw := GaugeDensity.mem_encode B.encode hB w hcont cder
  let y := HilbertGauge.ofFunction volume B.encode w hw
  let x := HilbertGauge.ofFunction volume A.encode u h
  have ex : WeakGaugeGraph.read A x =ᵐ[volume] raw := by
    filter_upwards [HilbertGauge.decode_ofFunction volume A.encode A.inverse A.left u h] with z hz
    funext J m; unfold WeakGaugeGraph.read; simp only [x] at *; rw [hz,ca]
  have ey : WeakGaugeGraph.read B y =ᵐ[volume] der := by
    filter_upwards [HilbertGauge.decode_ofFunction volume B.encode B.inverse B.left w hw] with z hz
    funext J m; unfold WeakGaugeGraph.read; simp only [y] at *; rw [hz,cb]
    exact unpack _ (dbar_pure pure z) _ _
  have rel : (x,y) ∈ (maximal A B).graph := by
    rw [maximal_graph]
    exact congr_ae isOpen_univ (of_smooth sm univ) (ex.symm.mono fun _ e _ => e) (ey.symm.mono fun _ e _ => e)
  exact LinearPMap.mem_domain_of_mem_graph rel

theorem projective_dense {t : ℕ} (p k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) : Dense ((ProjectiveMaximal.dbar p k hr hF).domain :
      Set (WeakGaugeGraph.Space (actual p k hr hF))) :=
  dense (actual p k hr hF) (actual (p+1) k hr hF) (continuous_lin.comp (continuous_gauge ..))
    (continuous_lin.comp (continuous_gauge ..)) rfl rfl

#print axioms projective_dense
end ADMath.AffineMaximalDensity
