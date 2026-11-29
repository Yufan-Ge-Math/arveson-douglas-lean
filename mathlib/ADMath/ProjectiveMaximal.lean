import ADMath.ProjectiveHilbertGauge
import ADMath.WeakGaugeGraph

/-! Actual affine maximal operators on forms in the weighted projective
Hilbert norm. No assertion about extension of their graphs across the
hyperplane at infinity is built into these single-chart operators. -/
noncomputable section
open MeasureTheory Set
namespace ADMath.ProjectiveMaximal
open WeakGaugeGraph ProjectiveCurvature ProjectiveHilbertGauge ChartGreen ProjectiveFormGreen
variable {s t q : ℕ}

def component (p : ℕ) (J : KahlerForm.Face s) (m : Fin q) :
    EuclideanSpace ℂ (Cols s q p) →L[ℂ] ℂ :=
  if h : J.card=p then EuclideanSpace.proj (enc s p q (⟨J,h⟩,m)) else 0

def actual (p k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F) :
    Gauge s q (EuclideanSpace ℂ (Cols s q p)) (EuclideanSpace ℂ (Rows s t p)) where
  encode z := lin (gauge p k r F z)
  inverse z := lin (decoder p k r F z)
  continuous_inverse := continuous_lin.comp (continuous_decoder p k hr hF)
  left := reconstruct p k hr hF
  coord := component p
  separates := by
    intro a b eqn
    ext j
    obtain ⟨⟨J,m⟩,rfl⟩ := (enc s p q).surjective j
    simpa only [component,dif_pos J.property] using eqn J.val m

def dbar (p k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F) :=
  maximal (actual p k hr hF) (actual (p+1) k hr hF)

theorem closed (p k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F) :
    IsClosed ((dbar p k hr hF).graph : Set (WeakGaugeGraph.Space (actual p k hr hF) ×
      WeakGaugeGraph.Space (actual (p+1) k hr hF))) := closed_maximal ..

theorem square (p k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    {a b} (h : (a,b) ∈ (dbar p k hr hF).graph) : (b,0) ∈ (dbar (p+1) k hr hF).graph :=
  WeakGaugeGraph.complex _ _ _ h

theorem closed_bottom (k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    {u} (h : (u,0) ∈ (dbar 0 k hr hF).graph) (m : Fin q) :
    WeakDolbeault.Closed (fun z => read (actual 0 k hr hF) u z ∅ m) := by
  change (_,_) ∈ (maximal _ _).graph at h
  rw [maximal_graph] at h
  have hz := read_zero (actual 1 k hr hF)
  have dist : WeakExteriorDolbeault.HasWeakOn univ (read (actual 0 k hr hF) u) 0 :=
    WeakExteriorDolbeault.congr_ae isOpen_univ h (.of_forall fun _ _ => rfl)
      (hz.mono fun _ hh _ => hh)
  apply WeakDolbeault.closed_iff.mpr
  exact ⟨locallyIntegrableOn_univ.mp (dist.source _ _),fun i => WeakExteriorDolbeault.scalar_component dist i m⟩

#print axioms closed
#print axioms closed_bottom
end ADMath.ProjectiveMaximal
