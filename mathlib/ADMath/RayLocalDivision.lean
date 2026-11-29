import ADMath.RayResolution
import ADMath.SeveralVariableAnalytic

/-! Uniform local division for fields on projective rays, in the physical
fiber norms, with holomorphy in all unitary frames. -/
noncomputable section
open Set Metric
open scoped ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayResolution.Model
open SphereMoments ProjectiveMeasure ProjectiveInvariance ProjectiveChordal ProjectiveCurvature
open ProjectiveCochainSections UnitaryResolution ChordalDivision RayLocalFrames
open WienerBallDivision ShrinkingCochains
variable {s : ℕ} (M : Model s)

def coordSection {j : ℕ} (U : Unitary s) (g : Section M.Fiber j) (z : Z s) :=
  localize (M.twist j) U (fun y => M.underlying (g y)) (M.r • z)

def sectionOf (j : ℕ) (U : Unitary s) (u : Z s → Vec (M.rank j)) : Section M.Fiber j :=
  fun y => M.pack (fromScaled (M.twist j) U M.r u y)

theorem coord_sectionOf (j : ℕ) (U : Unitary s) (u : Z s → Vec (M.rank j)) (z : Z s) :
    M.coordSection U (M.sectionOf j U u) z = u z :=
  localized_scaled _ U M.positive u z

theorem coord_delta {j : ℕ} (hj : j≤s+1) (U : Unitary s) (g : Section M.Fiber (j+1)) (z : Z s) :
    M.coordSection U (fun y => M.delta j y (g y)) z =
      action (chartMatrix U M.r M.B j) z (M.coordSection U g z) :=
  M.framed_delta U j hj z _

theorem coord_agree {j : ℕ} {g h : Section M.Fiber j} {U : Unitary s} {z : Z s}
    (e : M.coordSection U g z=M.coordSection U h z) : g (point U (M.r • z))=h (point U (M.r • z)) :=
  (frame (M.twist j) U (M.r • z)).injective e

theorem analytic_section {O : Set (Base s)} {j : ℕ} (ho : IsOpen O) {g : Section M.Fiber j}
    (h : M.holOps.hol j O g) (U : Unitary s) :
    AnalyticOnNhd ℂ (localize (M.twist j) U (fun y => M.underlying (g y))) ((point U) ⁻¹' O) :=
  SeveralVariableAnalytic.vector (ho.preimage (continuous_point U)) (h U)

def Compatible (S : Set (Base s)) : (j : ℕ) → Section M.Fiber j → Prop
  | 0,g => ∃ v : Section M.Fiber 1, M.holOps.hol 1 S v ∧ ∀ y∈S, M.delta 0 y (v y) = g y
  | j+1,g => ∀ y∈S, M.delta j y (g y)=0

theorem local_compat {U : Unitary s} {b : ℝ} {j : ℕ} (hj : j≤s+1) {g : Section M.Fiber j}
    (h : M.Compatible (ball (ProjectiveChordal.center U) (b*M.r)) j g) :
    CompatibleOn (chartMatrix U M.r M.B) (ChordalDivision.domain U M.r b) j (M.coordSection U g) := by
  cases j with
  | zero =>
    obtain ⟨v,hv,e⟩ := h
    refine ⟨M.coordSection U v,hol_scaled hv,?_⟩
    intro z hz
    rw [←M.coord_delta (Nat.zero_le _) U v z]
    exact congrArg (frame (M.twist 0) U (M.r • z)) (e _ hz)
  | succ j =>
    intro z hz
    rw [←M.coord_delta (by omega : j≤s+1) U g z]
    have e := h (point U (M.r • z)) hz
    change frame (M.twist j) U (M.r • z) (M.underlying (M.delta j _ (g _))) = 0
    rw [e]
    exact map_zero _

theorem ray_lift {U : Unitary s} {a b K : ℝ} (har : a*M.r≤1) (hK : 0≤K)
    (loc : Local U M.B M.r M.n b a K) {j : ℕ} (hj : j≤s+1) (g : Section M.Fiber j) {A : ℝ}
    (hA : 0≤A) (hg : M.holOps.hol j (ball (ProjectiveChordal.center U) (b*M.r)) g)
    (comp : M.Compatible (ball (ProjectiveChordal.center U) (b*M.r)) j g)
    (sz : ∀ y∈ball (ProjectiveChordal.center U) (b*M.r), ‖g y‖ ≤ A) :
    ∃ v : Section M.Fiber (j+1), M.holOps.hol (j+1) (ball (ProjectiveChordal.center U) (a*M.r)) v ∧
      ∀ y∈ball (ProjectiveChordal.center U) (a*M.r), M.delta j y (v y)=g y ∧ ‖v y‖≤Real.sqrt K*A := by
  obtain ⟨u,hu,he,hM⟩ := loc j hj (M.coordSection U g) A hA (hol_scaled hg)
    (M.local_compat hj comp) (fun z hz => (M.value_localize j (by omega) U g z).trans_le
      ((sq_le_sq₀ (norm_nonneg _) hA).mpr (sz _ hz)))
  let v := M.sectionOf (j+1) U u
  refine ⟨v,hol_fromScaled _ U M.positive har u hu,?_⟩
  intro y hy
  rw [←image_scaled_domain U M.positive har] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  constructor
  · apply M.coord_agree (g:=fun y => M.delta j y (v y)) (h:=g)
    rw [M.coord_delta hj U v z,M.coord_sectionOf]
    exact he z hz
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hA)).mp
    rw [mul_pow,Real.sq_sqrt hK,←M.value_localize (j+1) (by omega) U v z]
    change valueSq U M.B M.r M.n (j+1) (M.coordSection U v z) z ≤ _
    rw [M.coord_sectionOf]
    exact hM z hz

#print axioms ray_lift
end ADMath.RayResolution.Model
