import ADMath.ProjectiveCochainSections
import ADMath.ChordalDivision

/-! Extension from one unitary chart as a section recorded on chosen
unit representatives, and holomorphy of its coefficients in every chart. -/
noncomputable section
open Set Metric
open scoped ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayLocalFrames
open ProjectiveMeasure ProjectiveInvariance ProjectiveAtlas ProjectiveCochainSections
open ProjectiveCurvature ProjectiveChordal MovingTensorNorm WienerBallDivision
variable {s q : ℕ}

def inverseChart (U : Unitary s) (x : Base s) := HopfCoordinates.coords (rotateBase U.symm x)

theorem inverse_point (U : Unitary s) (z : Z s) : inverseChart U (point U z)=z := by
  change HopfCoordinates.coords (rotateBase U.symm (rotateBase U (affine z))) = z
  rw [show rotateBase U.symm (rotateBase U (affine z))=affine z from inverse_rotate U.symm _,coords_affine]

theorem point_inverse {U : Unitary s} {x : Base s} (hx : x∈Set.range (point U)) :
    point U (inverseChart U x)=x := by
  obtain ⟨z,rfl⟩ := hx
  rw [inverse_point]

theorem overlap_of_point {U V : Unitary s} {z : Z s} (h : point U z ∈ Set.range (point V)) :
    z∈overlapSet U V := by
  obtain ⟨w,hw⟩ := h
  apply (transition_domain (U.trans V.symm) z).mp
  have e : rotateBase V.symm (point V w)=rotateBase V.symm (point U z) := congrArg _ hw
  change rotateBase V.symm (rotateBase V (affine w)) = point (U.trans V.symm) z at e
  rw [show rotateBase V.symm (rotateBase V (affine w))=affine w from inverse_rotate V.symm _] at e
  change point (U.trans V.symm) z ∈ HopfCoordinates.domain s
  rw [←e]; exact affine_mem w

/-- Values outside the chart are irrelevant to local germs. -/
def fromChart (k : Fin q → ℕ) (U : Unitary s) (g : Z s → Vec q) (x : Base s) :=
  (frame k U (inverseChart U x)).symm (g (inverseChart U x))

theorem fromChart_localize (k : Fin q → ℕ) (U : Unitary s) (g : Z s → Vec q) :
    localize k U (fromChart k U g) = g := by
  funext z
  simp only [localize,fromChart,inverse_point,LinearEquiv.apply_symm_apply]

def Hol (k : Fin q → ℕ) (S : Set (Base s)) (f : Base s → Vec q) : Prop :=
  ∀ U : Unitary s, DifferentiableOn ℂ (localize k U f) ((point U) ⁻¹' S)

theorem hol_of_one (k : Fin q → ℕ) {S : Set (Base s)} {f : Base s → Vec q} (V : Unitary s)
    (sub : S ⊆ Set.range (point V)) (h : DifferentiableOn ℂ (localize k V f) ((point V) ⁻¹' S)) :
    Hol k S f := by
  intro U
  let O := (point U) ⁻¹' S
  have overlap (z) (hz : z∈O) : z∈overlapSet U V := overlap_of_point (sub hz)
  have tr : DifferentiableOn ℂ (transitionMap U V) O := fun z hz =>
    (transition_hol U V (overlap z hz)).differentiableWithinAt
  have maps : Set.MapsTo (transitionMap U V) O ((point V) ⁻¹' S) := by
    intro z hz
    change point V (transitionMap U V z) ∈ S
    rw [same_point U V (overlap z hz)]; exact hz
  have hh := h.comp tr maps
  have di : DifferentiableOn ℂ (fun z => diag k (numerator (U.trans V.symm) 0 z)
      (localize k V f (transitionMap U V z))) O := by
    apply differentiableOn_pi.mpr
    intro i
    exact ((differentiable_numerator _ _).pow _).differentiableOn.mul
      (differentiableOn_pi.mp hh i)
  exact di.congr (fun z hz => (frame_change k U V (overlap z hz) f).symm)

theorem scale_diff (r : ℝ) : Differentiable ℂ (fun z : Z s => r • z) := by
  change Differentiable ℂ (fun z : Z s => ((r:ℂ) • z))
  exact (differentiable_const (r:ℂ)).smul differentiable_id

def fromScaled (k : Fin q → ℕ) (U : Unitary s) (r : ℝ) (g : Z s → Vec q) :=
  fromChart k U (fun z => g (r⁻¹ • z))

theorem localized_scaled (k : Fin q → ℕ) (U : Unitary s) {r : ℝ} (hr : 0<r) (g : Z s → Vec q)
    (z : Z s) :
    localize k U (fromScaled k U r g) (r • z) = g z := by
  rw [fromScaled,fromChart_localize,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

theorem hol_fromScaled (k : Fin q → ℕ) (U : Unitary s) {r a : ℝ} (hr : 0<r) (ha : a*r≤1)
    (g : Z s → Vec q) (h : DifferentiableOn ℂ g (ChordalDivision.domain U r a)) :
    Hol k (ball (ProjectiveChordal.center U) (a*r)) (fromScaled k U r g) := by
  apply hol_of_one k U
  · intro y hy
    obtain ⟨z,_,eq⟩ := ball_to_chart U ha hy
    exact ⟨z,eq⟩
  rw [fromScaled,fromChart_localize]
  apply h.comp (scale_diff r⁻¹).differentiableOn
  intro z hz
  change point U (r • (r⁻¹ • z)) ∈ ball _ _
  rwa [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

theorem hol_scaled {k : Fin q → ℕ} {U : Unitary s} {r t : ℝ}
    {f : Base s → Vec q} (h : Hol k (ball (ProjectiveChordal.center U) (t*r)) f) :
    DifferentiableOn ℂ (fun z => localize k U f (r • z)) (ChordalDivision.domain U r t) :=
  (h U).comp (scale_diff r).differentiableOn (fun _ hz => hz)

#print axioms hol_fromScaled
end ADMath.RayLocalFrames
