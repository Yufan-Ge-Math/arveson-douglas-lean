import ADMath.ProjectiveChordal

/-! The fixed-resolution estimate on nested genuine metric balls in CP.
Its coordinate domains are exact preimages, not auxiliary coordinate cubes. -/
noncomputable section
open Set Metric MvPolynomial
open scoped ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.ChordalDivision
open ProjectiveMeasure ProjectiveInvariance ProjectiveChordal MovingTensorNorm
open EuclideanDivision WienerBallDivision WienerHolomorphic FixedResolutionLift
open ResolutionFamily ResolutionEmbedding UnitaryResolution ProjectiveAtlas
variable {s D : ℕ} {H : ℕ → ℕ}

def domain (U : Unitary s) (r t : ℝ) := {z : Chart s | chart U (r • z) ∈ ball (center U) (t*r)}

theorem norm_scaled (z : Chart s) {r : ℝ} (hr : 0<r) :
    ‖TensorMetric.hilb (r • z)‖ = r * euclidean z := by
  change ‖r • TensorMetric.hilb z‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,MovingFrame.hilb_norm]

theorem eball_in_domain (U : Unitary s) {r : ℝ} (hr : 0<r) (b : ℝ) :
    eball s (b/2) ⊆ domain U r b := by
  intro z hz
  change euclidean z < b/2 at hz
  change dist (chart U (r • z)) (center U) < b*r
  have d := chart_dist_sq U (r • z)
  have near := chart_to_ball U (show ‖TensorMetric.hilb (r • z)‖ < r*(b/2) by
    rw [norm_scaled _ hr]; exact mul_lt_mul_of_pos_left hz hr)
  exact (show dist (chart U (r • z)) (center U) < 2*(r*(b/2)) from near).trans_eq (by ring)

theorem chart_injective (U : Unitary s) : Function.Injective (chart U) := by
  intro z w eq
  have h := congrArg (rotateBase U.symm) eq
  change rotateBase U.symm (rotateBase U (affine z)) = rotateBase U.symm (rotateBase U (affine w)) at h
  have inv (u : Base s) : rotateBase U.symm (rotateBase U u)=u := inverse_rotate U.symm _
  rw [inv,inv] at h
  simpa only [coords_affine] using congrArg HopfCoordinates.coords h

theorem domain_in_eball (U : Unitary s) {r a : ℝ} (hr : 0<r) (har : a*r≤1) :
    domain U r a ⊆ eball s a := by
  intro z hz
  obtain ⟨w,hw,eq⟩ := ball_to_chart U har hz
  rw [chart_injective U eq,norm_scaled _ hr,mul_comm a r] at hw
  exact (mul_lt_mul_left hr).mp hw

theorem image_scaled_domain (U : Unitary s) {r a : ℝ} (hr : 0<r) (har : a*r≤1) :
    (fun z => chart U (r • z)) '' domain U r a = ball (center U) (a*r) := by
  ext x; constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz
  · intro hx
    obtain ⟨w,_,hw⟩ := ball_to_chart U har hx
    have eq : chart U (r • (r⁻¹ • w))=x := by rwa [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    exact ⟨r⁻¹ • w,show chart U (r • (r⁻¹ • w)) ∈ ball _ _ from eq ▸ hx,eq⟩

def CompatibleOn {ranks : ℕ → ℕ} (A : (j : ℕ) → Fin (ranks j) → Fin (ranks (j+1)) → Poly s)
    (O : Set (Chart s)) : (j : ℕ) → (Chart s → Vec (ranks j)) → Prop
  | 0,g => ∃ v : Chart s → Vec (ranks 1), DifferentiableOn ℂ v O ∧ ∀ z∈O, action (A 0) z (v z)=g z
  | j+1,g => ∀ z∈O, action (A j) z (g z)=0

theorem compatible_eball {ranks : ℕ → ℕ}
    (A : (j : ℕ) → Fin (ranks j) → Fin (ranks (j+1)) → Poly s)
    {O : Set (Chart s)} {b : ℝ} (inc : eball s b ⊆ O) {j : ℕ} {g : Chart s → Vec (ranks j)}
    (h : CompatibleOn A O j g) : EuclideanDivision.Compatible A b j g := by
  cases j with
  | zero =>
    obtain ⟨v,hv,he⟩ := h
    exact ⟨v,hv.mono inc,fun z hz => he z (inc hz)⟩
  | succ j => exact fun z hz => h z (inc hz)

def Local (U : Unitary s) (B : Matrices (s+1) D H) (r : ℝ) (n : ℕ) (b a K : ℝ) :=
  ∀ j ≤ s+1, ∀ (g : Chart s → Vec (sizes (s+1) D H j)) (M : ℝ), 0≤M →
    DifferentiableOn ℂ g (domain U r b) → CompatibleOn (chartMatrix U r B) (domain U r b) j g →
    (∀ z ∈ domain U r b, valueSq U B r n j (g z) z ≤ M^2) →
    ∃ u : Chart s → Vec (sizes (s+1) D H (j+1)), DifferentiableOn ℂ u (domain U r a) ∧
      (∀ z ∈ domain U r a, action (chartMatrix U r B j) z (u z) = g z) ∧
      ∀ z ∈ domain U r a, valueSq U B r n (j+1) (u z) z ≤ K*M^2

/-- The outer and inner domains are the full chordal balls when br≤1 and
ar≤1. The quantitative lifting bound and the prescribed resolution both
apply simultaneously at every center and stage. -/
theorem fixed_on_balls_at (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) :
    ∀ {b R : ℝ}, 0<b → 0<R →
      ∃ a K : ℝ, 0<a ∧ a<b ∧ 0≤K ∧ ∃ charts : Base s → Unitary s,
        (∀ x, center (charts x) = x) ∧
        ∀ I : Ideal (Poly (s+1)), GradedIdeal I → (∀ k, IdealLimits.hilbertValue I k = H k) →
        ∀ B : Matrices (s+1) (FixedResolutionLift.selection m H bound) H, Resolves I (FixedResolutionLift.selection m H bound) _ B →
        ∀ n : ℕ, (FixedResolutionLift.selection m H bound)+s+1≤n → 0<n → R/Real.sqrt n≤1 →
        ∀ x, Local (charts x) B (R/Real.sqrt n) n b a K := by
  let D := FixedResolutionLift.selection m H bound
  intro b R hb hR
  obtain ⟨a,K,ha,hab,hK,charts,centers,lifts⟩ := uniform_fixed_resolution_at m H bound (show 0<b/2 by positivity) hR
  let a' := min a 1
  have apos : 0<a' := lt_min ha zero_lt_one
  refine ⟨a',K,apos,(min_le_left ..).trans_lt (hab.trans (by linarith)),hK,charts,centers,?_⟩
  intro I hI hilb B hB n hlarge hn hr1 x j hj g M hM hd hc hg
  let U := charts x
  let r := R/Real.sqrt n
  have hr : 0<r := div_pos hR (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  have inp := eball_in_domain U hr b
  have out : domain U r a' ⊆ eball s a := by
    have core := domain_in_eball U hr (mul_le_one₀ (min_le_right a 1) hr.le hr1)
    exact fun z hz => (show euclidean z<a' from core hz).trans_le (min_le_left ..)
  obtain ⟨u,hu,e,sz⟩ := lifts I hI hilb B hB n hlarge hn hr1 x j hj g M hM (hd.mono inp)
    (compatible_eball _ inp hc) (fun z hz => hg z (inp hz))
  exact ⟨u,hu.mono out,fun z hz => e z (out hz),fun z hz => sz z (out hz)⟩

theorem fixed_on_balls (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ {b R : ℝ}, 0<b → 0<R →
      ∃ a K : ℝ, 0<a ∧ a<b ∧ 0≤K ∧ ∃ charts : Base s → Unitary s,
        (∀ x, center (charts x) = x) ∧
        ∀ I : Ideal (Poly (s+1)), GradedIdeal I → (∀ k, IdealLimits.hilbertValue I k = H k) →
        ∀ B : Matrices (s+1) D H, Resolves I D _ B →
        ∀ n : ℕ, D+s+1≤n → 0<n → R/Real.sqrt n≤1 →
        ∀ x, Local (charts x) B (R/Real.sqrt n) n b a K :=
  ⟨FixedResolutionLift.selection m H bound, FixedResolutionLift.selection_positive m H bound,
    fixed_on_balls_at m H bound⟩

#print axioms fixed_on_balls
#print axioms image_scaled_domain
end ADMath.ChordalDivision
