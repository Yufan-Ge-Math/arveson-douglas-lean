import ADMath.WienerPerturbation
import ADMath.WienerUniqueness
import ADMath.CauchyReconstruction
import ADMath.LocalFamily

/-! Passing from common coefficient-space splittings to bounded holomorphic lifts. -/
noncomputable section
open Metric Set Filter Topology
namespace ADMath.WienerBallDivision
open WienerCones WienerFormal WienerHolomorphic WienerPerturbation

variable {s r c : ℕ} {ranks : ℕ → ℕ}
private abbrev box (R : Fin s → ℝ) : Set (Chart s) := {z | ∀ i, ‖z i‖ ≤ R i}
abbrev Vec (r : ℕ) := Fin r → ℂ

def action (B : Fin r → Fin c → Poly s) (z : Chart s) (v : Vec c) : Vec r :=
  fun i => ∑ j, polynomialValue (fun k => encode (B · k)) j i z * v j

theorem evaluates_matrix {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin c → ℝ}
    (hρ : ∀ i, 0 < ρ i) (hκ : ∀ j, 0 < κ j) (hτ : ∀ j, 0 < τ j)
    (B : Fin r → Fin c → Poly s) (u : WienerCones.One (Index s c)) {z : Chart s}
    (hz : z ∈ openPolydisc ρ) :
    evaluate ρ κ (matrixMap hρ hκ hτ B u) z = action B z (evaluate ρ τ u z) := by
  funext i
  exact evaluate_polynomialMap hρ hκ hτ _ u z (le_of_lt (show ‖WienerHolomorphic.normalize ρ z‖ < 1 from hz)) i

theorem box_compact (R : Fin s → ℝ) : IsCompact (box R) := by
  have K := isCompact_univ_pi (fun j : Fin s => isCompact_closedBall (0 : ℂ) (R j))
  convert K using 1
  ext z
  simp [box, Set.mem_univ_pi, Metric.mem_closedBall,dist_zero_right]

theorem box_in_ball {b : ℝ} (hb : 0 < b) {ρ : Fin s → ℝ} (small : ∀ l, ρ l < b/4) :
    box (fun l => 2*ρ l) ⊆ ball (0:Chart s) b := by
  intro z hz
  rw [mem_ball,dist_zero_right,pi_norm_lt_iff hb]
  intro l
  have h : ‖z l‖ ≤ 2*ρ l := hz l
  linarith [small l]

theorem open_in_box {ρ : Fin s → ℝ} (hρ : ∀ j, 0 < ρ j) {z : Chart s}
    (hz : z ∈ openPolydisc ρ) : z ∈ box (fun i => 2*ρ i) := by
  intro j
  have h := (pi_norm_lt_iff one_pos).1 (show ‖WienerHolomorphic.normalize ρ z‖ < 1 from hz) j
  simp only [WienerHolomorphic.normalize, norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hρ j)] at h
  change ‖z j‖ ≤ 2*ρ j
  linarith [(div_lt_one (hρ j)).mp h, hρ j]

theorem contains_ball {ρ : Fin s → ℝ} (hρ : ∀ j, 0 < ρ j) {b : ℝ} (hb : 0 < b) :
    ∃ a : ℝ, 0 < a ∧ a < b ∧ ball (0:Chart s) a ⊆ openPolydisc ρ := by
  classical
  let F := insert (b/2) (Finset.univ.image ρ)
  let a := F.min' (Finset.insert_nonempty ..)
  have ha : 0 < a := by
    have ha' := F.min'_mem (Finset.insert_nonempty ..)
    rcases Finset.mem_insert.mp ha' with H|H
    · change 0 < F.min' _; rw [H]; positivity
    · obtain ⟨i,_,he⟩ := Finset.mem_image.mp H
      exact (hρ i).trans_le he.le
  refine ⟨a,ha,lt_of_le_of_lt (F.min'_le _ (Finset.mem_insert_self ..)) (by linarith),?_⟩
  intro z hz
  have hnorm : ‖z‖ < a := by simpa only [mem_ball,dist_zero_right] using hz
  apply (pi_norm_lt_iff one_pos).2
  intro i
  have hi := (norm_le_pi_norm z i).trans_lt hnorm
  have hmin : a ≤ ρ i := F.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  simp only [WienerHolomorphic.normalize, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ i)]
  exact (div_lt_one (hρ i)).2 (hi.trans_le hmin)

/-- For the bottom differential a holomorphic input lift may have arbitrarily
large norm. For the subsequent differentials the data need only be cycles. -/
def Compatible (B : (j : ℕ) → Fin (ranks j) → Fin (ranks (j+1)) → Poly s)
    (b : ℝ) : (j : ℕ) → (Chart s → Vec (ranks j)) → Prop
  | 0,g => ∃ v : Chart s → Vec (ranks 1), DifferentiableOn ℂ v (ball 0 b) ∧
           ∀ z ∈ ball 0 b, action (B 0) z (v z) = g z
  | j+1,g => ∀ z ∈ ball 0 b, action (B j) z (g z) = 0

def Uniform (B : (j : ℕ) → Fin (ranks j) → Fin (ranks (j+1)) → Poly s)
    (N : ℕ) (b a C : ℝ) : Prop :=
  ∀ j ≤ N, ∀ (g : Chart s → Vec (ranks j)) (M : ℝ), 0 ≤ M →
    DifferentiableOn ℂ g (ball 0 b) → (∀ z ∈ ball 0 b, ‖g z‖ ≤ M) → Compatible B b j g →
    ∃ u : Chart s → Vec (ranks (j+1)), DifferentiableOn ℂ u (ball 0 a) ∧
      (∀ z ∈ ball 0 a, action (B j) z (u z) = g z) ∧ (∀ z ∈ ball 0 a, ‖u z‖ ≤ C*M)

def Restriction (ρ : Fin s → ℝ) (κ : Fin r → ℝ) : Prop :=
  ∀ (f : Chart s → Vec r) (M : ℝ), DifferentiableOn ℂ f (box (fun i => 2*ρ i)) →
    (∀ z ∈ box (fun i => 2*ρ i), ‖f z‖ ≤ M) →
    ∃ u : WienerCones.One (Index s r), (∀ z ∈ openPolydisc ρ, evaluate ρ κ u z = f z) ∧
      ‖u‖ ≤ (2^s * ∑ j, κ j)*M

variable {T : Type*} [TopologicalSpace T]

omit [TopologicalSpace T] in
theorem uniform_from_wiener {N : ℕ} {b : ℝ} (hb : 0 < b)
    (B : (j : ℕ) → T → Fin (ranks j) → Fin (ranks (j+1)) → Poly s)
    {ρ : Fin s → ℝ} {κ : (k : ℕ) → Fin k → ℝ}
    (hρ : ∀ i, 0 < ρ i) (hκ : ∀ k j, 0 < κ k j) (small : ∀ i, ρ i < b/4)
    (restricts : ∀ k, Restriction ρ (κ k)) {C : ℝ} (hC : 0 ≤ C) (t : T)
    (pairs : ∀ j < N, PairLifts
        (matrixMap hρ (hκ _) (hκ _) (B (j+1) t)) (matrixMap hρ (hκ _) (hκ _) (B j t)) C)
    (top : ∀ x, ‖x‖ ≤ C * ‖matrixMap hρ (hκ _) (hκ _) (B N t) x‖)
    {a : ℝ} (ball_in : ball (0:Chart s) a ⊆ openPolydisc ρ) :
    let K := fun j => (∑ i, (κ (ranks (j+1)) i)⁻¹) * C * (2^s * ∑ i, κ (ranks j) i)
    Uniform (fun j => B j t) N b a (∑ j ∈ Finset.range (N+1), K j) := by
  classical
  intro K j hj g M hM hg size compat
  let A := fun j => matrixMap hρ (hκ _) (hκ _) (B j t)
  have sub := box_in_ball hb small
  obtain ⟨v,hv,vnorm⟩ := restricts (ranks j) g M (hg.mono sub) (fun z hz => size z (sub hz))
  obtain ⟨w,hw,wnorm⟩ : ∃ w, A j w = v ∧ ‖w‖ ≤ C*‖v‖ := by
    cases j with
    | zero =>
      obtain ⟨f,hf,he⟩ := compat
      obtain ⟨L,hL⟩ := (box_compact (fun i => 2*ρ i)).exists_bound_of_continuousOn (hf.mono sub).continuousOn
      obtain ⟨x,hx,_⟩ := restricts _ f L (hf.mono sub) hL
      have eqx : A 0 x = v := by
        apply WienerUniqueness.evaluate_injective hρ (hκ _)
        intro z hz
        rw [evaluates_matrix hρ (hκ _) (hκ _) (B 0 t) x hz, hv z hz, hx z hz]
        exact he z (sub (open_in_box hρ hz))
      cases N with
      | zero => exact ⟨x,eqx,eqx ▸ top x⟩
      | succ n =>
        obtain ⟨w,hw,hn⟩ := (pairs 0 (Nat.zero_lt_succ n)).2 x
        exact ⟨w,hw.trans eqx,eqx ▸ hn⟩
    | succ j =>
      apply (pairs j (by omega)).1
      apply WienerUniqueness.evaluate_injective hρ (hκ _)
      intro z hz
      rw [evaluates_matrix hρ (hκ _) (hκ _) (B j t) v hz, hv z hz]
      have zer : evaluate ρ (κ (ranks j)) 0 z = 0 := by
        funext i
        rw [← evalCLM_apply _ _ _ (le_of_lt (show ‖WienerHolomorphic.normalize ρ z‖ < 1 from hz)), map_zero]
        rfl
      rw [zer]
      exact compat z (sub (open_in_box hρ hz))
  refine ⟨evaluate ρ (κ _) w,(evaluate_holomorphic _ _ _).mono ball_in,?_,?_⟩
  · intro z hz
    rw [← evaluates_matrix hρ (hκ _) (hκ _) (B j t) w (ball_in hz)]
    change evaluate ρ (κ _) (A j w) z = _
    rw [hw,hv z (ball_in hz)]
  · intro z hz
    have hpos (k : ℕ) : 0 ≤ ∑ i, (κ (ranks (k+1)) i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.mpr (hκ _ i)).le
    have positiveK (k : ℕ) : 0 ≤ K k :=
      mul_nonneg (mul_nonneg (hpos k) hC)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (hκ _ i).le))
    have H := eval_norm_bound (hκ _) w (le_of_lt (show ‖WienerHolomorphic.normalize ρ z‖ < 1 from ball_in hz))
    apply H.trans
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (wnorm.trans (mul_le_mul_of_nonneg_left vnorm hC)) (hpos j)
      _ = K j*M := by dsimp [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => positiveK i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) hM

#print axioms uniform_from_wiener
theorem uniform_mono {N : ℕ} {b a a' C C' : ℝ}
    {B : (j : ℕ) → Fin (ranks j) → Fin (ranks (j+1)) → Poly s}
    (H : Uniform B N b a C) (ha : a' ≤ a) (hc : C ≤ C') : Uniform B N b a' C' := by
  intro j hj g M hM hg size compat
  obtain ⟨u,hu,e,n⟩ := H j hj g M hM hg size compat
  have sub : ball (0:Chart s) a' ⊆ ball 0 a := ball_subset_ball ha
  exact ⟨u,hu.mono sub,fun z hz => e z (sub hz),fun z hz =>
    (n z (sub hz)).trans (mul_le_mul_of_nonneg_right hc hM)⟩

theorem compact_family_division_of_restriction [CompactSpace T] (N : ℕ) (ranks : ℕ → ℕ)
    (B : (j : ℕ) → T → Fin (ranks j) → Fin (ranks (j+1)) → Poly s)
    (D : ℕ → ℕ)
    (deg : ∀ j ≤ N, ∀ t i k, (B j t i k).totalDegree ≤ D j)
    (cont : ∀ j ≤ N, ∀ i k a, Continuous (fun t => MvPolynomial.coeff a (B j t i k)))
    (ex : ∀ t j, j < N → LinearMap.range (formalAction (B (j+1) t)) = LinearMap.ker (formalAction (B j t)))
    (top : ∀ t, Function.Injective (formalAction (B N t)))
    (res : ∀ (ρ : Fin s → ℝ) (k : ℕ) (κ : Fin k → ℝ), (∀ i, 0 < ρ i) → (∀ i, 0 < κ i) → Restriction ρ κ)
    (b : ℝ) (hb : 0 < b) :
    ∃ a C : ℝ, 0 < a ∧ a < b ∧ 0 ≤ C ∧ ∀ t, Uniform (fun j => B j t) N b a C := by
  classical
  have per (t₀ : T) : ∃ a C : ℝ, 0 < a ∧ a < b ∧ 0 ≤ C ∧
      ∃ U : Set T, IsOpen U ∧ t₀ ∈ U ∧ ∀ t ∈ U, Uniform (fun j => B j t) N b a C := by
    obtain ⟨ρ,κ,hρ,hκ,C,small,hC,localBound⟩ := family_wiener_lifts N ranks B t₀ D deg cont ex (top t₀)
      (show 0 < b/4 by positivity)
    obtain ⟨a,ha,hab,ball_in⟩ := contains_ball hρ hb
    obtain ⟨U,sub,Uo,tU⟩ := mem_nhds_iff.mp localBound
    let K := fun j => (∑ i, (κ (ranks (j+1)) i)⁻¹) * C * (2^s * ∑ i, κ (ranks j) i)
    have pos (j : ℕ) : 0 ≤ K j := mul_nonneg (mul_nonneg (Finset.sum_nonneg
      fun i _ => (inv_pos.mpr (hκ _ i)).le) hC) (mul_nonneg (by positivity) (Finset.sum_nonneg
      fun i _ => (hκ _ i).le))
    refine ⟨a,∑ i ∈ Finset.range (N+1), K i,ha,hab,Finset.sum_nonneg (fun j _ => pos j),U,Uo,tU,?_⟩
    intro t ht
    have H := sub ht
    exact uniform_from_wiener hb B hρ hκ small (fun k => res ρ k (κ k) hρ (hκ k))
      hC t H.1 H.2 ball_in
  choose a C ha hab hc U hU htU est using per
  obtain ⟨F,cover⟩ := isCompact_univ.elim_finite_subcover U hU (by
    intro t _; exact mem_iUnion.mpr ⟨t,htU t⟩)
  let radii := insert (b/2) (F.image a)
  let radius := radii.min' (Finset.insert_nonempty ..)
  have hr : 0 < radius := by
    have h := radii.min'_mem (Finset.insert_nonempty ..)
    rcases Finset.mem_insert.mp h with h|h
    · change 0 < radii.min' _; rw [h]; positivity
    · obtain ⟨t,_,e⟩ := Finset.mem_image.mp h
      exact (ha t).trans_le e.le
  refine ⟨radius, ∑ t ∈ F, C t, hr, lt_of_le_of_lt (radii.min'_le _ (Finset.mem_insert_self ..))
    (by linarith),Finset.sum_nonneg (fun t _ => hc t),?_⟩
  intro t
  obtain ⟨p,hp⟩ := mem_iUnion.mp (cover (mem_univ t))
  obtain ⟨pF,up⟩ := mem_iUnion.mp hp
  exact uniform_mono (est p t up) (radii.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ pF)))
    (Finset.single_le_sum (fun q _ => hc q) pF)

#print axioms compact_family_division_of_restriction
theorem value_eq_eval (B : Fin r → Fin c → Poly s) (i : Fin r) (j : Fin c) (z : Chart s) :
    polynomialValue (fun k => encode (B · k)) j i z = MvPolynomial.eval z (B i j) := by
  classical
  unfold polynomialValue
  rw [← Finset.sum_filter, MvPolynomial.eval_eq']
  apply Finset.sum_bij' (fun a _ => (expEquiv s).symm a.1) (fun a _ => (expEquiv s a,i))
  · intro a ha
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp ha
    apply MvPolynomial.mem_support_iff.mpr
    simpa [← h] using Finsupp.mem_support_iff.mp mem
  · intro a ha
    apply Finset.mem_filter.mpr
    refine ⟨Finsupp.mem_support_iff.mpr ?_, rfl⟩
    simpa only [encode_apply, Equiv.symm_apply_apply] using MvPolynomial.mem_support_iff.mp ha
  · intro a ha
    exact Prod.ext ((expEquiv s).apply_symm_apply _) (Finset.mem_filter.mp ha).2.symm
  · intro a _
    exact (expEquiv s).symm_apply_apply _
  · intro a ha
    obtain ⟨_,h⟩ := Finset.mem_filter.mp ha
    rw [encode_apply,h]
    rfl

theorem action_eq_eval (B : Fin r → Fin c → Poly s) (z : Chart s) (v : Vec c) (i : Fin r) :
    action B z v i = ∑ j, MvPolynomial.eval z (B i j) * v j := by
  simp only [action,value_eq_eval]

#print axioms action_eq_eval
/-- Uniform holomorphic division for a compact finite complex. Finite
coordinate spaces use their sup norm, so the balls here are polydiscs.
The common output radius and norm bound cover all parameters and stages. -/
theorem compact_family_division [CompactSpace T] (N : ℕ) (ranks : ℕ → ℕ)
    (B : (j : ℕ) → T → Fin (ranks j) → Fin (ranks (j+1)) → Poly s) (D : ℕ → ℕ)
    (deg : ∀ j ≤ N, ∀ t i k, (B j t i k).totalDegree ≤ D j)
    (cont : ∀ j ≤ N, ∀ i k a, Continuous (fun t => MvPolynomial.coeff a (B j t i k)))
    (ex : ∀ t j, j < N → LinearMap.range (formalAction (B (j+1) t)) = LinearMap.ker (formalAction (B j t)))
    (top : ∀ t, Function.Injective (formalAction (B N t)))
    (b : ℝ) (hb : 0 < b) :
    ∃ a C : ℝ, 0 < a ∧ a < b ∧ 0 ≤ C ∧ ∀ t, Uniform (fun j => B j t) N b a C := by
  apply compact_family_division_of_restriction N ranks B D deg cont ex top _ b hb
  intro ρ k κ hρ hκ f M hd bd
  exact CauchyReconstruction.exists_restriction ρ κ hρ hκ f hd
    (fun z hz => bd z (fun i => (hz i).le))

#print axioms compact_family_division
end ADMath.WienerBallDivision
