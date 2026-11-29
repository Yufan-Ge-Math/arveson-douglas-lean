import ADMath.WienerBallDivision

/-! Compact-family holomorphic division in Euclidean coordinate balls
and with the standard Hermitian norm on each coefficient space. -/
noncomputable section
open Set Metric
namespace ADMath.EuclideanDivision
open WienerCones WienerFormal WienerHolomorphic WienerBallDivision
variable {s : ℕ} {ranks : ℕ → ℕ}

/-- Exactly the Euclidean norm on the usual coordinate realization of ℂⁿ. -/
def euclidean {n : ℕ} (x : Fin n → ℂ) : ℝ := Real.sqrt (∑ i, ‖x i‖^2)

theorem sup_le_euclidean {n : ℕ} (x : Fin n → ℂ) : ‖x‖ ≤ euclidean x := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg ‖x j‖)).mpr
  exact Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖x j‖) (Finset.mem_univ i)

theorem euclidean_le_sup {n : ℕ} (x : Fin n → ℂ) : euclidean x ≤ (n+1:ℕ) * ‖x‖ := by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  calc
    ∑ i, ‖x i‖^2 ≤ ∑ _ : Fin n, ‖x‖^2 := Finset.sum_le_sum fun i _ =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm x i)
    _ = (n:ℝ) * ‖x‖^2 := by simp
    _ ≤ ((n:ℝ)+1)^2 * ‖x‖^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith [sq_nonneg (n:ℝ), show 0 ≤ (n:ℝ) by positivity]
    _ = _ := by push_cast; ring

def eball (n : ℕ) (b : ℝ) : Set (Fin n → ℂ) := {x | euclidean x < b}

theorem euclidean_ball_in_sup (n : ℕ) (a : ℝ) : eball n a ⊆ ball 0 a := by
  intro z hz
  rw [mem_ball,dist_zero_right]
  exact (sup_le_euclidean z).trans_lt hz

theorem sup_ball_in_euclidean (n : ℕ) (b : ℝ) :
    ball (0:Fin n → ℂ) (b/(n+1:ℕ)) ⊆ eball n b := by
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  change euclidean z < b
  apply (euclidean_le_sup z).trans_lt
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp hz

def Compatible (B : (j : ℕ) → Fin (ranks j) → Fin (ranks (j+1)) → Poly s)
    (b : ℝ) : (j : ℕ) → (Chart s → Vec (ranks j)) → Prop
  | 0,g => ∃ v : Chart s → Vec (ranks 1), DifferentiableOn ℂ v (eball s b) ∧
           ∀ z ∈ eball s b, action (B 0) z (v z) = g z
  | j+1,g => ∀ z ∈ eball s b, action (B j) z (g z) = 0

private theorem compatible_restrict {B : (j : ℕ) → Fin (ranks j) → Fin (ranks (j+1)) → Poly s}
    {b : ℝ} {j : ℕ} {g : Chart s → Vec (ranks j)} (h : Compatible B b j g) :
    WienerBallDivision.Compatible B (b/(s+1:ℕ)) j g := by
  cases j with
  | zero =>
    obtain ⟨v,hv,he⟩ := h
    exact ⟨v,hv.mono (sup_ball_in_euclidean s b),fun z hz => he z (sup_ball_in_euclidean s b hz)⟩
  | succ j => exact fun z hz => h z (sup_ball_in_euclidean s b hz)

def Uniform (B : (j : ℕ) → Fin (ranks j) → Fin (ranks (j+1)) → Poly s)
    (N : ℕ) (b a C : ℝ) : Prop :=
  ∀ j ≤ N, ∀ (g : Chart s → Vec (ranks j)) (M : ℝ), 0 ≤ M →
    DifferentiableOn ℂ g (eball s b) → (∀ z ∈ eball s b, euclidean (g z) ≤ M) →
    Compatible B b j g →
    ∃ u : Chart s → Vec (ranks (j+1)), DifferentiableOn ℂ u (eball s a) ∧
      (∀ z ∈ eball s a, action (B j) z (u z) = g z) ∧
      (∀ z ∈ eball s a, euclidean (u z) ≤ C*M)

/-- Uniform division on Euclidean balls, with one radius and one Hermitian
norm constant valid at every parameter and throughout the complex. -/
theorem compact_family_division {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (N : ℕ) (ranks : ℕ → ℕ) (B : (j : ℕ) → T → Fin (ranks j) → Fin (ranks (j+1)) → Poly s)
    (D : ℕ → ℕ) (deg : ∀ j ≤ N, ∀ t i k, (B j t i k).totalDegree ≤ D j)
    (cont : ∀ j ≤ N, ∀ i k a, Continuous (fun t => MvPolynomial.coeff a (B j t i k)))
    (ex : ∀ t j, j < N → LinearMap.range (formalAction (B (j+1) t)) = LinearMap.ker (formalAction (B j t)))
    (top : ∀ t, Function.Injective (formalAction (B N t))) (b : ℝ) (hb : 0 < b) :
    ∃ a C : ℝ, 0 < a ∧ a < b ∧ 0 ≤ C ∧ ∀ t, Uniform (fun j => B j t) N b a C := by
  let b' := b/(s+1:ℕ)
  have hb' : 0 < b' := by dsimp [b']; positivity
  have hbb : b' ≤ b := div_le_self hb.le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le s))
  obtain ⟨a,C,ha,hab,hC,H⟩ := WienerBallDivision.compact_family_division N ranks B D deg cont ex top b' hb'
  let K := ∑ j ∈ Finset.range (N+1), ((ranks (j+1)+1:ℕ):ℝ)
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => by positivity)
  refine ⟨a,K*C,ha,hab.trans_le hbb,mul_nonneg hK hC,?_⟩
  intro t j hj g M hM hg hgM hc
  have sub := sup_ball_in_euclidean s b
  obtain ⟨u,hu,he,huM⟩ := H t j hj g M hM (hg.mono sub)
    (fun z hz => (sup_le_euclidean (g z)).trans (hgM z (sub hz))) (compatible_restrict hc)
  have out := euclidean_ball_in_sup s a
  refine ⟨u,hu.mono out,fun z hz => he z (out hz),?_⟩
  intro z hz
  have rank_le : ((ranks (j+1)+1:ℕ):ℝ) ≤ K :=
    Finset.single_le_sum (fun i (_ : i ∈ Finset.range (N+1)) => show (0:ℝ) ≤ (ranks (i+1)+1:ℕ) by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  calc
    _ ≤ _ := euclidean_le_sup (u z)
    _ ≤ K * (C*M) := mul_le_mul rank_le (huM z (out hz)) (norm_nonneg _) hK
    _ = _ := by ring

#print axioms compact_family_division
end ADMath.EuclideanDivision
