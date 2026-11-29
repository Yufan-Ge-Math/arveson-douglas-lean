import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace ADMath
open Metric Set

variable {T E V W : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- An actual holomorphic lift on every point of the specified ball. -/
def BallLift (B : T → E → V → W) (t : T) (b : ℝ) (g : E → W) (v : E → V) : Prop :=
  DifferentiableOn ℂ v (ball 0 b) ∧ ∀ z ∈ ball 0 b, B t z (v z) = g z

/-- Uniform estimate for a single parameter and pair of radii. The original
lift is assumed on the entire input ball and its norm is unrestricted. -/
def DividesOnBalls (B : T → E → V → W) (t : T) (b a C : ℝ) : Prop :=
  ∀ (g : E → W) (M : ℝ), 0 ≤ M → DifferentiableOn ℂ g (ball 0 b) →
    (∀ z ∈ ball 0 b, ‖g z‖ ≤ M) → (∃ v, BallLift B t b g v) →
    ∃ u, BallLift B t a g u ∧ ∀ z ∈ ball 0 a, ‖u z‖ ≤ C*M

omit [TopologicalSpace T] in
theorem restrict_division {B : T → E → V → W} {t : T} {b a a' C C' : ℝ}
    (h : DividesOnBalls B t b a C) (ha : a' ≤ a) (hC : C ≤ C') :
    DividesOnBalls B t b a' C' := by
  intro g M hM hhol hsize hinput
  obtain ⟨u, ⟨hu, heq⟩, hbound⟩ := h g M hM hhol hsize hinput
  have sub : ball (0:E) a' ⊆ ball (0:E) a := ball_subset_ball ha
  exact ⟨u, ⟨hu.mono sub, fun z hz => heq z (sub hz)⟩,
    fun z hz => (hbound z (sub hz)).trans (mul_le_mul_of_nonneg_right hC hM)⟩

/-- Compactness step in Lemma 3.5. For each point there must first be a
valid estimate on an OPEN NEIGHBOURHOOD of parameters, not just at that
point. The integer index parametrizes the radii b/(n+2). -/
theorem uniform_bottom_division [CompactSpace T] (B : T → E → V → W)
    (b : ℝ) (hb : 0 < b)
    (localBounds : ∀ t : T, ∃ n : ℕ, ∃ U : Set T, IsOpen U ∧ t ∈ U ∧
      ∀ s ∈ U, DividesOnBalls B s b (b/((n:ℝ)+2)) ((n:ℝ)+1)) :
    ∃ a C : ℝ, 0 < a ∧ a < b ∧ 0 ≤ C ∧ ∀ t : T, DividesOnBalls B t b a C := by
  classical
  choose n U hOp hmem hdiv using localBounds
  obtain ⟨F, cover⟩ := isCompact_univ.elim_finite_subcover U hOp (by
    intro t _
    exact mem_iUnion.mpr ⟨t, hmem t⟩)
  let N := F.sup n
  have hN : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg _
  refine ⟨b/((N:ℝ)+2), (N:ℝ)+1, div_pos hb (by linarith),
    (div_lt_self hb (by linarith)), by linarith, ?_⟩
  intro t
  obtain ⟨i, hit⟩ := mem_iUnion.mp (cover (mem_univ t))
  obtain ⟨hi, hu⟩ := mem_iUnion.mp hit
  have hle : (n i : ℝ) ≤ (N:ℝ) := Nat.cast_le.mpr (Finset.le_sup hi)
  apply restrict_division (hdiv i t hu)
  · exact div_le_div_of_nonneg_left hb.le (by positivity) (by linarith)
  · linarith

#print axioms restrict_division
#print axioms uniform_bottom_division
end ADMath
