import ADMath.Statement
import Mathlib.Tactic.Linarith

/-!
# From degree truncations to the intrinsic weak endpoint

Choose the first degree for which the given bound on the truncation rank
exceeds the requested rank. The previous truncation has admissible rank.
The rank-zero bound covers the indices preceding the first useful cutoff.
-/

noncomputable section
open scoped BigOperators
namespace ADMath

variable {d : ℕ} {I : Ideal (Poly d)} {R : Fin d → Poly d → Poly d}
  {i j : Fin d}

private theorem coreZero (I : Ideal (Poly d)) : InQuotientCore I 0 := by
  intro g _
  simp [daPair]

theorem HasApprox.largerError {k : ℕ} {e e' : ℝ}
    (h : HasApprox I R i j k e) (he : e ≤ e') : HasApprox I R i j k e' := by
  obtain ⟨u, v, huv, hb⟩ := h
  refine ⟨u, v, huv, ?_⟩
  intro f g hf hg
  exact (hb f g hf hg).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

private theorem approxSucc {k : ℕ} {e : ℝ}
    (h : HasApprox I R i j k e) : HasApprox I R i j (k+1) e := by
  obtain ⟨u, v, huv, hb⟩ := h
  refine ⟨Fin.cases 0 u, Fin.cases 0 v, ?_, ?_⟩
  · intro l
    exact Fin.cases ⟨coreZero I, coreZero I⟩ huv l
  · intro f g hf hg
    rw [Fin.sum_univ_succ]
    simpa [daPair] using hb f g hf hg

/-- Appending zero rank-one terms preserves the error. -/
theorem HasApprox.largerRank {k l : ℕ} {e : ℝ}
    (h : HasApprox I R i j k e) (hl : k ≤ l) : HasApprox I R i j l e := by
  induction l, hl using Nat.le_induction with
  | base => exact h
  | succ l _ ih => exact approxSucc ih

private theorem rootBound {A k n m : ℕ} (hm : 0 < m)
    (h : k + 1 ≤ A * (n+1)^m) :
    ((k:ℝ)+1) ^ (1/(m:ℝ)) ≤ (A:ℝ) * ((n:ℝ)+1) := by
  have hn : k+1 ≤ (A * (n+1))^m := by
    rw [mul_pow]
    exact h.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow hm.ne' A))
  have hr : (k:ℝ)+1 ≤ ((A:ℝ)*((n:ℝ)+1))^m := by exact_mod_cast hn
  rw [one_div]
  exact (Real.rpow_le_rpow (by positivity) hr (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast (by positivity) hm.ne')

private theorem weightBound {k m : ℕ} {e C : ℝ}
    (h : e * ((k:ℝ)+1) ^ (1/(m:ℝ)) ≤ C) :
    e ≤ C * ((k:ℝ)+1) ^ (-1/(m:ℝ)) := by
  rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr h

/-- An approximant of rank at most A N^m and error B/N at each positive
cutoff gives the asserted uniform approximation rate for this coordinate
pair. The witnesses are the polynomial rank-one operators of HasApprox. -/
theorem weakEstimate_of_cutoffs {m A : ℕ} (hm : 0 < m) (hA : 0 < A)
    {B e₀ : ℝ} (hB : 0 ≤ B) (he₀ : 0 ≤ e₀) (base : HasApprox I R i j 0 e₀)
    (cut : ∀ n : ℕ, 0 < n → ∃ l ≤ A*n^m, HasApprox I R i j l (B/(n:ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      HasApprox I R i j k (C * ((k:ℝ)+1) ^ (-1/(m:ℝ))) := by
  let M := max B e₀
  have hM : (0:ℝ) ≤ M := he₀.trans (le_max_right _ _)
  refine ⟨M * (2 * (A:ℝ)), by positivity, ?_⟩
  intro k
  have ex : ∃ n : ℕ, k < A * (n+1)^m := by
    refine ⟨k, ?_⟩
    have pa := Nat.le_self_pow hm.ne' (k+1)
    have ma := Nat.mul_le_mul_right ((k+1)^m) (show 1 ≤ A from hA)
    simp only [one_mul] at ma
    exact pa.trans ma
  let n := Nat.find ex
  have fail : k < A*(n+1)^m := Nat.find_spec ex
  have hr := rootBound hm fail
  by_cases hz : n = 0
  · apply (base.largerRank (Nat.zero_le k)).largerError
    apply weightBound
    rw [hz] at hr
    simp only [Nat.cast_zero, zero_add, mul_one] at hr
    calc
      e₀ * ((k:ℝ)+1) ^ (1/(m:ℝ)) ≤ M * (A:ℝ) :=
        mul_le_mul (le_max_right B e₀) hr (by positivity) hM
      _ ≤ M * (2 * (A:ℝ)) := mul_le_mul_of_nonneg_left
        (by linarith only [show (0:ℝ) ≤ A by positivity]) hM
  · have pos : 0 < n := Nat.pos_of_ne_zero hz
    have ok : A*n^m ≤ k := by
      have prev := Nat.find_min ex (m := n-1) (show n-1 < n by omega)
      rw [show n-1+1 = n by omega] at prev
      exact Nat.le_of_not_gt prev
    obtain ⟨l, hl, hs⟩ := cut n pos
    apply (hs.largerRank (hl.trans ok)).largerError
    apply weightBound
    have nr : (0:ℝ) < n := by exact_mod_cast pos
    have nr1 : (1:ℝ) ≤ n := by exact_mod_cast pos
    calc
      B / (n:ℝ) * ((k:ℝ)+1) ^ (1/(m:ℝ))
          ≤ (B / (n:ℝ)) * ((A:ℝ) * ((n:ℝ)+1)) :=
            mul_le_mul_of_nonneg_left hr (div_nonneg hB nr.le)
      _ ≤ B * (2 * (A:ℝ)) := by
            rw [div_mul_eq_mul_div₀, div_le_iff₀ nr]
            nlinarith only [mul_nonneg (mul_nonneg hB (Nat.cast_nonneg A)) (sub_nonneg.mpr nr1)]
      _ ≤ M * (2 * (A:ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

theorem weakEndpoint_of_cutoffs {m : ℕ} (hm : 0 < m)
    (h : ∀ i j, ∃ (A : ℕ) (B e₀ : ℝ), 0 < A ∧ 0 ≤ B ∧ 0 ≤ e₀ ∧
      HasApprox I R i j 0 e₀ ∧
      ∀ n : ℕ, 0 < n → ∃ l ≤ A*n^m, HasApprox I R i j l (B/(n:ℝ))) :
    WeakEndpoint m I R := by
  intro i j
  obtain ⟨A, B, e₀, hA, hB, he, base, cut⟩ := h i j
  exact weakEstimate_of_cutoffs hm hA hB he base cut

/-- The rank available in degrees below N is bounded by A N^m if
the degree-n ranks satisfy the Hilbert-function growth A(n+1)^(m−1). -/
theorem sum_degree_ranks {m A : ℕ} (hm : 0 < m) (r : ℕ → ℕ)
    (bound : ∀ n, r n ≤ A*(n+1)^(m-1)) (N : ℕ) :
    (∑ n ∈ Finset.range N, r n) ≤ A*N^m := by
  calc
    (∑ n ∈ Finset.range N, r n) ≤ ∑ _n ∈ Finset.range N, A*N^(m-1) := by
      apply Finset.sum_le_sum
      intro n hn
      apply (bound n).trans
      exact Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Finset.mem_range.mp hn) _)
    _ = A*N^m := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc
        N * (A * N^(m-1)) = A * (N^(m-1)*N) := by ac_rfl
        _ = A * N^m := by rw [← pow_succ, show m-1+1 = m by omega]

/-- The rank hypothesis is obtained by counting the individual graded
blocks. What remains on the analysis side is a tail-norm estimate for
the concrete finite-degree truncation. -/
theorem weakEndpoint_of_gradedCutoffs {m A : ℕ} (hm : 0 < m) (hA : 0 < A)
    (r : ℕ → ℕ) (bound : ∀ n, r n ≤ A*(n+1)^(m-1))
    (h : ∀ i j, ∃ B e₀ : ℝ, 0 ≤ B ∧ 0 ≤ e₀ ∧ HasApprox I R i j 0 e₀ ∧
      ∀ N : ℕ, 0 < N → HasApprox I R i j (∑ n ∈ Finset.range N, r n) (B/(N:ℝ))) :
    WeakEndpoint m I R := by
  apply weakEndpoint_of_cutoffs hm
  intro i j
  obtain ⟨B,e₀,hB,he,base,cut⟩ := h i j
  refine ⟨A,B,e₀,hA,hB,he,base,?_⟩
  intro N hN
  exact ⟨_, sum_degree_ranks hm r bound N, cut N hN⟩

end ADMath
