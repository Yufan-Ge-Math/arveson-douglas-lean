import Mathlib.Analysis.PSeries

/-!
# From weak endpoint decay to strong Schatten summability

These results apply to any nonnegative real sequence, in particular to a
sequence of singular or approximation numbers once its upper bound has
been proved. The threshold, exponent and constant are real numbers.
-/

namespace ADMath

open Filter

/-- The scalar majorant in the argument is summable for every real `p > m > 0`. -/
theorem endpointMajorant_summable {m p : ℝ} (hm : 0 < m) (hp : m < p) (C : ℝ) :
    Summable (fun k : ℕ => C ^ p * ((k : ℝ) + 1) ^ (-(p / m))) := by
  have hratio : 1 < p / m := (one_lt_div hm).2 hp
  have hbase : Summable (fun k : ℕ => (k : ℝ) ^ (-(p / m))) :=
    Real.summable_nat_rpow.mpr (neg_lt_neg hratio)
  have hshift : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(p / m))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 hbase
  exact hshift.mul_left (C ^ p)

/-- Raising a nonnegative endpoint estimate to the power `p` gives the
pointwise majorant, including any zeros of the original sequence. -/
theorem endpointMajorant_bound {m p C x : ℝ} (k : ℕ) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hx : 0 ≤ x) (hbound : x ≤ C * ((k : ℝ) + 1) ^ (-1 / m)) :
    x ^ p ≤ C ^ p * ((k : ℝ) + 1) ^ (-(p / m)) := by
  have hbase : 0 ≤ (k : ℝ) + 1 := by positivity
  have hexp : (-1 / m) * p = -(p / m) := by
    simp only [div_eq_mul_inv]
    ring
  calc
    x ^ p ≤ (C * ((k : ℝ) + 1) ^ (-1 / m)) ^ p :=
      Real.rpow_le_rpow hx hbound hp
    _ = C ^ p * ((k : ℝ) + 1) ^ (-(p / m)) := by
      rw [Real.mul_rpow hC (Real.rpow_nonneg hbase _), ← Real.rpow_mul hbase, hexp]

/-- The finitely many terms preceding the decay estimate do not affect
summability. This is the scalar weak-to-strong endpoint implication. -/
theorem summable_rpow_of_eventual_endpoint {m p C : ℝ} (h : ℕ → ℝ)
    (hm : 0 < m) (hp : m < p) (hC : 0 ≤ C) (hnonneg : ∀ k, 0 ≤ h k)
    (hbound : ∀ᶠ k in atTop, h k ≤ C * ((k : ℝ) + 1) ^ (-1 / m)) :
    Summable (fun k => (h k) ^ p) := by
  apply Summable.of_norm_bounded_eventually_nat _ (endpointMajorant_summable hm hp C)
  filter_upwards [hbound] with k hk
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hnonneg k) p)]
  exact endpointMajorant_bound k hC (hm.trans hp).le (hnonneg k) hk

/-- A uniform endpoint estimate implies summability of every strong moment
above the endpoint. -/
theorem summable_rpow_of_endpoint {m p C : ℝ} (h : ℕ → ℝ)
    (hm : 0 < m) (hp : m < p) (hC : 0 ≤ C) (hnonneg : ∀ k, 0 ≤ h k)
    (hbound : ∀ k, h k ≤ C * ((k : ℝ) + 1) ^ (-1 / m)) :
    Summable (fun k => (h k) ^ p) :=
  summable_rpow_of_eventual_endpoint h hm hp hC hnonneg (Eventually.of_forall hbound)

#print axioms endpointMajorant_summable
#print axioms endpointMajorant_bound
#print axioms summable_rpow_of_eventual_endpoint
#print axioms summable_rpow_of_endpoint

end ADMath
