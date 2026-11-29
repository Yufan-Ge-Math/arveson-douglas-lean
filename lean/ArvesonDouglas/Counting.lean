import Std

/-!
# Counting singular values by homogeneous degree

For a threshold `a / b > 0`, let `count k` be the number of singular
values above that threshold in the degree-`k` block. The proof below
applies to arbitrary natural-number counts. The required inputs are
the block rank bound and the consequence of the operator-norm bound
that a nonempty block above the threshold satisfies `(k+1)*a ≤ C*b`.
Writing the dimension as `j+1` includes dimension one.

The final theorem instantiates these inputs for lists of exact
nonnegative rational magnitudes. Neither the general counting theorem
nor the instance constructs Hilbert-space operators.
-/

namespace ArvesonDouglas.Counting

/-- Sum of the first `n` block counts, starting in degree zero. -/
def partialCount (count : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => partialCount count n + count n

private theorem prefix_le_uniform (count : Nat → Nat) (B N : Nat)
    (bound : ∀ k, k < N → count k ≤ B) : partialCount count N ≤ N * B := by
  induction N with
  | zero => simp [partialCount]
  | succ n ih =>
    rw [partialCount, Nat.succ_mul]
    exact Nat.add_le_add
      (ih (fun k hk => bound k (Nat.lt.step hk)))
      (bound n (Nat.lt_succ_self n))

/-- Rank growth of degree `j` bounds the cumulative rank by degree `j+1`. -/
theorem cumulativeRank (count : Nat → Nat) (A j N : Nat)
    (bound : ∀ k, count k ≤ A * (k + 1) ^ j) :
    partialCount count N ≤ A * N ^ (j + 1) := by
  calc
    partialCount count N ≤ N * (A * N ^ j) := by
      apply prefix_le_uniform
      intro k hk
      exact Nat.le_trans (bound k)
        (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hk j))
    _ = A * N ^ (j + 1) := by
      simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- No tail term changes the cumulative count once all tail blocks vanish. -/
theorem prefix_stabilizes (count : Nat → Nat) (K n : Nat)
    (zeroTail : ∀ k, K ≤ k → count k = 0) (hn : K ≤ n) :
    partialCount count n = partialCount count K := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction t with
  | zero => rfl
  | succ t ih =>
    simpa [Nat.add_succ, partialCount, zeroTail (K + t) (Nat.le_add_right K t)] using ih

/-- Strict exceedance forces support in degrees below this explicit cutoff. -/
theorem zero_after_cutoff (count : Nat → Nat) (a b C : Nat) (ha : 0 < a)
    (cut : ∀ k, 0 < count k → (k + 1) * a ≤ C * b) :
    ∀ k, C * b / a ≤ k → count k = 0 := by
  intro k hk
  by_cases h : count k = 0
  · exact h
  · have hle := (Nat.le_div_iff_mul_le ha).2 (cut k (Nat.zero_lt_of_ne_zero h))
    omega

/-- Finite initial segments satisfy the weak counting inequality at `a/b`.
The count in all degrees equals the initial segment of length `C*b/a` by
`zero_after_cutoff` and `prefix_stabilizes`. No integrality of the singular
values themselves is required for this implication. -/
theorem weakCount (rank count : Nat → Nat) (A C j a b : Nat) (ha : 0 < a)
    (rankGrowth : ∀ k, rank k ≤ A * (k + 1) ^ j)
    (countRank : ∀ k, count k ≤ rank k)
    (cut : ∀ k, 0 < count k → (k + 1) * a ≤ C * b) (n : Nat) :
    a ^ (j + 1) * partialCount count n ≤ A * (C * b) ^ (j + 1) := by
  let K := C * b / a
  have growth := fun k => Nat.le_trans (countRank k) (rankGrowth k)
  have hsum : partialCount count n ≤ A * K ^ (j + 1) := by
    by_cases hn : n ≤ K
    · exact Nat.le_trans (cumulativeRank count A j n growth)
        (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hn _))
    · rw [prefix_stabilizes count K n
            (zero_after_cutoff count a b C ha cut) (Nat.le_of_not_ge hn)]
      exact cumulativeRank count A j K growth
  calc
    a ^ (j + 1) * partialCount count n ≤ a ^ (j + 1) * (A * K ^ (j + 1)) :=
      Nat.mul_le_mul_left _ hsum
    _ = A * (K * a) ^ (j + 1) := by
      simp [Nat.mul_pow, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ A * (C * b) ^ (j + 1) :=
      Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _)

/-- A nonnegative rational number presented by a numerator and a positive denominator. -/
structure Magnitude where
  num : Nat
  den : Nat
  den_pos : 0 < den

/-- Number of entries strictly exceeding a rational threshold, with multiplicity. -/
def above (values : List Magnitude) (a b : Nat) : Nat :=
  values.countP (fun s => decide (a * s.den < s.num * b))

/-- Pointwise bounds by `C/(k+1)` imply the support condition used by
`weakCount` on any block of exact rational entries. -/
theorem cutoff_of_block_bound (values : Nat → List Magnitude) (C a b k : Nat)
    (normBound : ∀ s ∈ values k, s.num * (k + 1) ≤ C * s.den)
    (nonempty : 0 < above (values k) a b) : (k + 1) * a ≤ C * b := by
  obtain ⟨s, hs, h⟩ := List.countP_pos_iff.mp nonempty
  have hval : a * s.den < s.num * b := of_decide_eq_true h
  apply Nat.le_of_lt
  apply Nat.lt_of_mul_lt_mul_right (a := s.den)
  calc
    ((k + 1) * a) * s.den = (a * s.den) * (k + 1) := by ac_rfl
    _ < (s.num * b) * (k + 1) := Nat.mul_lt_mul_of_pos_right hval (Nat.succ_pos k)
    _ = (s.num * (k + 1)) * b := by ac_rfl
    _ ≤ (C * s.den) * b := Nat.mul_le_mul_right _ (normBound s hs)
    _ = (C * b) * s.den := by ac_rfl

/-- Counting estimate obtained directly from the sizes and entries of rational blocks. -/
theorem weakCount_of_block_values (values : Nat → List Magnitude)
    (A C j a b n : Nat) (ha : 0 < a)
    (sizeBound : ∀ k, (values k).length ≤ A * (k + 1) ^ j)
    (normBound : ∀ k, ∀ s ∈ values k, s.num * (k + 1) ≤ C * s.den) :
    a ^ (j + 1) * partialCount (fun k => above (values k) a b) n ≤
      A * (C * b) ^ (j + 1) := by
  apply weakCount (fun k => (values k).length) _ A C j a b ha sizeBound
  · intro k
    exact List.countP_le_length
  · intro k
    exact cutoff_of_block_bound values C a b k (normBound k)

#print axioms cumulativeRank
#print axioms prefix_stabilizes
#print axioms zero_after_cutoff
#print axioms weakCount
#print axioms cutoff_of_block_bound
#print axioms weakCount_of_block_values

end ArvesonDouglas.Counting
