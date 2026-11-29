import Std

/-!
# Projected Fischer gradient on monomials

For a monomial ideal, the squared projected Fischer gradient of a unit
monomial with exponent vector a is the sum of aᵢ over the predecessors
outside the ideal. This file proves the inequality for that combinatorial
quantity in arbitrary dimension, as well as equality on minimal generators.
It also derives that quantity from the factorial Fischer norm of the
unnormalized monomial and the usual derivative coefficient. Finite sums
with integral squared coefficient weights are handled explicitly.
-/

namespace ArvesonDouglas.Monomial

abbrev Exponent (d : Nat) := Fin d → Nat

def Divides {d : Nat} (b a : Exponent d) : Prop := ∀ i, b i ≤ a i

def InIdeal {d : Nat} (generators : List (Exponent d)) (a : Exponent d) : Prop :=
  ∃ b ∈ generators, Divides b a

def predecessor {d : Nat} (a : Exponent d) (i : Fin d) : Exponent d :=
  fun j => if j = i then a j - 1 else a j

def sumOn {d : Nat} (indices : List (Fin d)) (f : Exponent d) : Nat :=
  (indices.map f).sum

def degree {d : Nat} (a : Exponent d) : Nat :=
  sumOn (List.finRange d) a

noncomputable def escapingWeight {d : Nat} (generators : List (Exponent d))
    (a : Exponent d) (i : Fin d) : Nat := by
  classical
  exact if InIdeal generators (predecessor a i) then 0 else a i

noncomputable def energy {d : Nat} (generators : List (Exponent d))
    (a : Exponent d) : Nat :=
  degree (escapingWeight generators a)

theorem sumOn_mono {d : Nat} (indices : List (Fin d)) {f g : Exponent d}
    (h : ∀ i, f i ≤ g i) : sumOn indices f ≤ sumOn indices g := by
  induction indices with
  | nil => simp [sumOn]
  | cons i rest ih =>
    simpa [sumOn] using Nat.add_le_add (h i) ih

theorem predecessor_divides {d : Nat} (a : Exponent d) (i : Fin d) :
    Divides (predecessor a i) a := by
  intro j
  by_cases h : j = i
  · simp [predecessor, h]
  · simp [predecessor, h]

/-- A positive escaping weight in coordinate i must equal the exponent
in every generator which divides this monomial. -/
theorem escapingWeight_le {d : Nat} {generators : List (Exponent d)}
    {a b : Exponent d} (hb : b ∈ generators) (hba : Divides b a)
    (i : Fin d) : escapingWeight generators a i ≤ b i := by
  classical
  by_cases hmem : InIdeal generators (predecessor a i)
  · simp [escapingWeight, hmem]
  · simp only [escapingWeight, if_neg hmem]
    apply Nat.le_of_not_gt
    intro hlt
    apply hmem
    refine ⟨b, hb, ?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      simp [predecessor]
      omega
    · simpa [predecessor, hj] using hba j

/-- The bound holds for each generator dividing a, in every positive degree. -/
theorem energy_le_degree_of_divisor {d : Nat} {generators : List (Exponent d)}
    {a b : Exponent d} (hb : b ∈ generators) (hba : Divides b a) :
    energy generators a ≤ degree b :=
  sumOn_mono _ (escapingWeight_le hb hba)

/-- Uniformity for all the ideal monomials from a fixed degree bound. -/
theorem energy_le_generator_bound {d g : Nat} {generators : List (Exponent d)}
    (hg : ∀ b ∈ generators, degree b ≤ g) {a : Exponent d}
    (ha : InIdeal generators a) : energy generators a ≤ g := by
  obtain ⟨b, hb, hba⟩ := ha
  exact Nat.le_trans (energy_le_degree_of_divisor hb hba) (hg b hb)

/-- Divisibility minimality, allowing a generator to occur twice in the list. -/
def IsMinimal {d : Nat} (generators : List (Exponent d)) (b : Exponent d) : Prop :=
  b ∈ generators ∧ ∀ c ∈ generators, Divides c b → c = b

/-- Every coordinate of a minimal generator contributes its full exponent. -/
theorem escapingWeight_minimal {d : Nat} {generators : List (Exponent d)}
    {b : Exponent d} (hb : IsMinimal generators b) (i : Fin d) :
    escapingWeight generators b i = b i := by
  classical
  by_cases hmem : InIdeal generators (predecessor b i)
  · obtain ⟨c, hc, hcb⟩ := hmem
    have heq := hb.2 c hc (fun j => Nat.le_trans (hcb j) (predecessor_divides b i j))
    subst c
    have h := hcb i
    simp [predecessor] at h
    have hi : b i = 0 := by omega
    simp [escapingWeight, hi]
  · simp [escapingWeight, hmem]

theorem energy_eq_degree_of_minimal {d : Nat} {generators : List (Exponent d)}
    {b : Exponent d} (hb : IsMinimal generators b) :
    energy generators b = degree b := by
  have heq : escapingWeight generators b = b := funext (escapingWeight_minimal hb)
  exact congrArg degree heq

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- Squared Fischer norm of the unnormalized monomial z^a. -/
def fischerMass : {d : Nat} → Exponent d → Nat
  | 0, _ => 1
  | _ + 1, a => factorial (a 0) * fischerMass (fun j => a j.succ)

theorem coordinate_factorial {d : Nat} (a : Exponent d) (i : Fin d) (hp : a i > 0) :
    a i * fischerMass (predecessor a i) = fischerMass a := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      have ht : (fun j : Fin d => predecessor a 0 j.succ) = (fun j => a j.succ) := by
        funext j
        simp [predecessor, Fin.succ_ne_zero]
      have hf : a 0 * factorial (a 0 - 1) = factorial (a 0) := by
        cases hv : a 0 with
        | zero => omega
        | succ k => simp [factorial]
      simp only [fischerMass, ht]
      simp [predecessor, ← Nat.mul_assoc, hf]
    | succ i =>
      have ht : (fun j : Fin d => predecessor a i.succ j.succ) =
          predecessor (fun j => a j.succ) i := by
        funext j
        simp [predecessor]
      have hi := ih (fun j => a j.succ) i hp
      simp only [fischerMass, ht]
      have hz : predecessor a i.succ 0 = a 0 := by
        simp [predecessor, Ne.symm (Fin.succ_ne_zero i)]
      rw [hz, Nat.mul_left_comm, hi]

/-- Each survivor has derivative coefficient aᵢ and squared Fischer norm
α! for the source, (α-eᵢ)! for its predecessor. -/
noncomputable def projectedDerivativeMass {d : Nat} (generators : List (Exponent d))
    (a : Exponent d) (i : Fin d) : Nat := by
  classical
  exact if InIdeal generators (predecessor a i) then 0
    else a i * a i * fischerMass (predecessor a i)

theorem projectedDerivativeMass_eq {d : Nat} (generators : List (Exponent d))
    (a : Exponent d) (i : Fin d) :
    projectedDerivativeMass generators a i = escapingWeight generators a i * fischerMass a := by
  classical
  by_cases h : InIdeal generators (predecessor a i)
  · simp [projectedDerivativeMass, escapingWeight, h]
  · by_cases hz : a i = 0
    · simp [projectedDerivativeMass, escapingWeight, h, hz]
    · have hp : a i > 0 := by omega
      simp [projectedDerivativeMass, escapingWeight, h, Nat.mul_assoc, coordinate_factorial a i hp]

theorem sumOn_mul {d : Nat} (indices : List (Fin d)) (f : Exponent d) (c : Nat) :
    sumOn indices (fun i => f i * c) = sumOn indices f * c := by
  induction indices with
  | nil => simp [sumOn]
  | cons i rest ih => simpa [sumOn, Nat.add_mul] using congrArg (fun t => f i * c + t) ih

theorem projectedGradientMass_eq {d : Nat} (generators : List (Exponent d)) (a : Exponent d) :
    degree (projectedDerivativeMass generators a) = energy generators a * fischerMass a := by
  change sumOn _ _ = sumOn _ _ * _
  have h := funext (projectedDerivativeMass_eq generators a)
  rw [h]
  exact sumOn_mul _ _ _

/-- Sum the diagonal monomial inequalities with a nonnegative integral weight
for each term. The weights may in particular be squared Gaussian-integer
coefficient moduli. Distinct exponents give the usual orthogonal expansion. -/
theorem polynomial_gradient_bound {d g : Nat} {generators : List (Exponent d)}
    (hg : ∀ b ∈ generators, degree b ≤ g) (terms : List (Exponent d × Nat))
    (hin : ∀ t ∈ terms, InIdeal generators t.1) :
    (terms.map (fun t => t.2 * degree (projectedDerivativeMass generators t.1))).sum ≤
      g * (terms.map (fun t => t.2 * fischerMass t.1)).sum := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have hi := energy_le_generator_bound hg (hin t (by simp))
    have ht := Nat.mul_le_mul_left t.2 (Nat.mul_le_mul_right (fischerMass t.1) hi)
    have hr := ih (fun v hv => hin v (by simp [hv]))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    apply Nat.add_le_add _ hr
    rw [projectedGradientMass_eq]
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ht

end ArvesonDouglas.Monomial

#print axioms ArvesonDouglas.Monomial.energy_le_generator_bound
#print axioms ArvesonDouglas.Monomial.energy_eq_degree_of_minimal
#print axioms ArvesonDouglas.Monomial.polynomial_gradient_bound
