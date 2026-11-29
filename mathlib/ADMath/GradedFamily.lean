import ADMath.GradedPieces

/-! Reconstructing a homogeneous ideal from compatible subspaces in the
finite-dimensional homogeneous pieces of the polynomial ring. -/
noncomputable section
open MvPolynomial
namespace ADMath.GradedFamily
open IdealLimits GradedPieces
open scoped ADMath.CompletedQuotient
variable {d : ℕ}

def timesX (n : ℕ) (i : Fin d) : degreeSpace d n →L[ℂ] degreeSpace d (n+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ⟨X i * p.val, by simpa only [Nat.add_comm] using (isHomogeneous_X ℂ i).mul p.property⟩
      map_add' := by intro p q; apply Subtype.ext; exact mul_add .. 
      map_smul' := by intro c p; apply Subtype.ext; exact mul_smul_comm .. }

def Compatible (W : ∀ n, Submodule ℂ (degreeSpace d n)) : Prop :=
  ∀ n i x, x ∈ W n → timesX n i x ∈ W (n+1)

def inPieces (W : ∀ n, Submodule ℂ (degreeSpace d n)) (p : Poly d) : Prop := ∀ n, piece n p ∈ W n

theorem add_mem {W : ∀ n, Submodule ℂ (degreeSpace d n)} {p q : Poly d}
    (hp : inPieces W p) (hq : inPieces W q) : inPieces W (p+q) := by
  intro n
  have E : piece n (p+q) = piece n p + piece n q := Subtype.ext (map_add ..)
  rw [E]; exact (W n).add_mem (hp n) (hq n)

theorem C_mul_mem {W : ∀ n, Submodule ℂ (degreeSpace d n)} (c : ℂ) {p : Poly d}
    (hp : inPieces W p) : inPieces W (C c*p) := by
  intro n
  have E : piece n (C c*p) = c • piece n p := by
    apply Subtype.ext
    change homogeneousComponent n (C c*p) = c • homogeneousComponent n p
    rw [← smul_eq_C_mul,map_smul]
  rw [E]; exact (W n).smul_mem c (hp n)

theorem X_mul_mem {W : ∀ n, Submodule ℂ (degreeSpace d n)} (comp : Compatible W) (i : Fin d)
    {p : Poly d} (hp : inPieces W p) : inPieces W (X i*p) := by
  intro n
  cases n with
  | zero =>
    have e : piece 0 (X i*p) = 0 := by
      apply Subtype.ext
      exact (component_mul 0 1 (isHomogeneous_X ℂ i) p).trans (if_neg (by decide))
    rw [e]; exact (W 0).zero_mem
  | succ n =>
    have e : piece (n+1) (X i*p) = timesX n i (piece n p) := by
      apply Subtype.ext
      simpa only [Nat.succ_sub_one,if_pos (by omega : 1 ≤ n+1)] using
        component_mul (n+1) 1 (isHomogeneous_X ℂ i) p
    rw [e]; exact comp n i _ (hp n)

def ideal (W : ∀ n, Submodule ℂ (degreeSpace d n)) (comp : Compatible W) : Ideal (Poly d) where
  carrier := {p | inPieces W p}
  zero_mem' := by
    intro n
    rw [show piece n (0:Poly d) = 0 from Subtype.ext (map_zero _)]
    exact (W n).zero_mem
  add_mem' := add_mem
  smul_mem' := by
    intro a p hp
    change inPieces W (a*p)
    induction a using MvPolynomial.induction_on generalizing p with
    | C c => exact C_mul_mem c hp
    | add a b ha hb => rw [add_mul]; exact add_mem (ha hp) (hb hp)
    | mul_X a i ha => rw [mul_assoc]; exact ha (X_mul_mem comp i hp)

theorem homogeneous_mem_iff (W : ∀ n, Submodule ℂ (degreeSpace d n)) (comp : Compatible W)
    {n : ℕ} (p : degreeSpace d n) : p.val ∈ ideal W comp ↔ p ∈ W n := by
  constructor
  · intro hp
    have H : piece n p.val ∈ W n := hp n
    have eq : piece n p.val = p := Subtype.ext ((homogeneousComponent_of_mem p.property).trans (if_pos rfl))
    simpa only [eq] using H
  · intro hp m
    by_cases e : m=n
    · subst m
      have eq : piece n p.val = p := Subtype.ext ((homogeneousComponent_of_mem p.property).trans (if_pos rfl))
      simpa only [eq] using hp
    · have eq : piece m p.val = 0 := Subtype.ext ((homogeneousComponent_of_mem p.property).trans (if_neg e))
      rw [eq]; exact (W m).zero_mem

theorem ideal_graded (W : ∀ n, Submodule ℂ (degreeSpace d n)) (comp : Compatible W) : GradedIdeal (ideal W comp) :=
  fun p hp n => (homogeneous_mem_iff W comp (piece n p)).2 (hp n)

theorem idealSlice_ideal (W : ∀ n, Submodule ℂ (degreeSpace d n)) (comp : Compatible W) (n : ℕ) :
    idealSlice (ideal W comp) n = W n := by
  ext p
  exact homogeneous_mem_iff W comp p

theorem slices_compatible (I : Ideal (Poly d)) : Compatible (idealSlice I) :=
  fun _ i _ hp => Ideal.mul_mem_left I (X i) hp

theorem reconstruct (I : Ideal (Poly d)) (hI : GradedIdeal I) :
    ideal (idealSlice I) (slices_compatible I) = I := by
  ext p
  constructor
  · intro hp
    rw [← sum_homogeneousComponent p]
    exact I.sum_mem fun j _ => hp j
  · intro hp n
    exact hI p hp n

#print axioms reconstruct
#print axioms idealSlice_ideal
end ADMath.GradedFamily
