import ADMath.IdealLimits
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-! The Koszul complex in its ordered exterior basis. A face is the set
of exterior generators occurring in a basis vector. The recursive signs
come from moving the first generator past the exterior differential. -/

noncomputable section
namespace ADMath.KoszulStrands
open MvPolynomial

def Face : ℕ → Type
  | 0 => Unit
  | d+1 => Bool × Face d

def bit : {d : ℕ} → Face d → Fin d → Bool
  | 0, _, j => Fin.elim0 j
  | _+1, e, j => Fin.cases e.1 (bit e.2) j

def size : {d : ℕ} → Face d → ℕ
  | 0, _ => 0
  | _+1, e => e.1.toNat + size e.2

def erase : {d : ℕ} → Fin d → Face d → Face d
  | 0, j, _ => Fin.elim0 j
  | _+1, j, e => Fin.cases (false,e.2) (fun k => (e.1,erase k e.2)) j

variable {R : Type*} [CommRing R]

def differential : {d : ℕ} → (Fin d → R) → (Face d → R) → Face d → R
  | 0, _, _, _ => 0
  | _+1, x, f, (false,e) =>
    differential (fun j => x j.succ) (fun v => f (false,v)) e + x 0 * f (true,e)
  | _+1, x, f, (true,e) =>
    -differential (fun j => x j.succ) (fun v => f (true,v)) e

def insertExterior : {d : ℕ} → Fin d → (Face d → R) → Face d → R
  | 0, j, _, _ => Fin.elim0 j
  | _+1, j, f, (false,e) =>
    Fin.cases 0 (fun k => insertExterior k (fun v => f (false,v)) e) j
  | _+1, j, f, (true,e) =>
    Fin.cases (f (false,e)) (fun k => -insertExterior k (fun v => f (true,v)) e) j

theorem differential_add {d : ℕ} (x : Fin d → R) (f g : Face d → R) (e) :
    differential x (fun v => f v + g v) e = differential x f e + differential x g e := by
  induction d with
  | zero => simp [differential]
  | succ d ih => rcases e with ⟨b,e⟩; cases b <;> simp [differential,ih,mul_add] <;> ring

theorem differential_mul {d : ℕ} (x : Fin d → R) (a : R) (f : Face d → R) (e) :
    differential x (fun v => a * f v) e = a * differential x f e := by
  induction d with
  | zero => simp [differential]
  | succ d ih => rcases e with ⟨b,e⟩; cases b <;> simp [differential,ih]; ring

theorem differential_neg {d : ℕ} (x : Fin d → R) (f : Face d → R) (e) :
    differential x (fun v => -f v) e = -differential x f e := by
  simpa using differential_mul x (-1) f e

theorem differential_zero {d : ℕ} (x : Fin d → R) (e) :
    differential x (fun _ => 0) e = 0 := by
  simpa using differential_mul x 0 (fun _ => 0) e

theorem differential_sq {d : ℕ} (x : Fin d → R) (f : Face d → R) (e) :
    differential x (differential x f) e = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases e with ⟨b,e⟩; cases b <;>
      simp [differential,differential_add,differential_neg,differential_mul,ih]

theorem insert_add {d : ℕ} (j : Fin d) (f g : Face d → R) (e) :
    insertExterior j (fun v => f v + g v) e = insertExterior j f e + insertExterior j g e := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    rcases e with ⟨b,e⟩; cases b <;> refine Fin.cases ?_ (fun k => ?_) j <;>
      simp [insertExterior,ih,add_comm]

theorem insert_mul {d : ℕ} (j : Fin d) (a : R) (f : Face d → R) (e) :
    insertExterior j (fun v => a * f v) e = a * insertExterior j f e := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    rcases e with ⟨b,e⟩; cases b <;> refine Fin.cases ?_ (fun k => ?_) j <;>
      simp [insertExterior,ih]

theorem insert_neg {d : ℕ} (j : Fin d) (f : Face d → R) (e) :
    insertExterior j (fun v => -f v) e = -insertExterior j f e := by
  simpa using insert_mul j (-1) f e

/-- The anticommutator with exterior multiplication is multiplication by
the indicated entry of the Koszul sequence. -/
theorem contraction_identity {d : ℕ} (x : Fin d → R) (j : Fin d) (f : Face d → R) (e) :
    differential x (insertExterior j f) e + insertExterior j (differential x f) e =
    x j * f e := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    rcases e with ⟨b,e⟩; cases b <;> refine Fin.cases ?_ (fun k => ?_) j <;>
      simp [differential,insertExterior,differential_zero,differential_neg,insert_add,
        insert_neg,insert_mul]
    · linear_combination ih (fun l => x l.succ) k (fun v => f (false,v)) e
    · exact ih (fun l => x l.succ) k (fun v => f (true,v)) e

theorem insert_support {d : ℕ} (j : Fin d) (f : Face d → R) (e)
    (hn : insertExterior j f e ≠ 0) : bit e j = true ∧ f (erase j e) ≠ 0 := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    rcases e with ⟨b,e⟩; cases b <;> revert hn <;> refine Fin.cases ?_ (fun k => ?_) j <;>
      simp [insertExterior, bit, erase]
    · exact ih k (fun v => f (false,v)) e
    · exact ih k (fun v => f (true,v)) e

def exteriorWeight : {d : ℕ} → (Fin d → R) → Face d → R
  | 0, _, _ => 1
  | _+1, x, (false,v) => exteriorWeight (fun j => x j.succ) v
  | _+1, x, (true,v) => x 0 * exteriorWeight (fun j => x j.succ) v

/-- Multiplying a coefficient by all variables in its exterior face turns
the ordinary polynomial Koszul differential into the scalar boundary. -/
theorem differential_twist {d : ℕ} (x : Fin d → R) (f : Face d → R) (e) :
    differential (fun _ => 1) (fun v => exteriorWeight x v * f v) e =
      exteriorWeight x e * differential x f e := by
  induction d with
  | zero => simp [differential,exteriorWeight]
  | succ d ih =>
    rcases e with ⟨b,e⟩
    cases b <;> simp [exteriorWeight,differential,ih,mul_assoc,differential_mul]; ring

theorem bit_erase_other {d : ℕ} (j k : Fin d) (hk : k ≠ j) (e : Face d) :
    bit (erase j e) k = bit e k := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    rcases e with ⟨b,e⟩
    revert hk
    refine Fin.cases ?_ (fun i => ?_) j <;> refine Fin.cases ?_ (fun l => ?_) k <;>
      simp [erase,bit]
    exact fun h => ih i l h e

theorem size_erase {d : ℕ} (j : Fin d) (e : Face d) (he : bit e j = true) :
    size (erase j e) + 1 = size e := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ d ih =>
    rcases e with ⟨b,e⟩; cases b <;> revert he <;>
      refine Fin.cases ?_ (fun k => ?_) j <;> simp [erase,bit,size]
    · exact ih k e
    · omega
    · intro h
      have := ih k e h
      omega

/-- At fixed total multidegree a, the basis vector e is present exactly when
its exterior index and the index of some ideal generator fit under a. -/
def Allowed {d : ℕ} (G : Finset (Exponent d)) (a : Exponent d) (e : Face d) : Prop :=
  ∃ g ∈ G, ∀ i, g i + (bit e i).toNat ≤ a i

def InStrand {d : ℕ} (G : Finset (Exponent d)) (a : Exponent d) (p : ℕ)
    (f : Face d → ℂ) : Prop :=
  ∀ e, f e ≠ 0 → size e = p ∧ Allowed G a e

theorem monomial_strand_exact_at {d : ℕ} (G : Finset (Exponent d)) (a : Exponent d)
    (j : Fin d) (high : ∀ g ∈ G, g j < a j) (p : ℕ) (f : Face d → ℂ)
    (hf : InStrand G a p f) (cycle : differential (fun _ => 1) f = 0) :
    ∃ u, InStrand G a (p+1) u ∧ differential (fun _ => 1) u = f := by
  refine ⟨insertExterior j f, ?_,?_⟩
  · intro e he
    obtain ⟨hb,hn⟩ := insert_support j f e he
    obtain ⟨hs,g,hg,allow⟩ := hf _ hn
    refine ⟨(size_erase _ _ hb).symm.trans (congrArg (·+1) hs),g,hg,fun k => ?_⟩
    by_cases h : k = j
    · subst k
      simpa [hb] using high g hg
    · simpa [bit_erase_other j k h] using allow k
  · funext e
    have H := contraction_identity (fun _ => 1) j f e
    rw [cycle] at H
    have hz : insertExterior j (0 : Face d → ℂ) e = 0 := by
      simpa using insert_mul j 0 (fun _ => (0:ℂ)) e
    simpa [hz] using H

/-- An explicit finite bound for all multidegrees with nonzero Koszul
homology of a monomial ideal. -/
theorem monomial_strand_exact {d : ℕ} (G : Finset (Exponent d)) (a : Exponent d)
    (high : (∑ j : Fin d, G.sup (fun g => g j)) < ∑ j, a j) (p : ℕ) (f : Face d → ℂ)
    (hf : InStrand G a p f) (cycle : differential (fun _ => 1) f = 0) :
    ∃ u, InStrand G a (p+1) u ∧ differential (fun _ => 1) u = f := by
  have ex : ∃ j, G.sup (fun g => g j) < a j := by
    by_contra! hn
    exact (not_le.mpr high) (Finset.sum_le_sum fun j _ => hn j)
  obtain ⟨j,hj⟩ := ex
  exact monomial_strand_exact_at G a j (fun g hg => (Finset.le_sup hg).trans_lt hj)
    p f hf cycle

#print axioms differential_twist
#print axioms monomial_strand_exact
#print axioms differential_sq
#print axioms contraction_identity
end ADMath.KoszulStrands
