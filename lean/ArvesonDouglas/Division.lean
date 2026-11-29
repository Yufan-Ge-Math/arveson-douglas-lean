import Std

/-!
# Contraction inversion and the division remainder

The relation `near k x y` represents distance at most 2^(-k). Integer
indices cover all distances. The scale loses one level under addition
of distances, as in an ordinary normed space. The results below prove
the contraction step used in the weighted coefficient norm and the
recovery of an element in the formal image from its division remainder.
-/

namespace ArvesonDouglas.Division

universe u v

structure CompleteScale (X : Type u) where
  near : Int → X → X → Prop
  refl : ∀ k x, near k x x
  symm : ∀ {k x y}, near k x y → near k y x
  weaken : ∀ {i j x y}, i ≤ j → near j x y → near i x y
  triangle : ∀ {k x y z}, near (k + 1) x y → near (k + 1) y z → near k x z
  bounded : ∀ x y, ∃ k, near k x y
  separated : ∀ {x y}, (∀ k, near k x y) → x = y
  complete : ∀ s : Nat → X,
    (∀ k, ∃ N : Nat, ∀ n m, N ≤ n → N ≤ m → near k (s n) (s m)) →
    ∃ x, ∀ k, ∃ N : Nat, ∀ n, N ≤ n → near k (s n) x

def orbit {X : Type u} (T : X → X) (x : X) : Nat → X
  | 0 => x
  | n + 1 => T (orbit T x n)

theorem orbit_add {X : Type u} (T : X → X) (x : X) (n m : Nat) :
    orbit T x (n + m) = orbit T (orbit T x n) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg T ih

theorem orbit_gain {X : Type u} (D : CompleteScale X) (T : X → X)
    (gain : ∀ {k x y}, D.near k x y → D.near (k + 1) (T x) (T y))
    {k : Int} {x y : X} (h : D.near k x y) (n : Nat) :
    D.near (k + (n : Int)) (orbit T x n) (orbit T y n) := by
  induction n with
  | zero => simpa [orbit] using h
  | succ n ih =>
    simpa only [orbit, Int.natCast_succ, Int.add_assoc] using gain ih

theorem orbit_ball {X : Type u} (D : CompleteScale X) (T : X → X)
    (gain : ∀ {k x y}, D.near k x y → D.near (k + 1) (T x) (T y))
    {k : Int} {x : X} (h : D.near k x (T x)) (n : Nat) :
    D.near (k - 1) x (orbit T x n) := by
  induction n with
  | zero => exact D.refl _ _
  | succ n ih =>
    apply D.triangle (y := T x)
    · simpa using h
    · simpa only [orbit] using gain ih

private theorem level_exists (i k : Int) : ∃ N : Nat, i ≤ k + (N : Int) := by
  exact ⟨(i - k).toNat, by omega⟩

/-- A map that halves distances has a fixed point. The estimate at an
initial iterate bounds the distance to the solution with loss of two
dyadic levels. This deliberately allows a factor four. -/
theorem fixedPoint_near {X : Type u} (D : CompleteScale X) (T : X → X)
    (gain : ∀ {k x y}, D.near k x y → D.near (k + 1) (T x) (T y))
    {k : Int} {x : X} (first : D.near k x (T x)) :
    ∃ z, T z = z ∧ D.near (k - 2) x z := by
  let s := orbit T x
  have tail (i : Int) : ∃ N : Nat, ∀ n m, N ≤ n → n ≤ m → D.near i (s n) (s m) := by
    obtain ⟨N, hN⟩ := level_exists i (k - 1)
    refine ⟨N, ?_⟩
    intro n m hn hnm
    have family := orbit_gain D T gain (orbit_ball D T gain first (m - n)) n
    have indices : m - n + n = m := by omega
    rw [← orbit_add, indices] at family
    exact D.weaken (by omega) family
  have cauchy : ∀ i, ∃ N : Nat, ∀ n m, N ≤ n → N ≤ m → D.near i (s n) (s m) := by
    intro i
    obtain ⟨N, hN⟩ := tail i
    refine ⟨N, ?_⟩
    intro n m hn hm
    by_cases h : n ≤ m
    · exact hN n m hn h
    · exact D.symm (hN m n hm (by omega))
  obtain ⟨z, limit⟩ := D.complete s cauchy
  refine ⟨z, D.separated ?_, ?_⟩
  · intro i
    obtain ⟨N, hN⟩ := limit (i + 1)
    apply D.triangle (y := s (N + 1))
    · have h := gain (hN N (by omega))
      exact D.symm (D.weaken (by omega) h)
    · exact hN (N + 1) (by omega)
  · obtain ⟨N, hN⟩ := limit (k - 1)
    apply D.triangle (y := s N)
    · simpa only [show k - 2 + 1 = k - 1 by omega] using orbit_ball D T gain first N
    · simpa only [show k - 2 + 1 = k - 1 by omega] using hN N (by omega)

theorem fixedPoint_unique {X : Type u} (D : CompleteScale X) (T : X → X)
    (gain : ∀ {k x y}, D.near k x y → D.near (k + 1) (T x) (T y))
    {x y : X} (hx : T x = x) (hy : T y = y) : x = y := by
  obtain ⟨k, start⟩ := D.bounded x y
  have h (n : Nat) : D.near (k + (n : Int)) x y := by
    induction n with
    | zero => simpa using start
    | succ n ih =>
      simpa only [Int.natCast_succ, Int.add_assoc, hx, hy] using gain ih
  apply D.separated
  intro i
  obtain ⟨n, hn⟩ := level_exists i k
  exact D.weaken hn (h n)

/-- Data supplied by cone division on one fixed polydisc. Here X is
the output coefficient space, Y the input coefficient space, B the
matrix of polynomial multipliers, and P the cone-complement remainder.
The contraction gain is the weighted tail estimate. -/
structure ChartDivision (X : Type u) (Y : Type v) (D : CompleteScale X) where
  zero : X
  add : X → X → X
  sub : X → X → X
  add_zero : ∀ x, add x zero = x
  sub_zero : ∀ x, sub x zero = x
  sub_add_cancel : ∀ f e, add (sub f e) e = f
  sub_nonexpansive : ∀ {k u v}, D.near k u v → ∀ f, D.near k (sub f u) (sub f v)
  E : X → X
  E_zero : E zero = zero
  gain : ∀ {k u v}, D.near k u v → D.near (k + 1) (E u) (E v)
  B : Y → X
  L : X → Y
  P : X → X
  formal : X → Prop
  outside : X → Prop
  decompose : ∀ s, add s (E s) = add (B (L s)) (P s)
  range_formal : ∀ u, formal (B u)
  subtract_range : ∀ {u r}, formal (add (B u) r) → formal r
  remainder_outside : ∀ s, outside (P s)
  initial_term : ∀ {r}, formal r → outside r → r = zero

/-- Formal image membership gives a corrected series and a genuine
Banach-space lift. The corrected series stays controlled at every
input scale with a loss of two dyadic levels. -/
theorem division_with_bound {X : Type u} {Y : Type v} {D : CompleteScale X}
    (A : ChartDivision X Y D) {k : Int} {f : X}
    (size : D.near k A.zero f) (member : A.formal f) :
    ∃ s, D.near (k - 2) A.zero s ∧ A.B (A.L s) = f := by
  let T := fun s => A.sub f (A.E s)
  have contraction : ∀ {j x y}, D.near j x y → D.near (j + 1) (T x) (T y) := by
    intro j x y h
    exact A.sub_nonexpansive (A.gain h) f
  have first : D.near k A.zero (T A.zero) := by simpa [T, A.E_zero, A.sub_zero] using size
  obtain ⟨s, hs, bound⟩ := fixedPoint_near D T contraction first
  have eqf : A.add s (A.E s) = f := by
    have identify := A.sub_add_cancel f (A.E s)
    change A.sub f (A.E s) = s at hs
    rwa [hs] at identify
  have hdec : f = A.add (A.B (A.L s)) (A.P s) := eqf.symm.trans (A.decompose s)
  have memR : A.formal (A.P s) := A.subtract_range (hdec ▸ member)
  have zeroR := A.initial_term memR (A.remainder_outside s)
  refine ⟨s, bound, ?_⟩
  simpa only [zeroR, A.add_zero] using hdec.symm

theorem formal_iff_range {X : Type u} {Y : Type v} {D : CompleteScale X}
    (A : ChartDivision X Y D) (f : X) :
    A.formal f ↔ ∃ u, A.B u = f := by
  constructor
  · intro h
    obtain ⟨k, size⟩ := D.bounded A.zero f
    obtain ⟨s, _, lift⟩ := division_with_bound A size h
    exact ⟨A.L s, lift⟩
  · rintro ⟨u, rfl⟩
    exact A.range_formal u

/-- A degreewise bound for the explicit polynomial lift L converts the
bound on corrected coefficients into a bound for a lift of f. -/
theorem bounded_lifting {X : Type u} {Y : Type v} {D : CompleteScale X}
    (A : ChartDivision X Y D) (nearY : Int → Y → Y → Prop) (zeroY : Y) (loss : Int)
    (boundL : ∀ {j s}, D.near j A.zero s → nearY (j - loss) zeroY (A.L s))
    {k : Int} {f : X} (size : D.near k A.zero f) (member : A.formal f) :
    ∃ u, A.B u = f ∧ nearY (k - 2 - loss) zeroY u := by
  obtain ⟨s, estimate, lift⟩ := division_with_bound A size member
  exact ⟨A.L s, lift, boundL estimate⟩

end ArvesonDouglas.Division

