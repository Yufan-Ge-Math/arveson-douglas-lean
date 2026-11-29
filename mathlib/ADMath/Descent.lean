import Mathlib.Analysis.Complex.Basic

/-!
# Downward correction along the diagonal of an augmented double complex

The diagonal entry in resolution degree j has form degree j. Horizontal
maps decrease resolution degree, vertical maps increase form degree.
An initial lift and its higher corrections are the given diagonal
cochain v. Its overlap equations and the closedness of its top entry
are explicit hypotheses. Solving one vertical equation at a time makes
the bottom entry closed while preserving its augmentation.

The additive vertical maps need not be bounded for the norms on the
spaces of smooth forms. Only a solution estimate for closed forms is
used. This lemma does not construct the cochains on a projective cover.
-/
namespace ADMath.Descent

variable {E : ℕ → ℕ → Type*} [∀ j q, NormedAddCommGroup (E j q)]
variable {A : Type*} [AddCommGroup A]

structure AugmentedComplex (E : ℕ → ℕ → Type*) [∀ j q, NormedAddCommGroup (E j q)]
    (A : Type*) [AddCommGroup A] where
  horizontal (j q : ℕ) : E (j+1) q →+ E j q
  vertical (j q : ℕ) : E j q →+ E j (q+1)
  augment : E 0 0 →+ A
  horizontal_sq (j q : ℕ) (x : E (j+2) q) :
    horizontal j q (horizontal (j+1) q x) = 0
  vertical_sq (j q : ℕ) (x : E j q) : vertical j (q+1) (vertical j q x) = 0
  commute (j q : ℕ) (x : E (j+1) q) :
    vertical j q (horizontal j q x) = horizontal j (q+1) (vertical (j+1) q x)
  augment_horizontal (x : E 1 0) : augment (horizontal 0 0 x) = 0
  horizontal_contract (j q : ℕ) (x : E (j+1) q) : ‖horizontal j q x‖ ≤ ‖x‖

/-- At the left end of a positive-length resolution, injectivity of the
last horizontal map on the form space implies the terminal closure
condition from its last overlap equation. -/
theorem terminal_closed_of_injective (D : AugmentedComplex E A) {n : ℕ}
    (v : E n n) (w : E (n+1) (n+1))
    (h : D.horizontal n (n+1) w = D.vertical n n v)
    (hinj : Function.Injective (D.horizontal n (n+2))) :
    D.vertical (n+1) (n+1) w = 0 := by
  apply hinj
  rw [← D.commute, h, D.vertical_sq, map_zero]

/-- With scale t and a vertical inverse bound K/t, input growth t^j at
level j yields a bottom lift with bound independent of t. The parameter
B can incorporate the norm of the prescribed augmented datum. -/
theorem downward_correction (D : AugmentedComplex E A) {t K : ℝ}
    (ht : 0 < t) (hK : 0 ≤ K) (N : ℕ)
    (solve : ∀ j < N, ∀ x : E (j+1) (j+1), D.vertical (j+1) (j+1) x = 0 →
      ∃ w : E (j+1) j, D.vertical (j+1) j w = x ∧ ‖w‖ ≤ K / t * ‖x‖)
    (v : (j : ℕ) → E j j) (B : ℝ) (hB : 0 ≤ B)
    (bound : ∀ j ≤ N, ‖v j‖ ≤ B * t^j)
    (overlap : ∀ j < N, D.horizontal j (j+1) (v (j+1)) = D.vertical j j (v j))
    (top : D.vertical N N (v N) = 0) :
    ∃ u : E 0 0, D.vertical 0 0 u = 0 ∧ D.augment u = D.augment (v 0) ∧
      ‖u‖ ≤ (1+K)^N * B := by
  classical
  induction N generalizing B v with
  | zero =>
    exact ⟨v 0, top, rfl, by simpa using bound 0 (Nat.le_refl 0)⟩
  | succ n ih =>
    obtain ⟨w, hw, hwNorm⟩ := solve n (Nat.lt_succ_self n) (v (n+1)) top
    let v' := Function.update v n (v n - D.horizontal n n w)
    have veq : v' n = v n - D.horizontal n n w := Function.update_self ..
    have vprev (j : ℕ) (hj : j ≠ n) : v' j = v j := Function.update_of_ne hj ..
    have vclosed : D.vertical n n (v' n) = 0 := by
      rw [veq, map_sub, D.commute, hw, overlap n (Nat.lt_succ_self n), sub_self]
    have vrel (j : ℕ) (hj : j < n) :
        D.horizontal j (j+1) (v' (j+1)) = D.vertical j j (v' j) := by
      rw [vprev j (Nat.ne_of_lt hj)]
      by_cases h : j+1 = n
      · subst n
        rw [veq, map_sub, D.horizontal_sq, sub_zero]
        exact overlap j (by omega)
      · rw [vprev _ h]
        exact overlap j (by omega)
    have hwScaled : ‖w‖ ≤ K * (B * t^n) := by
      calc
        _ ≤ K / t * ‖v (n+1)‖ := hwNorm
        _ ≤ K / t * (B * t^(n+1)) :=
          mul_le_mul_of_nonneg_left (bound _ (by omega)) (div_nonneg hK ht.le)
        _ = K * (B * t^n) := by rw [pow_succ]; field_simp; ring
    have vbound (j : ℕ) (hj : j ≤ n) : ‖v' j‖ ≤ ((1+K)*B) * t^j := by
      have hBpow : 0 ≤ B * t^j := mul_nonneg hB (pow_nonneg ht.le _)
      by_cases h : j = n
      · subst j
        rw [veq]
        calc
          _ ≤ ‖v n‖ + ‖D.horizontal n n w‖ := norm_sub_le _ _
          _ ≤ B * t^n + K * (B * t^n) :=
            add_le_add (bound _ (by omega)) ((D.horizontal_contract ..).trans hwScaled)
          _ = _ := by ring
      · rw [vprev j h]
        calc
          _ ≤ B * t^j := bound _ (by omega)
          _ ≤ B*t^j + K*(B*t^j) := le_add_of_nonneg_right (mul_nonneg hK hBpow)
          _ = _ := by ring
    obtain ⟨u, hu, hau, hnu⟩ := ih (fun j hj => solve j (by omega)) v'
      ((1+K)*B) (mul_nonneg (by linarith) hB) vbound vrel vclosed
    refine ⟨u, hu, ?_, ?_⟩
    · rw [hau]
      by_cases h : n = 0
      · subst n
        rw [veq, map_sub, D.augment_horizontal, sub_zero]
      · rw [vprev 0 (Ne.symm h)]
    · calc
        ‖u‖ ≤ (1 + K)^n * ((1 + K)*B) := hnu
        _ = _ := by rw [pow_succ]; ring

end ADMath.Descent

#print axioms ADMath.Descent.downward_correction
#print axioms ADMath.Descent.terminal_closed_of_injective
