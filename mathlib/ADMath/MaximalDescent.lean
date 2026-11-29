import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-! Quantitative correction on the graphs of differentials. Membership of
(u,v) means u belongs to the domain and its distributional image is v.
No total vertical map on L² is needed. -/
namespace ADMath.MaximalDescent
variable {E : ℕ → ℕ → Type*} [∀ j q, NormedAddCommGroup (E j q)]
variable {A : Type*} [AddCommGroup A]

structure Complex (E : ℕ → ℕ → Type*) [∀ j q, NormedAddCommGroup (E j q)]
    (A : Type*) [AddCommGroup A] where
  graph (j q : ℕ) : AddSubgroup (E j q × E j (q+1))
  d (j q : ℕ) : E (j+1) q →+ E j q
  aug : E 0 0 →+ A
  square (j q : ℕ) (w : E (j+2) q) : d j q (d (j+1) q w) = 0
  aug_d (w : E 1 0) : aug (d 0 0 w) = 0
  maps_graph (j q : ℕ) {u : E (j+1) q} {v : E (j+1) (q+1)} :
    (u,v) ∈ graph (j+1) q → (d j q u,d j (q+1) v) ∈ graph j q
  contract (j q : ℕ) (w : E (j+1) q) : ‖d j q w‖ ≤ ‖w‖

theorem correct (D : Complex E A) {t K : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (N : ℕ)
    (solve : ∀ j < N, ∀ x : E (j+1) (j+1), (x,0) ∈ D.graph (j+1) (j+1) →
      ∃ w : E (j+1) j, (w,x) ∈ D.graph (j+1) j ∧ ‖w‖ ≤ K/t*‖x‖)
    (v : (j : ℕ) → E j j) (B : ℝ) (hB : 0 ≤ B)
    (bound : ∀ j ≤ N, ‖v j‖ ≤ B*t^j)
    (overlap : ∀ j < N, (v j,D.d j (j+1) (v (j+1))) ∈ D.graph j j)
    (top : (v N,0) ∈ D.graph N N) :
    ∃ u : E 0 0, (u,0) ∈ D.graph 0 0 ∧ D.aug u = D.aug (v 0) ∧ ‖u‖ ≤ (1+K)^N*B := by
  classical
  induction N generalizing v B with
  | zero => exact ⟨v 0,top,rfl,by simpa using bound 0 le_rfl⟩
  | succ n ih =>
    obtain ⟨w,hw,cost⟩ := solve n (Nat.lt_succ_self n) (v (n+1)) top
    let a := Function.update v n (v n-D.d n n w)
    have atN : a n = v n-D.d n n w := Function.update_self ..
    have before (j : ℕ) (hj : j ≠ n) : a j = v j := Function.update_of_ne hj ..
    have closed : (a n,0) ∈ D.graph n n := by
      have diff := (D.graph n n).sub_mem (overlap n (Nat.lt_succ_self n)) (D.maps_graph n n hw)
      simpa only [atN,Prod.mk_sub_mk,sub_self] using diff
    have rel (j : ℕ) (hj : j < n) : (a j,D.d j (j+1) (a (j+1))) ∈ D.graph j j := by
      rw [before j (Nat.ne_of_lt hj)]
      by_cases h : j+1 = n
      · subst n; rw [atN,map_sub,D.square,sub_zero]; exact overlap j (by omega)
      · rw [before _ h]; exact overlap j (by omega)
    have scaled : ‖w‖ ≤ K*(B*t^n) := calc
      _ ≤ K/t * ‖v (n+1)‖ := cost
      _ ≤ K/t * (B*t^(n+1)) := mul_le_mul_of_nonneg_left (bound _ (by omega)) (div_nonneg hK ht.le)
      _ = _ := by rw [pow_succ]; field_simp; ring
    have normBound (j : ℕ) (hj : j ≤ n) : ‖a j‖ ≤ ((1+K)*B)*t^j := by
      have nn := mul_nonneg hB (pow_nonneg ht.le j)
      by_cases eqn : j = n
      · subst j; rw [atN]
        calc
          _ ≤ ‖v n‖ + ‖D.d n n w‖ := norm_sub_le _ _
          _ ≤ B*t^n + K*(B*t^n) := add_le_add (bound _ (by omega)) ((D.contract ..).trans scaled)
          _ = _ := by ring
      · rw [before _ eqn]
        calc
          _ ≤ B*t^j := bound _ (by omega)
          _ ≤ B*t^j + K*(B*t^j) := le_add_of_nonneg_right (mul_nonneg hK nn)
          _ = _ := by ring
    obtain ⟨u,hu,aug,nb⟩ := ih (fun j hj => solve j (by omega)) a ((1+K)*B)
      (mul_nonneg (by linarith) hB) normBound rel closed
    refine ⟨u,hu,?_,nb.trans_eq (by rw [pow_succ]; ring)⟩
    rw [aug]
    by_cases eqn : n = 0
    · subst n; rw [atN,map_sub,D.aug_d,sub_zero]
    · rw [before 0 (Ne.symm eqn)]

#print axioms correct
end ADMath.MaximalDescent
