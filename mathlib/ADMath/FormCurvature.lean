import ADMath.ProjectiveCurvature
import Mathlib.Data.Finset.Powerset

/-! The pointwise curvature count for forms of positive antiholomorphic degree. -/
noncomputable section
namespace ADMath.FormCurvature
open ProjectiveCurvature
open scoped BigOperators

theorem incidence {s : ℕ} (q : ℕ) (e : Finset (Fin s) → ℝ) :
    (∑ K : Finset (Fin s), ∑ i : Fin s, if K.card=q ∧ i∉K then e (insert i K) else 0) =
    ((q:ℝ)+1) * ∑ J : Finset (Fin s), if J.card=q+1 then e J else 0 := by
  classical
  let S := Finset.univ.filter (fun p : Finset (Fin s) × Fin s => p.1.card=q ∧ p.2∉p.1)
  let T := Finset.univ.filter (fun p : Finset (Fin s) × Fin s => p.1.card=q+1 ∧ p.2∈p.1)
  have I : (∑ p ∈ S, e (insert p.2 p.1)) = ∑ p ∈ T, e p.1 := by
    refine Finset.sum_bij' (fun p _ => (insert p.2 p.1,p.2)) (fun p _ => (p.1.erase p.2,p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨_,h,hn⟩ := Finset.mem_filter.mp hp
      simp [T,Finset.card_insert_of_not_mem hn,h]
    · intro p hp
      obtain ⟨_,h,hm⟩ := Finset.mem_filter.mp hp
      simp [S, Finset.card_erase_of_mem hm,h]
    · intro p hp
      obtain ⟨_,_,hn⟩ := Finset.mem_filter.mp hp
      simp [Finset.erase_insert hn]
    · intro p hp
      obtain ⟨_,_,hm⟩ := Finset.mem_filter.mp hp
      simp [Finset.insert_erase hm]
    · intro _ _; rfl
  have counts (J : Finset (Fin s)) :
      (∑ i : Fin s, if J.card=q+1 ∧ i∈J then e J else 0) =
      ((q:ℝ)+1) * (if J.card=q+1 then e J else 0) := by
    by_cases h : J.card=q+1
    · simp [h]
    · simp [h]
  simpa only [S,T,Finset.sum_filter,Fintype.sum_prod_type,counts,Finset.mul_sum] using I

abbrev Form (s r : ℕ) := Finset (Fin s) → Fin r → ℂ

def energy {s r : ℕ} (q : ℕ) (u : Form s r) : ℝ :=
  ∑ J : Finset (Fin s), if J.card=q then ∑ l, ‖u J l‖^2 else 0

def part {s r : ℕ} (q : ℕ) (u : Form s r) (K : Finset (Fin s)) (a : Fin s × Fin r) : ℂ :=
  if K.card=q ∧ a.1∉K then
    (-1:ℂ) ^ (K.filter (fun i => i < a.1)).card * u (insert a.1 K) a.2 else 0

theorem count_parts {s r : ℕ} (q : ℕ) (u : Form s r) :
    (∑ K : Finset (Fin s), ∑ a, ‖part q u K a‖^2) = ((q:ℝ)+1)*energy (q+1) u := by
  rw [energy, ← incidence]
  apply Finset.sum_congr rfl
  intro K _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : K.card=q ∧ i∉K <;> simp [part,h,norm_mul,norm_pow]

/-- Pointwise signed component expression of the curvature form in §4.
The equality to the differential-operator term of the global Bochner identity
is not assumed in this statement. -/
theorem critical_form_bound (s t r d : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ F : Frame s t r, IsOrthonormalFrame F →
      ∀ (q : ℕ) (u : Form s r), (((q:ℝ)+1)*n/2)*energy (q+1) u ≤
        ∑ K : Finset (Fin s), twistedForm (n-d) (R/Real.sqrt n) F (part q u K) := by
  obtain ⟨R,hR,N,H⟩ := critical_scale_nakano s t r d
  refine ⟨R,hR,N,?_⟩
  intro n hn F hF q u
  calc
    _ = ((n:ℝ)/2) * (((q:ℝ)+1)*energy (q+1) u) := by ring
    _ = _ := by rw [← count_parts,Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun K _ => H n hn F hF (part q u K)

#print axioms incidence
#print axioms critical_form_bound
end ADMath.FormCurvature
