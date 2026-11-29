import ADMath.KahlerChern
import ADMath.FormCurvature

/-! The Chern curvature action on the antiholomorphic exterior factor of
a top-holomorphic-degree form, in the increasing-subset basis. -/
noncomputable section
open scoped ContDiff
open scoped BigOperators ComplexConjugate
open ADMath.ProjectiveCurvature ADMath.KahlerChern ADMath.FormCurvature
namespace ADMath.KahlerForm

variable {s q t : ℕ}
abbrev Face (s : ℕ) := Finset (Fin s)
abbrev Section (s q : ℕ) := Face s → Fin q → Z s → ℂ

def sign (K : Face s) (i : Fin s) : ℂ := (-1 : ℂ) ^ (K.filter (fun j => j < i)).card

/-- Exterior multiplication by the jth antiholomorphic covector. -/
def create (j : Fin s) (v : Face s → ℂ) (J : Face s) : ℂ :=
  if j∈J then sign (J.erase j) j * v (J.erase j) else 0

/-- Interior multiplication on the (p+1)-form part. -/
def reduce (p : ℕ) (j : Fin s) (v : Face s → ℂ) (K : Face s) : ℂ :=
  if K.card=p ∧ j∉K then sign K j * v (insert j K) else 0

/-- Exterior multiplication is adjoint to signed contraction in the
orthonormal increasing-subset basis, including the degree projection. -/
theorem create_pair (p : ℕ) (j : Fin s) (v w : Face s → ℂ) :
    (∑ J : Face s, if J.card=p+1 then create j v J * conj (w J) else 0) =
      ∑ K : Face s, v K * conj (reduce p j w K) := by
  classical
  let A := Finset.univ.filter (fun J : Face s => J.card=p+1 ∧ j∈J)
  let B := Finset.univ.filter (fun K : Face s => K.card=p ∧ j∉K)
  have h : (∑ J ∈ A, sign (J.erase j) j * v (J.erase j) * conj (w J)) =
      ∑ K ∈ B, v K * conj (sign K j * w (insert j K)) := by
    refine Finset.sum_bij' (fun J _ => J.erase j) (fun K _ => insert j K) ?_ ?_ ?_ ?_ ?_
    · intro J hJ
      obtain ⟨_,hc,hm⟩ := Finset.mem_filter.mp hJ
      simp [B,Finset.card_erase_of_mem hm,hc]
    · intro K hK
      obtain ⟨_,hc,hm⟩ := Finset.mem_filter.mp hK
      simp [A,Finset.card_insert_of_not_mem hm,hc]
    · intro J hJ
      exact Finset.insert_erase (Finset.mem_filter.mp hJ).2.2
    · intro K hK
      exact Finset.erase_insert (Finset.mem_filter.mp hK).2.2
    · intro J hJ
      simp [Finset.insert_erase (Finset.mem_filter.mp hJ).2.2,sign,mul_left_comm,mul_comm,mul_assoc]
  calc
    _ = ∑ J ∈ A, sign (J.erase j) j * v (J.erase j) * conj (w J) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro J _
      by_cases hc : J.card=p+1 <;> by_cases hm : j∈J <;> simp [create,hc,hm]
    _ = _ := h
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro K _
      by_cases hk : K.card=p ∧ j∉K <;> simp [reduce,hk]

def contracted (p : ℕ) (f : Section s q) (K : Face s) (i : Fin s) (u : Fin q) (z : Z s) : ℂ :=
  reduce p i (fun J => f J u z) K

private theorem contracted_smooth (p : ℕ) {f : Section s q} (hf : ∀ J u, ContDiff ℝ ∞ (f J u))
    (K : Face s) (i : Fin s) (u : Fin q) : ContDiff ℝ ∞ (contracted p f K i u) := by
  unfold contracted reduce
  by_cases h : K.card=p ∧ i∉K <;> simp only [h,if_true,if_false]
  · exact contDiff_const.mul (hf _ _)
  · exact contDiff_const

def coefficient (H : Metric s q) (p : ℕ) (f : Section s q) (i j : Fin s)
    (u : Fin q) (K : Face s) : ℂ :=
  nabla H i (nablaBar j (contracted p f K i)) u 0 -
  nablaBar j (nabla H i (contracted p f K i)) u 0

/-- Pair each term eⱼ [∇′ᵢ,∇″ⱼ] ιᵢ of the top curvature action against the
degree-(p+1) part of f in the centered unitary frame. -/
def exteriorForm (H : Metric s q) (p : ℕ) (f : Section s q) : ℝ :=
  (∑ b : Fin s × Fin q, ∑ i : Fin s, ∑ J : Face s, if J.card=p+1 then
    create b.1 (coefficient H p f i b.1 b.2) J * conj (f J b.2 0) else 0).re

theorem exteriorForm_eq (H : Metric s q) (p : ℕ) (f : Section s q) :
    exteriorForm H p f = ∑ K : Face s, commutatorForm H (contracted p f K) := by
  unfold exteriorForm commutatorForm
  simp_rw [create_pair]
  rw [← Complex.re_sum]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  rfl

/-- The actual local exterior curvature pairing is the signed-component
quadratic form used in the degree-counting estimate. -/
theorem exteriorForm_twisted (k : ℕ) {r : ℝ} (hr : 0 < r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) (p : ℕ) (f : Section s q) (hf : ∀ J u, ContDiff ℝ ∞ (f J u)) :
    exteriorForm (twistedGram k r F) p f =
      ∑ K : Face s, twistedForm k r F (part p (fun J u => f J u 0) K) := by
  rw [exteriorForm_eq]
  apply Finset.sum_congr rfl
  intro K _
  exact commutatorForm_twisted k hr hF _ (contracted_smooth p hf K)

/-- At the critical scale the real part of the true local curvature action
dominates (p+1)n/2 times the squared norm of the (s,p+1) component. -/
theorem critical_exteriorForm (s t q d : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ F : Frame s t q, IsOrthonormalFrame F →
    ∀ (p : ℕ) (f : Section s q), (∀ J u, ContDiff ℝ ∞ (f J u)) →
    (((p:ℝ)+1)*n/2) * energy (p+1) (fun J u => f J u 0) ≤
      exteriorForm (twistedGram (n-d) (R/Real.sqrt n) F) p f := by
  obtain ⟨R,hR,N,hN⟩ := critical_form_bound s t q d
  refine ⟨R,hR,max N 1,?_⟩
  intro n hn F hF p f hf
  have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
  have hr : 0 < R/Real.sqrt n := div_pos hR (Real.sqrt_pos.mpr (by exact_mod_cast hn1))
  rw [exteriorForm_twisted _ hr hF p f hf]
  exact hN n ((le_max_left N 1).trans hn) F hF p _

#print axioms create_pair
#print axioms exteriorForm_twisted
#print axioms critical_exteriorForm
end ADMath.KahlerForm
