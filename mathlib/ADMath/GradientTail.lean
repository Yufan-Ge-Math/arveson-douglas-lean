import ADMath.PolynomialBlocks

/-! Euler's identity gives an explicit bound for every omitted low degree. -/
noncomputable section
open MvPolynomial
namespace ADMath.GradientTail
open PolynomialBlocks

private def pairLeft {d : ℕ} (h : Poly d) : Poly d →+ ℂ where
  toFun f := daPair f h
  map_zero' := by simp [daPair]
  map_add' f g := daPair_add_left f g h

theorem fischer_gradient_identity {d n : ℕ} {h : Poly d} (hh : h.IsHomogeneous (n+1)) :
    (∑ i : Fin d, fischerSq (pderiv i h)) = ((n:ℝ)+1) * fischerSq h := by
  classical
  let N := n+1
  have step (i : Fin d) : daPair (pderiv i h) (pderiv i h) =
      (N:ℂ) * daPair (X i * pderiv i h) h := by
    nth_rw 2 [derivative_eq_scaled_backward i hh]
    rw [pair_smul_right,daPair_coordinate_backward]
    simp [N]
  have all : (∑ i : Fin d, daPair (pderiv i h) (pderiv i h)) =
      (N:ℂ)^2 * daPair h h := by
    simp_rw [step]
    rw [← Finset.mul_sum]
    have he := congrArg (pairLeft h) hh.sum_X_mul_pderiv
    rw [map_sum,map_nsmul] at he
    change (∑ i, daPair (X i * pderiv i h) h) = N • daPair h h at he
    rw [he,nsmul_eq_mul,pow_two,mul_assoc]
  have normEq (f : Poly d) : daPair f f = ((daNorm f^2 : ℝ) : ℂ) := by
    rw [daPair_self,daNorm_sq]
  simp_rw [normEq] at all
  have energy : (∑ i, daNorm (pderiv i h)^2) = ((N:ℝ)^2) * daNorm h^2 := by
    exact_mod_cast all
  have der (i : Fin d) : (pderiv i h).IsHomogeneous n := by simpa using hh.pderiv (i := i)
  simp_rw [fun i => fischerSq_eq (der i)]
  rw [← Finset.sum_mul,energy,fischerSq_eq hh,Nat.factorial_succ]
  push_cast
  simp [N]
  ring

def TailEstimate {d : ℕ} (I : Ideal (Poly d)) (K : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, K ≤ n → ∀ h : Poly d, h ∈ I → h.IsHomogeneous (n+1) →
    ∃ v : Fin d → Poly d, (∀ i, v i ∈ I ∧ (v i).IsHomogeneous n) ∧
      (∑ i, fischerSq (pderiv i h - v i)) ≤ C * fischerSq h

theorem gradientEstimate_of_tail {d K : ℕ} {I : Ideal (Poly d)} (tail : TailEstimate I K) :
    GradientEstimate I := by
  obtain ⟨C,hC,bound⟩ := tail
  refine ⟨max C K,hC.trans (le_max_left ..),?_⟩
  intro n h hI hh
  have hn : 0 ≤ fischerSq h := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)
  by_cases hk : K ≤ n
  · obtain ⟨v,hv,H⟩ := bound n hk h hI hh
    exact ⟨v,hv,H.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn)⟩
  · refine ⟨0,fun _ => ⟨I.zero_mem,isHomogeneous_zero _ _ _⟩,?_⟩
    simp only [Pi.zero_apply,sub_zero,fischer_gradient_identity hh]
    have hs : (n:ℝ)+1 ≤ K := by exact_mod_cast (show n+1 ≤ K by omega)
    exact mul_le_mul_of_nonneg_right (hs.trans (le_max_right ..)) hn

#print axioms fischer_gradient_identity
#print axioms gradientEstimate_of_tail
end ADMath.GradientTail
