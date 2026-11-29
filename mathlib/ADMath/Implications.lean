import ADMath.Statement
import ADMath.Endpoint
import Mathlib.Tactic.NoncommRing

noncomputable section
namespace ADMath

/-- The compression identity (N is the second free multiplier's adjoint).
The relation PMP = PM holds when the kernel of P is invariant under M. -/
theorem compression_identity {A : Type*} [Ring A] (P M N : A)
    (hP : P * P = P) (hM : P * M * P = P * M) :
    (P * M * P) * (P * N * P) - (P * N * P) * (P * M * P) =
      P * (M * N - N * M) * P + P * N * (1 - P) * M * P := by
  have h₁ : (P * M * P) * (P * N * P) = P * (M * N) * P := by
    calc
      (P * M * P) * (P * N * P) = (P * M) * (P * N * P) := by rw [hM]
      _ = (P * M * P) * N * P := by noncomm_ring
      _ = P * (M * N) * P := by rw [hM]; noncomm_ring
  have h₂ : (P * N * P) * (P * M * P) = P * N * P * M * P := by
    calc
      (P * N * P) * (P * M * P) = P * N * (P * P) * M * P := by noncomm_ring
      _ = P * N * P * M * P := by rw [hP]
  rw [h₁, h₂]
  noncomm_ring

theorem strongSchatten_of_weakEndpoint {d m : ℕ} {I : Ideal (Poly d)}
    {R : Fin d → Poly d → Poly d} (hm : 0 < m)
    (h : WeakEndpoint m I R) {p : ℝ} (hp : (m : ℝ) < p) : StrongSchatten p I R := by
  intro i j
  obtain ⟨C, hC, hA⟩ := h i j
  let e : ℕ → ℝ := fun k => C * ((k:ℝ) + 1) ^ (-1 / (m:ℝ))
  have epos (k : ℕ) : 0 ≤ e k :=
    mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  refine ⟨e, epos, ?_, hA⟩
  exact summable_rpow_of_endpoint e (Nat.cast_pos.mpr hm) hp hC epos (fun _ => le_rfl)

/-- Only the endpoint-to-strong implication. Its premise is a separate open
formalization obligation about concrete polynomial quotients. -/
theorem conjecture_of_endpoint (h : UniversalEndpoint) : HomogeneousArvesonDouglas := by
  intro d m I hm hI hg hd
  obtain ⟨R, hR, hbound⟩ := h d m I hm hI hg hd
  exact ⟨R, hR, fun _ hp => strongSchatten_of_weakEndpoint hm hbound hp⟩

#print axioms compression_identity
#print axioms strongSchatten_of_weakEndpoint
#print axioms conjecture_of_endpoint

end ADMath
