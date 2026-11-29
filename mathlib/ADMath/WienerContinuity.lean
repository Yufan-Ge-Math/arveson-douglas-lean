import ADMath.WienerHolomorphic

/-! Operator-norm continuity of a polynomial matrix family in a fixed
weighted Wiener chart (Lemma 3.5). -/
noncomputable section
open scoped BigOperators
namespace ADMath.WienerContinuity
open ADMath.WienerCones

variable {s r n : ℕ} {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin n → ℝ}

def singleColumn (j : Fin n) (b : Index s r) (k : Fin n) : Index s r →₀ ℂ :=
  if k=j then Finsupp.single b 1 else 0

private theorem basis_monomial
    (hρ : ∀ i, 0 < ρ i) (hκ : ∀ l, 0 < κ l) (hτ : ∀ j, 0 < τ j)
    (j : Fin n) (b : Index s r) (δ : Exp s) (k : Fin n) (c : ℂ) :
    polynomialMap hρ hκ hτ (singleColumn j b) (monomial ρ τ (δ,k) c) =
      if k = j then monomial ρ κ (shift δ b) c else 0 := by
  classical
  rw [polynomialMap_monomial]
  by_cases h : k=j
  · subst j; simp [singleColumn, Finsupp.support_single_ne_zero _ (one_ne_zero : (1:ℂ) ≠ 0)]
  · simp [singleColumn,h]

theorem polynomialMap_expand (hρ : ∀ i, 0 < ρ i) (hκ : ∀ l, 0 < κ l) (hτ : ∀ j, 0 < τ j)
    (P : Fin n → Index s r →₀ ℂ) (S : Fin n → Finset (Index s r)) (hs : ∀ j, (P j).support ⊆ S j) :
    polynomialMap hρ hκ hτ P =
      ∑ j, ∑ b ∈ S j, P j b • polynomialMap hρ hκ hτ (singleColumn j b) := by
  classical
  apply ADMath.WienerHolomorphic.maps_ext_monomials hρ hτ
  rintro ⟨δ,k⟩ c
  rw [polynomialMap_monomial]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, basis_monomial,
    smul_ite, smul_zero]
  rw [Finset.sum_eq_single k]
  rotate_left
  · intro j _ hj
    simp [Ne.symm hj]
  · simp
  simp only [if_pos rfl]
  calc
    _ = ∑ b ∈ S k, monomial ρ κ (shift δ b) (c * P k b) := by
      apply Finset.sum_subset (hs k)
      intro b _ hb
      have hzero : (P k) b = 0 := not_ne_iff.mp (fun h => hb (Finsupp.mem_support_iff.mpr h))
      simp [hzero, monomial]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      unfold monomial
      rw [← lp.single_smul, smul_eq_mul]
      congr 1
      ring

/-- Finite coefficient support is uniform in the parameter, as occurs
for matrices of bounded total degree in a fixed number of variables. -/
theorem continuous_polynomialMap {T : Type*} [TopologicalSpace T]
    (hρ : ∀ i, 0 < ρ i) (hκ : ∀ l, 0 < κ l) (hτ : ∀ j, 0 < τ j)
    (P : T → Fin n → Index s r →₀ ℂ) (S : Fin n → Finset (Index s r))
    (hs : ∀ t j, (P t j).support ⊆ S j)
    (hc : ∀ j b, b ∈ S j → Continuous (fun t => P t j b)) :
    Continuous (fun t => polynomialMap hρ hκ hτ (P t)) := by
  simp_rw [fun t => polynomialMap_expand hρ hκ hτ (P t) S (hs t)]
  exact continuous_finset_sum _ (fun j _ => continuous_finset_sum _ (fun b hb =>
    (hc j b hb).smul continuous_const))

#print axioms polynomialMap_expand
#print axioms continuous_polynomialMap
end ADMath.WienerContinuity
