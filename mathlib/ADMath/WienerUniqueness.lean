import ADMath.WienerHolomorphic
import ADMath.CauchyRestriction
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

/-! Uniqueness of absolutely summable multivariate expansions on a polydisc. -/
noncomputable section
open Complex Metric Set
open scoped NNReal
namespace ADMath.WienerUniqueness
open WienerCones WienerHolomorphic

theorem scalar_unique (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
    (zero : ∀ w : ℂ, ‖w‖ < 1 → HasSum (fun n => a n * w^n) 0) (n : ℕ) : a n = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hr := p.le_radius_of_summable_norm (r := (1:ℝ≥0)) (by simpa [p] using ha)
  have hp : HasFPowerSeriesOnBall (0 : ℂ → ℂ) p 0 1 := by
    refine ⟨by simpa using hr, one_pos, ?_⟩
    intro w hw
    have hw' : ‖w‖ < 1 := by
      change w ∈ EMetric.ball 0 ((1:ℝ≥0):ENNReal) at hw
      rw [Metric.emetric_ball_nnreal] at hw
      simpa only [mem_ball,dist_zero_right,NNReal.coe_one] using hw
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Pi.zero_apply] using zero w hw'
  have H := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff n) hp.hasFPowerSeriesAt.eq_zero
  change (FormalMultilinearSeries.ofScalars ℂ a).coeff n = _ at H
  rw [FormalMultilinearSeries.coeff_ofScalars] at H
  exact H

private def headTail (s : ℕ) : Exp (s+1) ≃ ℕ × Exp s where
  toFun a := (a 0, fun j => a j.succ)
  invFun b := Fin.cons b.1 b.2
  left_inv a := by funext j; refine Fin.cases ?_ (fun l => ?_) j <;> simp
  right_inv a := by simp

theorem coefficients_unique {s : ℕ} (c : Exp s → ℂ) (hc : Summable (fun a => ‖c a‖))
    (zero : ∀ z : Chart s, (∀ j, ‖z j‖ < 1) → (∑' a, c a * character a z) = 0) :
    ∀ a, c a = 0 := by
  induction s with
  | zero =>
    intro a
    have H := zero Fin.elim0 (fun j => Fin.elim0 j)
    have h : ∀ b : Exp 0, b = a := fun b => funext (fun i => Fin.elim0 i)
    rw [tsum_eq_single a (by intro b hb; exact (hb (h b)).elim)] at H
    simpa [character] using H
  | succ s ih =>
    let e := headTail s
    let v := fun p : ℕ × Exp s => c (Fin.cons p.1 p.2)
    have hv : Summable (fun p => ‖v p‖) := e.symm.summable_iff.2 hc
    have fixed (n : ℕ) (z : Chart s) (hz : ∀ j, ‖z j‖ < 1) :
        (∑' b : Exp s, v (n,b) * character b z) = 0 := by
      let A := fun p : ℕ × Exp s => v p * character p.2 z
      have major (p : ℕ × Exp s) : ‖A p‖ ≤ ‖v p‖ := by
        rw [show ‖A p‖ = ‖v p‖ * ‖character p.2 z‖ from norm_mul _ _]
        exact mul_le_of_le_one_right (norm_nonneg _) (character_norm _ ((pi_norm_lt_iff one_pos).2 hz).le)
      have habs := Summable.of_nonneg_of_le (fun p => norm_nonneg (A p)) major hv
      let b := fun k => ∑' t : Exp s, A (k,t)
      have hb : Summable (fun k => ‖b k‖) :=
        Summable.of_nonneg_of_le (fun k => norm_nonneg (b k))
          (fun k => norm_tsum_le_tsum_norm (habs.prod_factor k)) habs.prod
      apply scalar_unique b hb _ n
      intro w hw
      let U := fun p : ℕ × Exp s => A p * w^p.1
      have hU : Summable U := (Summable.of_nonneg_of_le (fun p => norm_nonneg (U p))
        (fun p => show ‖U p‖ ≤ ‖A p‖ by
          rw [show ‖U p‖ = ‖A p‖ * ‖w ^ p.1‖ from norm_mul _ _, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw.le)) habs).of_norm
      have sum0 := zero (Fin.cons w z) (Fin.forall_fin_succ.mpr ⟨by simpa using hw, fun i => by simpa using hz i⟩)
      have reindex : (∑' p, U p) = ∑' a, c a * character a (Fin.cons w z) := by
        rw [← e.symm.tsum_eq (fun a => c a * character a (Fin.cons w z))]
        apply tsum_congr
        rintro ⟨k,t⟩
        change (c (Fin.cons k t) * character t z) * w ^ k = c (Fin.cons k t) * character (Fin.cons k t) (Fin.cons w z)
        have ch : character (Fin.cons k t) (Fin.cons w z) = w^k * character t z := by
          unfold character
          rw [Fin.prod_univ_succ]
          simp
        rw [ch]; ring
      have groupSum : ∀ k, (∑' t, U (k,t)) = b k * w^k := by
        intro k
        simp only [U, b, tsum_mul_right]
      have H := hU.prod.hasSum
      rw [← hU.tsum_prod, reindex, sum0] at H
      simpa only [groupSum] using H
    intro a
    have h := ih (fun b => v (a 0,b)) (hv.prod_factor (a 0)) (fixed (a 0)) (fun j => a j.succ)
    change c (e.symm (e a)) = 0 at h
    simpa using h

/-- Vanishing as an evaluated function on the entire open polydisc forces
every weighted coefficient to vanish, in every target component. -/
theorem evaluate_injective {s r : ℕ} {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ i, 0 < ρ i) (hκ : ∀ j, 0 < κ j) {f g : WienerCones.One (Index s r)}
    (eqv : ∀ z ∈ openPolydisc ρ, evaluate ρ κ f z = evaluate ρ κ g z) : f = g := by
  let u := f-g
  have izero (y : Chart s) (hy : ∀ l, ‖y l‖ < 1) (j : Fin r) : unitEval u j y = 0 := by
    let z : Chart s := fun l => y l * (ρ l : ℂ)
    have hz : normalize ρ z = y := by
      funext l
      have hp : (ρ l : ℂ) ≠ 0 := by exact_mod_cast (hρ l).ne'
      exact mul_div_cancel_right₀ _ hp
    have hzopen : z ∈ openPolydisc ρ := by
      change ‖normalize ρ z‖ < 1
      rw [hz]; exact (pi_norm_lt_iff one_pos).2 hy
    have hle := le_of_lt (show ‖normalize ρ z‖ < 1 from hzopen)
    have hv := congrFun (eqv z hzopen) j
    have hsub : evalCLM ρ κ z hle j u = 0 := by
      rw [show u = f-g from rfl, map_sub, evalCLM_apply, evalCLM_apply, hv, sub_self]
    rw [evalCLM_apply, evaluate, hz, div_eq_zero_iff] at hsub
    exact hsub.resolve_right (by exact_mod_cast (hκ j).ne')
  have hu (j : Fin r) : ∀ a, u (a,j) = 0 := by
    apply coefficients_unique (fun a => u (a,j))
    · exact (summable_norm u).comp_injective (fun a b => congrArg Prod.fst)
    · intro z hz
      have H := izero z hz j
      have hsum := summable_terms u j ((pi_norm_lt_iff one_pos).2 hz).le
      unfold unitEval at H
      rw [hsum.tsum_prod] at H
      simpa [term, tsum_fintype] using H
  apply sub_eq_zero.mp
  ext a
  exact hu a.2 a.1

#print axioms evaluate_injective
#print axioms scalar_unique
#print axioms coefficients_unique
end ADMath.WienerUniqueness
