import ADMath.CauchyReconstruction
import Mathlib.Analysis.Analytic.Constructions

/-! In finite complex dimension, the iterated scalar Cauchy integral
produces a genuine Fréchet Taylor series at each interior point. -/
noncomputable section
open Set Metric Filter
open scoped ENNReal NNReal BigOperators Topology
namespace ADMath.SeveralVariableAnalytic
open WienerCones WienerHolomorphic CauchyRestriction CauchyReconstruction
variable {s q : ℕ}

private def degree (a : Exp s) := ∑ i, a i
private abbrev Bucket (s n : ℕ) := ((@degree s) ⁻¹' {n})

private instance bucketFinite (s n : ℕ) : Finite (Bucket s n) := by
  let f (a : Bucket s n) (i : Fin s) : Fin (n+1) := ⟨a.val i,by
    have le := Finset.single_le_sum (f := a.val) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have he : degree a.val = n := a.property
    exact Nat.lt_succ_of_le (le.trans (le_of_eq he))⟩
  exact Finite.of_injective f (by intro a b e; ext i; exact congrArg Fin.val (congrFun e i))

private noncomputable instance bucketFintype (s n : ℕ) : Fintype (Bucket s n) := Fintype.ofFinite _

/-- One slot for each occurrence of each coordinate in a monomial. -/
private def slots {n : ℕ} (a : Bucket s n) : Fin n ≃ (Σ i : Fin s, Fin (a.val i)) :=
  Fintype.equivOfCardEq (by
    have he : degree a.val = n := a.property
    simpa [Fintype.card_sigma,degree] using he.symm)

private def monomial {n : ℕ} (a : Bucket s n) : ContinuousMultilinearMap ℂ (fun _ : Fin n => Chart s) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (R := ℂ) (slots a j).1)

private theorem monomial_diag {n : ℕ} (a : Bucket s n) (z : Chart s) :
    monomial a (fun _ => z) = character a.val z := by
  change (∏ j : Fin n, z (slots a j).1) = _
  rw [(slots a).prod_comp (fun h => z h.1),Fintype.prod_sigma]
  simp [character]

private theorem monomial_norm {n : ℕ} (a : Bucket s n) : ‖monomial a‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by norm_num : (0:ℝ) ≤ 1)
  intro v
  change ‖∏ j : Fin n, v j (slots a j).1‖ ≤ _
  rw [norm_prod,one_mul]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => norm_le_pi_norm _ _)

private def series (c : Exp s → ℂ) : FormalMultilinearSeries ℂ (Chart s) ℂ :=
  fun n => ∑ a : Bucket s n, c a.val • monomial a

private theorem series_diag (c : Exp s → ℂ) (n : ℕ) (z : Chart s) :
    series c n (fun _ => z) = ∑' a : Bucket s n, c a.val * character a.val z := by
  simp [series,ContinuousMultilinearMap.sum_apply,monomial_diag,tsum_fintype]

private theorem radius_bound (c : Exp s → ℂ) (r : ℝ≥0)
    (hs : Summable (fun a => ‖c a‖*(r:ℝ)^degree a)) : (r : ℝ≥0∞) ≤ (series c).radius := by
  let g := fun a => ‖c a‖*(r:ℝ)^degree a
  apply (series c).le_radius_of_bound (∑' a, g a)
  intro n
  have hnorm (a : Bucket s n) : ‖c a.val • monomial a‖ ≤ ‖c a.val‖ :=
    (norm_smul_le (c a.val) (monomial a)).trans (mul_le_of_le_one_right (norm_nonneg _) (monomial_norm a))
  have finiteBound : (∑ a : Bucket s n, g a.val) ≤ ∑' a, g a := by
    let e : Bucket s n ↪ Exp s := ⟨Subtype.val,Subtype.val_injective⟩
    have h := hs.sum_le_tsum (Finset.univ.map e) (fun a _ => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _))
    simpa [g,Finset.sum_map,e] using h
  calc
    _ ≤ (∑ a : Bucket s n, ‖c a.val‖)*(r:ℝ)^n := mul_le_mul_of_nonneg_right
      ((norm_sum_le Finset.univ (fun a : Bucket s n => c a.val • monomial a)).trans (Finset.sum_le_sum (fun a _ => hnorm a))) (pow_nonneg r.coe_nonneg _)
    _ = ∑ a : Bucket s n, g a.val := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun a _ => by dsimp [g]; rw [show degree a.val = n from a.property])
    _ ≤ _ := finiteBound

/-- The centered Cauchy expansion is analytic in the precise mathlib
sense of convergence of a series of continuous homogeneous multilinear maps. -/
theorem of_cauchy_series {f : Chart s → ℂ} {x : Chart s} (r : ℝ≥0) (hr : 0<r)
    (c : Exp s → ℂ) (bound : Summable (fun a => ‖c a‖*(r:ℝ)^degree a))
    (rep : ∀ y : Chart s, ‖y‖ < r → HasSum (fun a : Exp s => c a * character a y) (f (x+y))) :
    AnalyticAt ℂ f x := by
  apply HasFPowerSeriesOnBall.analyticAt (p := series c) (r := (r:ℝ≥0∞))
  refine ⟨radius_bound c r bound, by exact_mod_cast hr, ?_⟩
  intro y hy
  have small : ‖y‖ < r := by
    have h : ‖y‖₊ < r := by simpa only [nndist_zero_right] using (edist_lt_coe.mp hy)
    exact_mod_cast h
  simpa only [series_diag] using (rep y small).tsum_fiberwise degree


/-- In a finite-dimensional complex affine chart, complex differentiability
on an open set implies analyticity there. -/
theorem scalar {U : Set (Chart s)} (hU : IsOpen U) {f : Chart s → ℂ}
    (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  intro x hx
  have cont := (hf.differentiableAt (hU.mem_nhds hx)).continuousAt
  have nh : ∀ᶠ y in 𝓝 x, y∈U ∧ ‖f y‖ < ‖f x‖+1 := by
    exact Filter.Eventually.and (hU.mem_nhds hx)
      (cont.norm.eventually_lt_const (by linarith))
  obtain ⟨δ,hδ,within⟩ := Metric.eventually_nhds_iff.mp nh
  let r : ℝ≥0 := ⟨δ/4,by positivity⟩
  have hr : 0 < r := by change (0:ℝ) < δ/4; positivity
  have bnd : 2*(r:ℝ) < δ := by change 2*(δ/4)<δ; linarith
  let g := fun y => f (x+y)
  have both (y : Chart s) (hy : ∀ i, ‖y i‖ ≤ 2*(r:ℝ)) : x+y∈U ∧ ‖g y‖ ≤ ‖f x‖+1 := by
    have small : ‖y‖ ≤ 2*(r:ℝ) := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hy
    have close : dist (x+y) x < δ := by
      simpa only [dist_eq_norm,add_sub_cancel_left] using small.trans_lt bnd
    exact ⟨(within close).1,(within close).2.le⟩
  let radius : Fin s → ℝ := fun _ => r
  let c := fun a => coefficient (fun i => 2*radius i) a g
  have hd : DifferentiableOn ℂ g (box (fun i => 2*radius i)) :=
    hf.comp ((differentiable_const x).add differentiable_id).differentiableOn (fun y hy => (both y hy).1)
  have hbnd (y : Chart s) (hy : ∀ i, ‖y i‖ = 2*radius i) : ‖g y‖ ≤ ‖f x‖+1 :=
    (both y (fun i => (hy i).le)).2
  have summableC : Summable (fun a => ‖c a‖*(r:ℝ)^degree a) := by
    apply Summable.of_nonneg_of_le (fun a => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _))
      _ (((geometric_mass s).mul_left (‖f x‖+1)).summable)
    intro a
    simpa only [c,radius,degree,Finset.prod_pow_eq_pow_sum] using
      half_radius_bound radius (fun _ => hr) g hbnd a
  apply of_cauchy_series r hr c summableC
  intro y hy
  exact reconstruct radius (fun _ => hr) g hd hbnd y (fun i => (norm_le_pi_norm y i).trans hy.le)

/-- The finite vector-valued version used for projective resolution terms. -/
theorem vector {U : Set (Chart s)} (hU : IsOpen U) {f : Chart s → Fin q → ℂ}
    (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := by
  intro z hz
  apply analyticAt_pi_iff.mpr
  intro i
  exact scalar hU (differentiableOn_pi.mp hf i) z hz

#print axioms scalar
#print axioms vector
end ADMath.SeveralVariableAnalytic
