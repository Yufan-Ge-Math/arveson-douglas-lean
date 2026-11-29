import ADMath.GaussianFischer
import ADMath.AffineFormalExactness
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The mean and quadratic submean on coordinate balls. The ball is for
the sup norm on complex affine coordinates, including dimension zero. -/
noncomputable section
open Set Metric MeasureTheory MvPolynomial Complex
open scoped BigOperators
namespace ADMath.PolynomialSubmean
variable {s : ℕ}
abbrev Chart (s : ℕ) := Fin s → ℂ

theorem polynomial_continuous (p : Poly s) : Continuous (fun z => eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact continuous_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,eval_X] using hp.mul (continuous_apply i)

private theorem integrable_ball {E : Type*} [NormedAddCommGroup E] {f : Chart s → E}
    (hf : Continuous f) (z : Chart s) (r : ℝ) : IntegrableOn f (ball z r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall

private theorem vanish {k : ℕ} {p : Poly s} (hp : p.IsHomogeneous k) (hk : k ≠ 0) (r : ℝ) :
    (∫ z in ball (0 : Chart s) r, eval z p) = 0 := by
  let u := Complex.exp (2*Real.pi*Complex.I/(k+1:ℕ))
  have root : IsPrimitiveRoot u (k+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  let v : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr (Complex.norm_eq_one_of_pow_eq_one root.pow_eq_one (by omega))⟩
  have ne : (v:ℂ)^k ≠ 1 := by
    intro h
    exact hk (root.pow_inj (by omega : k < k+1) (by omega : 0 < k+1) (h.trans (pow_zero u).symm))
  let e := Homeomorph.piCongrRight (fun _ : Fin s => (rotation v).toHomeomorph)
  have mp : MeasurePreserving e := volume_preserving_pi fun _ : Fin s => (rotation v).measurePreserving
  have rot (z : Chart s) : e z = (v:ℂ) • z := by funext i; exact rotation_apply v (z i)
  have pre : e ⁻¹' ball (0 : Chart s) r = ball 0 r := by
    ext z
    simp only [mem_preimage,mem_ball,dist_zero_right,rot,norm_smul,Circle.norm_coe,one_mul]
  have eqn (z : Chart s) : eval (e z) p = (v:ℂ)^k * eval z p := by
    rw [rot]; exact SphereMoments.eval_scale hp z _
  have H := mp.setIntegral_preimage_emb e.measurableEmbedding (fun z => eval z p) (ball 0 r)
  rw [pre] at H
  simp_rw [eqn] at H
  rw [integral_const_mul] at H
  exact (mul_eq_zero.mp (show ((v:ℂ)^k-1) * (∫ z in ball 0 r, eval z p) = 0 by
    rw [sub_mul,H,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr ne)

theorem mean_origin (p : Poly s) (r : ℝ) :
    (∫ z in ball (0 : Chart s) r, eval z p) =
      volume.real (ball (0 : Chart s) r) • eval 0 p := by
  let L := Finset.range (p.totalDegree+1)
  let f (j : ℕ) (z : Chart s) := eval z (homogeneousComponent j p)
  have decomp (z : Chart s) : eval z p = ∑ j ∈ L, f j z := by
    rw [← map_sum]
    exact congrArg (eval z) (sum_homogeneousComponent p).symm
  simp_rw [decomp]
  rw [integral_finset_sum _ (fun j _ => integrable_ball (polynomial_continuous _) 0 r)]
  have member : 0 ∈ L := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single 0 (fun j _ hj => vanish (homogeneousComponent_isHomogeneous j p) hj r) (by simp [member])]
  have original := (decomp 0).symm
  rw [original]
  simp [f,MvPolynomial.homogeneousComponent_zero,eval_zero,show coeff 0 p = constantCoeff p from rfl]

private theorem eval_translate (p : Poly s) (z w : Chart s) :
    eval w (AffineJets.translate z p) = eval (w+z) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [AffineJets.translate,algebraMap_eq]
  | add p q hp hq => simp [map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,hp,map_mul,eval_X]
    congr 1
    simp [AffineJets.translate]

theorem mean (p : Poly s) (z : Chart s) (r : ℝ) :
    (∫ w in ball z r, eval w p) = volume.real (ball z r) • eval z p := by
  let e := Homeomorph.addRight z
  have mp : MeasurePreserving e volume volume := measurePreserving_add_right _ _
  have pre : e ⁻¹' ball z r = ball 0 r := by
    ext w
    change dist (w+z) z < r ↔ dist w 0 < r
    simp
  have move := mp.setIntegral_preimage_emb e.measurableEmbedding (fun w => eval w p) (ball z r)
  rw [pre] at move
  have vol : volume.real (ball (0 : Chart s) r) = volume.real (ball z r) := by
    rw [← pre]
    exact congrArg ENNReal.toReal (mp.measure_preimage (isOpen_ball (x := z) (ε := r)).measurableSet.nullMeasurableSet)
  rw [←move,←vol]
  have h := mean_origin (AffineJets.translate z p) r
  simpa only [eval_translate,zero_add] using h

#print axioms mean

/-- Quadratic submean inequality with sharp constant one, simultaneously
for every polynomial degree and every center and radius. -/
theorem submean (p : Poly s) (z : Chart s) (r : ℝ) :
    ‖eval z p‖^2 * volume.real (ball z r) ≤ ∫ w in ball z r, ‖eval w p‖^2 := by
  let U := ball z r
  let b := ‖eval z p‖
  let f := fun w : Chart s => ‖eval w p‖
  have hf : Continuous f := (polynomial_continuous p).norm
  have h2 : b * volume.real U ≤ ∫ w in U, f w := by
    have bound := norm_integral_le_integral_norm (μ := volume.restrict U) (fun w => eval w p)
    rw [show (∫ w in U, eval w p) = volume.real U • eval z p from mean p z r,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg] at bound
    simpa only [mul_comm,b,f] using bound
  have hi : IntegrableOn (fun w => f w ^ 2) U := integrable_ball (hf.pow 2) z r
  have hconst : IntegrableOn (fun _ : Chart s => b^2) U :=
    integrableOn_const.mpr (Or.inr measure_ball_lt_top)
  have h3 : (2*b) * (∫ w in U, f w) ≤ (∫ w in U, f w^2) + volume.real U * b^2 := by
    have lhs := (integrable_ball hf z r).const_mul (2*b)
    have rhs := hi.add hconst
    have le := integral_mono (μ := volume.restrict U) lhs rhs (fun w =>
      show (2*b) * f w ≤ f w^2 + b^2 by nlinarith [sq_nonneg (f w-b)])
    simpa only [Pi.add_apply,integral_const_mul,integral_add hi hconst,integral_const,Measure.real,
      Measure.restrict_apply_univ,smul_eq_mul] using le
  have bb := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*b from mul_nonneg (by norm_num) (norm_nonneg _))
  change b^2 * volume.real U ≤ ∫ w in U, f w^2
  nlinarith only [h3,bb]

#print axioms submean
end ADMath.PolynomialSubmean
