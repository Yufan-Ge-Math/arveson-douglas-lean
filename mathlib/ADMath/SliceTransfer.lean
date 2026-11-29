import ADMath.FischerIdentity
import ADMath.GradientTail

/-! Fubini transfer of a scalar-polynomial Gaussian derivative estimate to all
coordinates of a multivariate Fischer space. The remaining coordinates are fixed
before applying the scalar estimate, so exceptional zero slices are allowed. -/
noncomputable section
open MeasureTheory Set MvPolynomial
namespace ADMath.SliceTransfer
open FischerIdentity GaussianFischer
variable {s : ℕ}

def variableAt (i : Fin (s+1)) (y : Fin s → ℂ) : Fin (s+1) → Polynomial ℂ :=
  i.insertNth Polynomial.X (fun j => Polynomial.C (y j))

def slice (i : Fin (s+1)) (y : Fin s → ℂ) : Poly (s+1) →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (variableAt i y)

theorem eval_slice (i : Fin (s+1)) (y : Fin s → ℂ) (w : ℂ) (p : Poly (s+1)) :
    (slice i y p).eval w = eval (i.insertNth w y) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [slice]
  | add p q hp hq => simp only [map_add,Polynomial.eval_add,hp,hq]
  | mul_X p j hp =>
    simp only [map_mul,Polynomial.eval_mul,hp,eval_X]
    congr 1
    refine i.succAboveCases (α := fun j => (slice i y (X j)).eval w = (i.insertNth (α := fun _ => ℂ) w y) j)
      ?_ (fun l => ?_) j <;> simp [slice,variableAt]

theorem derivative_slice (i : Fin (s+1)) (y : Fin s → ℂ) (p : Poly (s+1)) :
    (slice i y p).derivative = slice i y (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [slice]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp =>
    rw [map_mul,Polynomial.derivative_mul,pderiv_mul,map_add,map_mul,map_mul,hp]
    have hvar : (slice i y (X j)).derivative = slice i y (pderiv i (X j)) := by
      refine i.succAboveCases ?_ (fun l => ?_) j
      · simp [slice,variableAt]
      · simp [slice,variableAt,pderiv_X_of_ne,Fin.succAbove_ne,(Fin.succAbove_ne i l).symm]
    rw [hvar]

theorem natDegree_slice (i : Fin (s+1)) (y : Fin s → ℂ) (p : Poly (s+1)) :
    (slice i y p).natDegree ≤ p.totalDegree := by
  classical
  change (eval₂ Polynomial.C (variableAt i y) p).natDegree ≤ _
  rw [eval₂_eq']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  apply (Polynomial.natDegree_mul_le ..).trans
  rw [Polynomial.natDegree_C,zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  have pv (j : Fin (s+1)) : ((variableAt i y j) ^ a j).natDegree ≤ a j := by
    refine i.succAboveCases ?_ (fun l => ?_) j
    · simp [variableAt]
    · simp only [variableAt, Fin.insertNth_apply_succAbove, ← Polynomial.C_pow,Polynomial.natDegree_C,Nat.zero_le]
  apply (Finset.sum_le_sum (fun j _ => pv j)).trans
  rw [show (∑ j : Fin (s+1), a j) = a.degree from
      (Finset.sum_subset (Finset.subset_univ a.support) (fun j _ hj => Finsupp.not_mem_support_iff.mp hj)).symm]
  exact le_totalDegree ha

private theorem fischer_pos {d : ℕ} {p : Poly d} (hp : p ≠ 0) : 0 < fischerSq p := by
  classical
  unfold fischerSq
  apply Finset.sum_pos'
  · intro a _
    exact mul_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)
  · obtain ⟨a,ha⟩ := (Finsupp.support_nonempty_iff.mpr hp)
    refine ⟨a,ha,mul_pos (Complex.normSq_pos.mpr (MvPolynomial.mem_support_iff.mp ha)) ?_⟩
    exact_mod_cast Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

def integrand {d : ℕ} (p : Poly d) (z : Fin d → ℂ) : ℝ := ‖eval z p‖^2*density z

theorem integrable_gaussian {d : ℕ} (p : Poly d) : Integrable (integrand p) := by
  by_cases hp : p = 0
  · subst p
    change Integrable (fun z : Fin d → ℂ => ‖eval z (0:Poly d)‖ ^ 2 * density z)
    simpa only [map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] using
      (integrable_zero (Fin d → ℂ) ℝ (μ := volume))
  · apply Classical.byContradiction
    intro bad
    have h := gaussian_fischer p
    change (∫ z, integrand p z) = _ at h
    rw [integral_undef bad] at h
    exact (mul_pos (pow_pos discArea_pos _) (fischer_pos hp)).ne' h.symm

def slicedIntegral (i : Fin (s+1)) (p : Poly (s+1)) (y : Fin s → ℂ) : ℝ :=
  (∫ w : ℂ, ‖(slice i y p).eval w‖^2 * Real.exp (-‖w‖^2)) * density y

theorem gaussian_slicing (i : Fin (s+1)) (p : Poly (s+1)) :
    Integrable (slicedIntegral i p) ∧ (∫ y, slicedIntegral i p y) = ∫ z, integrand p z := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s+1) => ℂ) i
  have H : MeasurePreserving E.symm := (volume_preserving_piFinSuccAbove (fun _ => ℂ) i).symm
  let F := fun v : ℂ × (Fin s → ℂ) => integrand p (E.symm v)
  have hF : Integrable F := (H.integrable_comp_emb E.symm.measurableEmbedding).2 (integrable_gaussian p)
  have hx (y : Fin s → ℂ) : (∫ w : ℂ, F (w,y)) = slicedIntegral i p y := by
    unfold slicedIntegral
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with w
    change integrand p (i.insertNth w y) = _
    simp only [integrand,eval_slice,density]
    rw [i.prod_univ_succAbove (fun j => Real.exp (-‖(i.insertNth (α := fun _ => ℂ) w y) j‖^2))]
    simp [mul_assoc]
  have hi := hF.integral_prod_right
  rw [show slicedIntegral i p = fun y => ∫ w : ℂ, F (w,y) from funext (fun y => (hx y).symm)]
  exact ⟨hi,(integral_prod_symm F hF).symm.trans (H.integral_comp' (integrand p))⟩

def ScalarBound : Prop := ∀ p g : Polynomial ℂ,
  (∫ z : ℂ, ‖p.derivative.eval z * g.eval z‖^2 * Real.exp (-‖z‖^2)) ≤
    (p.natDegree:ℝ)^2 * ∫ z : ℂ, ‖p.eval z * g.eval z‖^2 * Real.exp (-‖z‖^2)

theorem coordinate_bound (H : ScalarBound) {d : ℕ} (f g : Poly d) (i : Fin d) :
    fischerSq (pderiv i f * g) ≤ (f.totalDegree:ℝ)^2 * fischerSq (f*g) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ s =>
    obtain ⟨ha,inta⟩ := gaussian_slicing i (pderiv i f * g)
    obtain ⟨hb,intb⟩ := gaussian_slicing i (f*g)
    have le (y : Fin s → ℂ) : slicedIntegral i (pderiv i f * g) y ≤ (f.totalDegree:ℝ)^2 * slicedIntegral i (f*g) y := by
      have bound := H (slice i y f) (slice i y g)
      have deg : (((slice i y f).natDegree:ℝ))^2 ≤ (f.totalDegree:ℝ)^2 :=
        sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) |>.mpr (by exact_mod_cast natDegree_slice i y f)
      have pos : 0 ≤ ∫ z : ℂ, ‖(slice i y f).eval z * (slice i y g).eval z‖^2 * Real.exp (-‖z‖^2) :=
        integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      unfold slicedIntegral
      simp only [map_mul,Polynomial.eval_mul,← derivative_slice]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (bound.trans (mul_le_mul_of_nonneg_right deg pos))
        (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    have b := integral_mono ha (hb.const_mul _) le
    rw [integral_const_mul,inta,intb] at b
    unfold integrand at b
    rw [gaussian_fischer,gaussian_fischer,← mul_left_comm] at b
    exact le_of_mul_le_mul_left b (pow_pos discArea_pos _)

#print axioms gaussian_slicing
#print axioms coordinate_bound
end ADMath.SliceTransfer
