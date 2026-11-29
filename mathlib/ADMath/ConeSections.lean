import ADMath.PolynomialGrowth
import ADMath.ResolutionTensors
import ADMath.ProjectiveCurvature
import ADMath.SphereMoments

/-! Degree-B sections represented by complex homogeneous functions on the
punctured cone. Only the standard chart is needed to test holomorphy. -/
noncomputable section
open Set Metric MvPolynomial Complex
namespace ADMath.ConeSections
open ResolutionTensors
abbrev V (s : ℕ) := Fin (s+1) → ℂ
variable {s B : ℕ}

def punctured (s : ℕ) : Set (V s) := {x | x ≠ 0}

structure Section (s B : ℕ) where
  value : V s → ℂ
  cont : ContinuousOn value (punctured s)
  scale : ∀ {x}, x ≠ 0 → ∀ {c : ℂ}, c ≠ 0 → value (c • x) = c^B * value x

def chart (u : Section s B) (z : Fin s → ℂ) : ℂ := u.value (point z)

theorem point_ne (z : Fin s → ℂ) : point z ≠ 0 := by
  intro h
  have eq := congrFun h 0
  simp [point] at eq

theorem point_norm_le (z : Fin s → ℂ) : ‖point z‖ ≤ 1+‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1+‖z‖)).2
  intro i
  cases i using Fin.cases with
  | zero => simp [point]
  | succ j => simpa [point] using (show ‖z j‖ ≤ 1+‖z‖ by linarith [norm_le_pi_norm z j])

theorem global_growth (u : Section s B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ≠ 0, ‖u.value x‖ ≤ M*‖x‖^B := by
  have sub : sphere (0 : V s) 1 ⊆ punctured s := by
    intro x hx hx0
    simp [hx0] at hx
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : V s) 1).exists_bound_of_continuousOn (u.cont.mono sub)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let c : ℂ := (‖x‖ : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have cn : ‖c‖ = ‖x‖ := by simp [c]
  let y := c⁻¹ • x
  have yn : ‖y‖ = 1 := by simp only [y,norm_smul,norm_inv,cn,inv_mul_cancel₀ hn.ne']
  have hys : y ∈ sphere (0 : V s) 1 := by simpa [mem_sphere,dist_zero_right] using yn
  have eq : c • y = x := by simp [y,smul_smul,hc]
  have sy := u.scale (sub hys) hc
  rw [eq] at sy
  rw [sy,norm_mul,norm_pow,cn,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC y hys).trans (le_max_left _ _)) (by positivity)

theorem chart_polynomial (u : Section s B) (hd : Differentiable ℂ (chart u)) :
    ∃! F : Poly (s+1), F.IsHomogeneous B ∧ ∀ z, eval z (AffineChart.restrict s F) = chart u z := by
  obtain ⟨M,hM,h⟩ := global_growth u
  exact PolynomialGrowth.unique_homogeneous_section hd hM (fun z =>
    (h _ (point_ne z)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (point_norm_le z) B) hM))

theorem eval_cont (F : Poly (s+1)) : Continuous (fun x : V s => eval x F) := by
  simp_rw [eval_eq']
  exact continuous_finset_sum _ fun a _ => continuous_const.mul (continuous_finset_prod _ fun i _ => (continuous_apply i).pow _)

theorem global_eq (u : Section s B) {F : Poly (s+1)} (hF : F.IsHomogeneous B)
    (onChart : ∀ z, eval z (AffineChart.restrict s F) = chart u z) :
    EqOn (fun x => eval x F) u.value (punctured s) := by
  let U : Set (V s) := {x | x 0 ≠ 0}
  have denseU : Dense U := (dense_compl_singleton (0:ℂ)).preimage (isOpenMap_eval (0:Fin (s+1)))
  have hU : EqOn (fun x => eval x F) u.value U := by
    intro x hx
    change x 0 ≠ 0 at hx
    let z : Fin s → ℂ := fun i => x i.succ / x 0
    have eq : (x 0) • point z = x := by
      funext i
      cases i using Fin.cases with
      | zero => simp [point]
      | succ j => simp [point,z,Pi.smul_apply,smul_eq_mul]; field_simp
    have h := u.scale (point_ne z) hx
    rw [eq] at h
    calc
      _ = eval (fun i => x 0 * point z i) F := congrArg (fun y => eval y F) eq.symm
      _ = (x 0)^B * eval (point z) F := SphereMoments.eval_scale hF _ _
      _ = _ := by rw [←chart_eval,onChart]; exact h.symm
  apply hU.of_subset_closure (eval_cont F).continuousOn u.cont _ (fun x _ => denseU x)
  rintro x hx rfl
  exact hx rfl

theorem represents (u : Section s B) (hd : Differentiable ℂ (chart u)) :
    ∃! F : Poly (s+1), F.IsHomogeneous B ∧ EqOn (fun x => eval x F) u.value (punctured s) := by
  obtain ⟨F,⟨hF,rep⟩,uniq⟩ := chart_polynomial u hd
  refine ⟨F,⟨hF,global_eq u hF rep⟩,?_⟩
  intro G hG
  exact uniq G ⟨hG.1,fun z => (chart_eval z G).trans (hG.2 (point_ne z))⟩

#print axioms global_growth
#print axioms represents

/-- The complex derivative in the affine coordinates follows from the
real derivative and the vanishing of the actual Wirtinger derivatives. -/
theorem holomorphic_of_closed {g : (Fin s → ℂ) → ℂ} (hg : Differentiable ℝ g)
    (closed : ∀ z i, ProjectiveCurvature.wirtinger true i g z = 0) : Differentiable ℂ g := by
  intro z
  let L := fderiv ℝ g z
  let a (i : Fin s) := L (Pi.single i 1)
  have im (i : Fin s) : L (Pi.single i Complex.I) = Complex.I * a i := by
    have eq := closed z i
    change ((2:ℂ)⁻¹) * (a i + Complex.I * L (Pi.single i Complex.I)) = 0 at eq
    have h := (mul_eq_zero.mp eq).resolve_left (by norm_num)
    linear_combination (norm := ring_nf) -Complex.I*h
    rw [Complex.I_sq]; ring
  let A : (Fin s → ℂ) →L[ℂ] ℂ := ∑ i, a i • ContinuousLinearMap.proj (R := ℂ) i
  have single (i : Fin s) (w : ℂ) : L (Pi.single i w) = a i*w := by
    have eq : Pi.single i w =
        w.re • (Pi.single i (1:ℂ) : Fin s → ℂ) +
          w.im • (Pi.single i Complex.I : Fin s → ℂ) := by
      funext j
      by_cases h : j=i
      · subst j; simp [Complex.real_smul,Complex.re_add_im]
      · simp [Pi.single_apply,h,Ne.symm h]
    rw [eq,map_add,map_smul,map_smul,im]
    change (w.re:ℂ)*a i + (w.im:ℂ)*(Complex.I * a i) = _
    linear_combination (norm := ring) a i * Complex.re_add_im w
  have hA : A.restrictScalars ℝ = L := by
    apply ContinuousLinearMap.ext
    intro v
    change (∑ i, a i • ContinuousLinearMap.proj (R := ℂ) i) v = L v
    conv_rhs => rw [←Finset.univ_sum_single v,map_sum]
    simp [ContinuousLinearMap.sum_apply,single,smul_eq_mul]
  exact (hasFDerivAt_of_restrictScalars ℝ (hg z).hasFDerivAt hA).differentiableAt

#print axioms holomorphic_of_closed
end ADMath.ConeSections
