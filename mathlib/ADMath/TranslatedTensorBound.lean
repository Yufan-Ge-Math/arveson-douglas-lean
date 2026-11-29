import ADMath.TranslatedSlotScale

/-! Uniform control of the Taylor coefficients of the physical column Gram
at every center, using the actual transported columns rather than a
fixed frame condition number. -/
noncomputable section
open Matrix Filter Set
open scoped ComplexConjugate ContDiff Topology
namespace ADMath.TranslatedTensorBound
open ProjectiveCurvature TranslatedSlotScale
variable {s t q : ℕ}

abbrev TensorVec (s t : ℕ) := Index s t → ℂ

def tensorMatrix (t : ℕ) (A : M s) : Matrix (Index s t) (Index s t) ℂ :=
  fun a b => ∏ l, A (a l) (b l)

theorem tensor_mul (A B : M s) : tensorMatrix t A * tensorMatrix t B = tensorMatrix t (A*B) := by
  ext a b
  simp only [tensorMatrix,Matrix.mul_apply,←Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun l k => A (a l) k * B k (b l)).symm

private def fixedColumns (r : ℝ) (F : Frame s t q) : Matrix (Index s t) (Fin q) ℂ :=
  fun b u => (∏ l, match b l with | none => (1:ℂ) | some _ => (r:ℂ)⁻¹) * F b u

theorem columns_factor (r : ℝ) (F : Frame s t q) (z : Z s) :
    ChartMetricGreen.physicalColumns r F z = tensorMatrix t (slot r z) * fixedColumns r F := by
  ext a u
  simp only [ChartMetricGreen.physicalColumns_apply,tensorMatrix,Matrix.mul_apply,fixedColumns,
    slot,Matrix.of_apply,Finset.prod_mul_distrib,mul_assoc]
  congr 1

theorem columns_translate (r : ℝ) (F : Frame s t q) (z w : Z s)
    (h : 1/2 ≤ (denom (param r z) w).re) :
    ChartMetricGreen.physicalColumns r F (z+r•w) =
      tensorMatrix t (scaled (param r z) w) * ChartMetricGreen.physicalColumns r F z := by
  rw [columns_factor,columns_factor,←Matrix.mul_assoc,tensor_mul,scaled_translate _ _ _ h]

private theorem dir_smooth (i : Slot s) :
    ContDiff ℝ ∞ (fun x : Param s × Z s => TranslatedSlotScale.direction x.2 i) := by
  cases i with
  | none => exact contDiff_const
  | some i => exact Complex.conjCLE.contDiff.comp ((contDiff_apply ℝ ℂ i).comp contDiff_snd)

private theorem b_smooth (i : Slot s) :
    ContDiff ℝ ∞ (fun x : Param s × Z s => x.1.2.2.1 i) :=
  (contDiff_apply ℝ ℂ i).comp contDiff_fst.snd.snd.fst

private theorem r_smooth : ContDiff ℝ ∞ (fun x : Param s × Z s => (x.1.1:ℂ)) :=
  Complex.ofRealCLM.contDiff.comp contDiff_fst.fst

private theorem c_smooth : ContDiff ℝ ∞ (fun x : Param s × Z s => (x.1.2.1:ℂ)) :=
  Complex.ofRealCLM.contDiff.comp contDiff_fst.snd.fst

private theorem m_smooth (i j : Slot s) :
    ContDiff ℝ ∞ (fun x : Param s × Z s => x.1.2.2.2 i j) :=
  (contDiff_apply_apply ℝ ℂ i j).comp contDiff_fst.snd.snd.snd

private theorem tau_smooth : ContDiff ℝ ∞ (fun x : Param s × Z s => tau x.1 x.2) := by
  apply ContDiff.add
  · apply ContDiff.sum
    intro i _
    exact ((Complex.conjCLE.contDiff.comp (b_smooth i)).mul (dir_smooth i)).add
      ((Complex.conjCLE.contDiff.comp (dir_smooth i)).mul (b_smooth i))
  · exact (r_smooth.mul c_smooth).mul (ContDiff.sum fun i _ =>
      (Complex.conjCLE.contDiff.comp (dir_smooth i)).mul (dir_smooth i))

theorem denom_smooth : ContDiff ℝ ∞ (fun p : Param s × Z s => denom p.1 p.2) :=
  contDiff_const.add (r_smooth.mul tau_smooth)

private theorem quotient_smooth (i j : Slot s) :
    ContDiff ℝ ∞ (fun x : Param s × Z s => quotient x.1 x.2 i j) := by
  apply ContDiff.mul
  · exact Complex.ofRealCLM.contDiff.comp (safe_smooth.comp (Complex.reCLM.contDiff.comp denom_smooth))
  · apply ContDiff.sub _ (tau_smooth.mul (m_smooth i j))
    exact (((dir_smooth i).mul (Complex.conjCLE.contDiff.comp (b_smooth j))).add
      ((b_smooth i).mul (Complex.conjCLE.contDiff.comp (dir_smooth j)))).add
        (((r_smooth.mul c_smooth).mul (dir_smooth i)).mul (Complex.conjCLE.contDiff.comp (dir_smooth j)))

theorem scaled_smooth (i j : Slot s) :
    ContDiff ℝ ∞ (fun x : Param s × Z s => scaled x.1 x.2 i j) := by
  simp only [scaled,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.sub_apply]
  apply contDiff_const.add ((contDiff_const.sub r_smooth).mul ?_)
  apply ContDiff.sum
  intro k _
  exact (quotient_smooth i k).mul ((contDiff_const.sub (m_smooth k j)).add (r_smooth.mul (m_smooth k j)))

abbrev Data (s t : ℕ) := Param s × TensorVec s t × TensorVec s t

def model (d : Data s t) (w : Z s) : ℂ :=
  let A := tensorMatrix t (scaled d.1 w)
  ∑ a, conj (A.mulVec d.2.1 a) * A.mulVec d.2.2 a

theorem model_smooth : ContDiff ℝ ∞ (Function.uncurry (model (s:=s) (t:=t))) := by
  have hc (a b : Index s t) :
      ContDiff ℝ ∞ (fun x : Data s t × Z s => tensorMatrix t (scaled x.1.1 x.2) a b) :=
    contDiff_prod fun l _ => (scaled_smooth (a l) (b l)).comp (contDiff_fst.fst.prodMk contDiff_snd)
  apply ContDiff.sum
  intro a _
  apply ContDiff.mul
  · apply Complex.conjCLE.contDiff.comp
    exact ContDiff.sum fun b _ => (hc a b).mul ((contDiff_apply ℝ ℂ b).comp contDiff_fst.snd.fst)
  · exact ContDiff.sum fun b _ => (hc a b).mul ((contDiff_apply ℝ ℂ b).comp contDiff_fst.snd.snd)

theorem model_hessian_uniform (s t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : Data s t, ‖d‖ ≤ 1 → ∀ i j : Fin s,
      ‖wirtinger true j (wirtinger false i (model d)) 0‖ ≤ C := by
  classical
  let K := Metric.closedBall (0:Data s t) 1
  let all := fun d : Data s t => ∑ i : Fin s, ∑ j : Fin s,
    ‖wirtinger true j (wirtinger false i (model d)) 0‖
  have h (i j : Fin s) : Continuous (fun d : Data s t => wirtinger true j (wirtinger false i (model d)) 0) :=
    ((smooth_wirtinger (smooth_wirtinger model_smooth false i) true j).comp
      (contDiff_id.prodMk contDiff_const)).continuous
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Data s t) 1).bddAbove_image
    ((continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (h i j).norm) : Continuous all).continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro d hd i j
  apply le_trans _ ((hB (Set.mem_image_of_mem all (by simpa using hd))).trans (le_max_left _ _))
  exact (Finset.single_le_sum (f := fun j => ‖wirtinger true j (wirtinger false i (model d)) 0‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun i => ∑ j : Fin s, ‖wirtinger true j (wirtinger false i (model d)) 0‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))

#print axioms model_hessian_uniform
end ADMath.TranslatedTensorBound
