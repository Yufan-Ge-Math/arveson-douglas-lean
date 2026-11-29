import ADMath.TranslatedTensorBound

/-! The actual physical Gram matrix has uniformly bounded mixed Hessian
relative to its own norm, throughout the complete affine model. -/
noncomputable section
open Matrix Filter Set
open scoped ComplexConjugate ContDiff Topology
namespace ADMath.TranslatedPhysicalHessian
open ProjectiveCurvature TranslatedSlotScale TranslatedTensorBound ChartGreen
variable {s t q : ℕ}

theorem param_norm {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (z : Z s) : ‖param r z‖ ≤ 1 := by
  have hden : 1 ≤ den 1 z := by unfold den; simpa using (show 0 ≤ ∑ i, ((z i).re ^ 2 + (z i).im ^ 2) by positivity)
  have hsum : ∑ i, ‖aff z i‖^2 = den 1 z := by
    have eq := aff_sqnorm z
    simp_rw [mul_comm (conj _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq] at eq
    exact_mod_cast eq
  have he (i : Slot s) := (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖aff z j‖)
    (Finset.mem_univ i)).trans_eq hsum
  have hpos := den_pos 1 z
  have hproj (i j : Slot s) : ‖projector z i j‖ ≤ 1 := by
    rw [projector,norm_div,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,
      div_le_one hpos]
    nlinarith [he i,he j,sq_nonneg (‖aff z i‖-‖aff z j‖)]
  simp only [param,Prod.norm_mk,max_le_iff]
  refine ⟨by simpa [Real.norm_eq_abs,abs_of_nonneg hr.1] using hr.2,
    by simpa [Real.norm_eq_abs,abs_of_pos hpos] using inv_le_one_of_one_le₀ hden,
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_,(pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_⟩
  · intro i
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,div_le_one hpos]
    nlinarith [he i,sq_nonneg (‖aff z i‖-1)]
  · exact fun i => (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => hproj i j)

def scalarPair (H : KahlerChern.Metric s q) (x y : Fin q → ℂ) (z : Z s) : ℂ :=
  star x ⬝ᵥ ((KahlerChern.matrix H z).mulVec y)

theorem scalarPair_smooth {H : KahlerChern.Metric s q} (hH : MatrixBochner.Regular H) (x y : Fin q → ℂ) :
    Smooth (scalarPair H x y) := by
  change ContDiff ℝ ∞ (fun z => ∑ u, star (x u) * ∑ v, H u v z * y v)
  apply ContDiff.sum
  intro u _
  apply contDiff_const.mul
  exact ContDiff.sum fun v _ => (hH u v).mul contDiff_const

theorem scalarPair_columns (r : ℝ) (F : Frame s t q) (x y : Fin q → ℂ) (z : Z s) :
    scalarPair (physicalGram r F) x y z =
      star ((ChartMetricGreen.physicalColumns r F z).mulVec x) ⬝ᵥ (ChartMetricGreen.physicalColumns r F z).mulVec y := by
  unfold scalarPair
  rw [ChartMetricGreen.physical_eq,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star]
  rfl

theorem scalarPair_germ (r : ℝ) (F : Frame s t q) (x y : Fin q → ℂ) (z : Z s) :
    (fun w => scalarPair (physicalGram r F) x y (z+r•w)) =ᶠ[𝓝 0]
      model (param r z,(ChartMetricGreen.physicalColumns r F z).mulVec x,(ChartMetricGreen.physicalColumns r F z).mulVec y) := by
  have hc : Continuous (fun w : Z s => (denom (param r z) w).re) :=
    Complex.continuous_re.comp (denom_smooth.continuous.comp (continuous_const.prodMk continuous_id))
  have ev : ∀ᶠ w in 𝓝 (0:Z s), (1/2:ℝ) < (denom (param r z) w).re :=
    hc.continuousAt (lt_mem_nhds (show (1/2:ℝ) < (denom (param r z) 0).re by rw [denom_zero]; norm_num))
  filter_upwards [ev] with w hw
  rw [scalarPair_columns,columns_translate r F z w (le_of_lt hw)]
  simp only [←Matrix.mulVec_mulVec]
  rfl

private theorem expandW (b : Bool) (i : Fin s) (f : Z s → ℂ) (z : Z s) :
    wirtinger b i f z = (2:ℂ)⁻¹ * (fderiv ℝ f z (Pi.single i 1) +
      (if b then Complex.I else -Complex.I)*fderiv ℝ f z (Pi.single i Complex.I)) := rfl

private theorem congr_w {f g : Z s → ℂ} {z : Z s} (h : f =ᶠ[𝓝 z] g) (b : Bool) (i : Fin s) :
    wirtinger b i f z = wirtinger b i g z := by simp only [expandW,h.fderiv_eq]

private theorem mixed_congr {f g : Z s → ℂ} {z : Z s} (h : f =ᶠ[𝓝 z] g) (i j : Fin s) :
    wirtinger true j (wirtinger false i f) z = wirtinger true j (wirtinger false i g) z :=
  congr_w (h.eventuallyEq_nhds.mono fun _ hw => congr_w hw false i) true j

private theorem affine_w (r : ℝ) (z : Z s) {f : Z s → ℂ} (hf : Smooth f) (b : Bool) (i : Fin s) :
    wirtinger b i (fun w => f (z+r•w)) = fun w => (r:ℂ)*wirtinger b i f (z+r•w) := by
  funext w
  let L : Z s →L[ℝ] Z s := r • ContinuousLinearMap.id ℝ (Z s)
  have e : HasFDerivAt (fun w => f (z+r•w)) ((fderiv ℝ f (z+r•w)).comp L) w :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp w (L.hasFDerivAt.const_add z)
  have d (v : Z s) : fderiv ℝ (fun w => f (z+r•w)) w v = (r:ℂ)*fderiv ℝ f (z+r•w) v := by
    rw [e.fderiv]
    change fderiv ℝ f (z+r•w) (r•v) = _
    rw [map_smul,Complex.real_smul]
  simp only [expandW,d]
  ring

private theorem mixed_affine (r : ℝ) (z : Z s) {f : Scalar s} (hf : Smooth f) (i j : Fin s) :
    wirtinger true j (wirtinger false i (fun w => f (z+r•w))) 0 =
      (r:ℂ)^2 * wirtinger true j (wirtinger false i f) z := by
  have h : Smooth (fun w => wirtinger false i f (z+r•w)) := (w_smooth hf false i).comp
    (contDiff_const.add (contDiff_id.const_smul r))
  rw [affine_w r z hf,ScalarChernTwist.const_w _ h,affine_w r z (w_smooth hf false i)]
  simp only [smul_zero,add_zero]
  ring

def unitVec (v : TensorVec s t) : TensorVec s t := (‖v‖:ℂ)⁻¹ • v

theorem unitVec_norm (v : TensorVec s t) : ‖unitVec v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [unitVec,hv]
  · simp [unitVec,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg,norm_ne_zero_iff.mpr hv]

theorem unitVec_restore (v : TensorVec s t) : (‖v‖:ℂ) • unitVec v = v := by
  by_cases hv : v = 0
  · simp [hv,unitVec]
  · simp [unitVec,smul_smul,Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)]

private theorem model_restore (p : Param s) (X Y : TensorVec s t) :
    model (p,X,Y) = fun w => (↑(‖X‖*‖Y‖):ℂ) * model (p,unitVec X,unitVec Y) w := by
  funext w
  conv_lhs => rw [←unitVec_restore X,←unitVec_restore Y]
  simp only [model,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P → Scalar s) (h : ContDiff ℝ ∞ (Function.uncurry f)) (p : P) : Smooth (f p) := by
  have join : ContDiff ℝ ∞ (fun w : Z s => (p,w)) := contDiff_const.prodMk contDiff_id
  exact h.comp join

private theorem model_slice (p : Data s t) : Smooth (model p) :=
  slice model model_smooth p

private theorem mixed_scale {f g : Scalar s} (c : ℂ) (h : f = fun w => c*g w)
    (hg : Smooth g) (i j : Fin s) :
    wirtinger true j (wirtinger false i f) 0 = c*wirtinger true j (wirtinger false i g) 0 := by
  rw [h,show wirtinger false i (fun w => c*g w) =
    fun w => c*wirtinger false i g w from funext (ScalarChernTwist.const_w c hg false i),
    ScalarChernTwist.const_w c (w_smooth hg false i)]

private theorem model_twice (p : Param s) (X Y : TensorVec s t) (i j : Fin s) :
    wirtinger true j (wirtinger false i (model (p,X,Y))) 0 =
      (↑(‖X‖*‖Y‖):ℂ) * wirtinger true j (wirtinger false i (model (p,unitVec X,unitVec Y))) 0 :=
  mixed_scale _ (model_restore p X Y) (model_slice _) i j

theorem physical_hessian_uniform (s t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℕ} {r : ℝ}, 0<r → r≤1 → ∀ (F : Frame s t q) (z : Z s)
      (x y : Fin q → ℂ) (i j : Fin s), r^2 * ‖wirtinger true j
        (wirtinger false i (scalarPair (physicalGram r F) x y)) z‖ ≤
      C * ‖(ChartMetricGreen.physicalColumns r F z).mulVec x‖ * ‖(ChartMetricGreen.physicalColumns r F z).mulVec y‖ := by
  obtain ⟨C,c0,h⟩ := model_hessian_uniform s t
  refine ⟨C,c0,?_⟩
  intro q r hr h1 F z x y i j
  let p := param r z
  let X := (ChartMetricGreen.physicalColumns r F z).mulVec x
  let Y := (ChartMetricGreen.physicalColumns r F z).mulVec y
  have hu : ‖(p,unitVec X,unitVec Y)‖ ≤ 1 := by
    simp only [Prod.norm_mk,max_le_iff]
    exact ⟨param_norm ⟨hr.le,h1⟩ z,unitVec_norm _,unitVec_norm _⟩
  have eq := mixed_congr (scalarPair_germ r F x y z) i j
  rw [mixed_affine r z (scalarPair_smooth (physicalGram_smooth hr F) _ _)] at eq
  change _ = wirtinger true j (wirtinger false i (model (p,X,Y))) 0 at eq
  rw [model_twice] at eq
  have n := congrArg norm eq
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    abs_of_nonneg (mul_nonneg (norm_nonneg X) (norm_nonneg Y))] at n
  rw [n]
  simp only [abs_of_nonneg (norm_nonneg X),abs_of_nonneg (norm_nonneg Y)]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left
    (h _ hu i j) (mul_nonneg (norm_nonneg X) (norm_nonneg Y))

#print axioms physical_hessian_uniform
end ADMath.TranslatedPhysicalHessian
