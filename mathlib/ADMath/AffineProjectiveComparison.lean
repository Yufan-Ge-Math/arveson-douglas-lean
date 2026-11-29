import ADMath.ScalarChernTwist
import ADMath.ProjectiveHilbertGauge

/-! The projective versus flat exterior-norm comparison for the actual
physical fiber columns. Constants are independent of the transverse
scale, coefficient frame, and projective twist degree. -/
noncomputable section
open Matrix MeasureTheory Set Metric
open scoped ComplexConjugate ContDiff
namespace ADMath.AffineProjectiveComparison
open ProjectiveCurvature ChartMetricGreen AlternatingGram ProjectiveFormGreen ProjectiveHilbertGauge
open ProjectiveChartVolume ScalarChernTwist
variable {s p t q : ℕ}

def mass {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖^2

def flatColumns (r : ℝ) (F : Frame s t q) (z : Z s) (x : Cols s q p → ℂ)
    (a : Index s t) (J : Face s p) : ℂ :=
  ∑ u, physicalColumns r F z a u * x (enc s p q (J,u))

def fiberScale (k : ℕ) (z : Z s) : ℝ := weight z / (den 1 z)^k

def flatEnergy (k : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) (x : Cols s q p → ℂ) : ℝ :=
  fiberScale k z * ∑ a, mass (flatColumns r F z x a)

def flatPenalty (k n : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) (x : Cols s q p → ℂ) : ℝ :=
  (attenuation n z).re * flatEnergy k r F z x

def projectiveEnergy (k : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) (x : Cols s q p → ℂ) : ℝ :=
  mass ((gauge p k r F z).mulVec x)

def orderRow (J : Face s p) : Fin p → Slot s := fun i => some (order J i)

theorem orderRow_inj : Function.Injective (@orderRow s p) := by
  intro J K eq
  by_contra h
  have e := congrArg (fun row => alternates (0 : Z s) row J) eq
  change alternates 0 (fun i => some (order J i)) J = alternates 0 (fun i => some (order K i)) J at e
  have ne : K ≠ J := Ne.symm h
  rw [ordered_row,ordered_row,if_pos rfl,if_neg ne] at e
  exact one_ne_zero e

theorem selected (z : Z s) (x : Face s p → ℂ) (J : Face s p) :
    (alternates z).mulVec x (orderRow J) = x J := by
  change (∑ K, alternates z (fun i => some (order J i)) K * x K) = x J
  simp only [ordered_row,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem exterior_lower (z : Z s) (x : Face s p → ℂ) :
    mass x ≤ mass ((alternates z).mulVec x) := by
  let e : Face s p ↪ (Fin p → Slot s) := ⟨orderRow,orderRow_inj⟩
  let m (row : Fin p → Slot s) := ‖(alternates z).mulVec x row‖^2
  have eq : mass x = ∑ row ∈ Finset.univ.map e, m row := by
    rw [Finset.sum_map]
    simp only [m,e,Function.Embedding.coeFn_mk,selected,mass]
  rw [eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => sq_nonneg _)

private theorem mass_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) : 0 ≤ mass x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg ‖x i‖)

theorem gauge_apply (k : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) (x : Cols s q p → ℂ)
    (w : Fin p → Slot s) (a : Index s t) :
    (gauge p k r F z).mulVec x (w,a) =
      (factor p k z:ℂ) * (alternates z).mulVec (flatColumns r F z x a) w := by
  unfold Matrix.mulVec dotProduct
  rw [←(enc s p q).sum_comp,Fintype.sum_prod_type]
  simp only [ProjectiveHilbertGauge.gauge,Equiv.symm_apply_apply,flatColumns,Finset.mul_sum,mul_assoc]

private theorem factor_relation (k : ℕ) (z : Z s) :
    factor p k z ^2 = fiberScale k z * ((den 1 z)^p/(Fintype.card (Equiv.Perm (Fin p)):ℝ)) := by
  have n : 0 ≤ weight z*(den 1 z)^p / (Fintype.card (Equiv.Perm (Fin p)):ℝ) / (den 1 z)^k := by
    have h := weight_pos z; have h' := den_pos 1 z; positivity
  rw [factor,Real.sq_sqrt n,fiberScale]
  ring

theorem projective_energy_eq (k : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) (x : Cols s q p → ℂ) :
    projectiveEnergy k r F z x = fiberScale k z * ((den 1 z)^p/(Fintype.card (Equiv.Perm (Fin p)):ℝ)) *
      ∑ a, mass ((alternates z).mulVec (flatColumns r F z x a)) := by
  unfold projectiveEnergy mass
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [gauge_apply,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,←Finset.mul_sum,
    factor_relation]

private theorem den_one (z : Z s) : 1 ≤ den 1 z := by
  unfold den
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))))

private theorem fiberScale_nonneg (k : ℕ) (z : Z s) : 0 ≤ fiberScale k z :=
  div_nonneg (weight_pos z).le (pow_nonneg (den_pos 1 z).le _)

theorem global_comparison (k n : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) (x : Cols s q p → ℂ) :
    flatPenalty k n r F z x ≤ (Fintype.card (Equiv.Perm (Fin p)):ℝ) * projectiveEnergy k r F z x := by
  have U : 0 ≤ flatEnergy k r F z x := mul_nonneg (fiberScale_nonneg k z) (Finset.sum_nonneg (fun _ _ => mass_nonneg _))
  have a : (attenuation n z).re ≤ 1 := (Complex.re_le_norm _).trans (attenuation_bound n z)
  apply (mul_le_of_le_one_left U a).trans
  rw [projective_energy_eq]
  have card : (Fintype.card (Equiv.Perm (Fin p)):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have id (b : ℝ) : (Fintype.card (Equiv.Perm (Fin p)):ℝ) * (fiberScale k z *
      ((den 1 z)^p / (Fintype.card (Equiv.Perm (Fin p)):ℝ)) * b) = fiberScale k z *((den 1 z)^p*b) := by
    field_simp [card]
    ring
  rw [id]
  apply mul_le_mul_of_nonneg_left _ (fiberScale_nonneg k z)
  apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ => exterior_lower z (flatColumns r F z x a))).trans
  exact le_mul_of_one_le_left (Finset.sum_nonneg (fun a _ => mass_nonneg _)) (one_le_pow₀ (den_one z))

private theorem graph_cont (u : Slot s) (j : Fin s) : Continuous (fun z : Z s => graph z u j) := by
  cases u with
  | none => exact Complex.continuous_conj.comp (continuous_apply j)
  | some i => exact continuous_const

private theorem alternate_cont (p : ℕ) (w : Fin p → Slot s) (J : Face s p) :
    Continuous (fun z : Z s => alternates z w J) := by
  unfold alternates rightMinor graphCols
  simp only [Matrix.det_apply',Matrix.submatrix_apply,id_eq]
  apply continuous_finset_sum
  intro σ _
  exact continuous_const.mul (continuous_finset_prod _ (fun k _ => graph_cont _ _))

def boundFunction (s p : ℕ) (z : Z s) : ℝ :=
  ∑ w : Fin p → Slot s, ∑ J : Face s p, ‖alternates z w J‖^2

theorem row_estimate (z : Z s) (x : Face s p → ℂ) :
    mass ((alternates z).mulVec x) ≤ boundFunction s p z * mass x := by
  unfold mass boundFunction
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro w _
  have h : ‖(alternates z).mulVec x w‖ ≤ ∑ J, ‖alternates z w J‖ * ‖x J‖ := by
    simpa only [Matrix.mulVec,dotProduct,norm_mul] using norm_sum_le _ (fun J => alternates z w J * x J)
  exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr h).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem inner_exterior_bound (s p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Z s, den 1 z ≤ 2 →
    ∀ x : Face s p → ℂ, mass ((alternates z).mulVec x) ≤ C * mass x := by
  have fc : Continuous (boundFunction s p) := continuous_finset_sum _ (fun _ _ =>
    continuous_finset_sum _ (fun J _ => (alternate_cont p _ J).norm.pow 2))
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Z s) 1).bddAbove_image fc.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro z hz x
  apply (row_estimate z x).trans
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _)
  apply le_trans _ (le_max_right 0 B)
  apply hB
  refine ⟨z,?_ ,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hsum : (∑ j, ‖z j‖^2) = den 1 z-1 := by
    simp only [den,one_pow,one_mul,add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro j _
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,pow_two,pow_two]
  have hi := Finset.single_le_sum (fun j (_ : j∈Finset.univ) => sq_nonneg ‖z j‖) (Finset.mem_univ i)
  rw [hsum] at hi
  nlinarith [norm_nonneg (z i)]

theorem local_comparison (s p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {t q : ℕ} (k n : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s), den 1 z ≤ 2 →
    ∀ x : Cols s q p → ℂ, projectiveEnergy k r F z x ≤ C * flatPenalty k n r F z x := by
  obtain ⟨B,hB,bound⟩ := inner_exterior_bound s p
  refine ⟨(2:ℝ)^p * B,mul_nonneg (by positivity) hB,?_⟩
  intro t q k n r F z hz x
  rw [flatPenalty,attenuation_inner n hz,Complex.one_re,one_mul,flatEnergy,projective_energy_eq]
  have cn : (1:ℝ) ≤ Fintype.card (Equiv.Perm (Fin p)) := by exact_mod_cast Fintype.card_pos
  have P : den 1 z ^p / (Fintype.card (Equiv.Perm (Fin p)):ℝ) ≤ (2:ℝ)^p :=
    (div_le_self (pow_nonneg (den_pos 1 z).le _) cn).trans (pow_le_pow_left₀ (den_pos 1 z).le hz _)
  have S := Finset.sum_le_sum (s := Finset.univ) (fun a _ => bound z hz (flatColumns r F z x a))
  rw [←Finset.mul_sum] at S
  have scale := fiberScale_nonneg k z
  calc _ ≤ fiberScale k z * 2^p * (B * ∑ a, mass (flatColumns r F z x a)) := by
         exact mul_le_mul (mul_le_mul_of_nonneg_left P scale) S
           (Finset.sum_nonneg (fun _ _ => mass_nonneg _)) (mul_nonneg scale (by positivity))
       _ = _ := by ring

theorem flat_nonneg (k n : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) (x : Cols s q p → ℂ) :
    0 ≤ flatPenalty k n r F z x :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (fiberScale_nonneg k z) (Finset.sum_nonneg (fun _ _ => mass_nonneg _)))

theorem flat_measurable (k n : ℕ) (r : ℝ) (F : Frame s t q) {x : Z s → Cols s q p → ℂ}
    (hx : ∀ u, Measurable (fun z => x z u)) : Measurable (fun z => flatPenalty k n r F z (x z)) := by
  have f : Measurable (@fiberScale s k) := (continuous_weight s).measurable.div ((ProjectiveHilbertGauge.continuous_den.pow k).measurable)
  have h (a : Index s t) (J : Face s p) : Measurable (fun z => flatColumns r F z (x z) a J) :=
    Finset.measurable_sum _ (fun u _ => (continuous_column r F a u).measurable.mul (hx _))
  exact (Complex.continuous_re.measurable.comp (attenuation_smooth n).continuous.measurable).mul
    (f.mul (Finset.measurable_sum _ (fun a _ => Finset.measurable_sum _ (fun J _ => (h a J).norm.pow_const 2))))

theorem projective_measurable (k : ℕ) (r : ℝ) (F : Frame s t q) {x : Z s → Cols s q p → ℂ}
    (hx : ∀ u, Measurable (fun z => x z u)) : Measurable (fun z => projectiveEnergy k r F z (x z)) := by
  have h (a : Rows s t p) (u : Cols s q p) : Measurable (fun z => ProjectiveHilbertGauge.gauge p k r F z a u) :=
    ((continuous_gauge p k r F).matrix_elem a u).measurable
  exact Finset.measurable_sum _ (fun a _ =>
    (Finset.measurable_sum _ (fun u _ => (h a u).mul (hx u))).norm.pow_const 2)

theorem global_integral (k n : ℕ) (r : ℝ) (F : Frame s t q) {x : Z s → Cols s q p → ℂ}
    (hx : ∀ u, Measurable (fun z => x z u)) (ix : Integrable (fun z => projectiveEnergy k r F z (x z))) :
    Integrable (fun z => flatPenalty k n r F z (x z)) ∧
    (∫ z, flatPenalty k n r F z (x z)) ≤ (Fintype.card (Equiv.Perm (Fin p)):ℝ) * ∫ z, projectiveEnergy k r F z (x z) := by
  have h := ae_of_all volume (fun z => global_comparison k n r F z (x z))
  have i := ix.const_mul (Fintype.card (Equiv.Perm (Fin p)):ℝ)
  constructor
  · apply i.mono' (flat_measurable k n r F hx).aestronglyMeasurable
    filter_upwards [h] with z hz
    rwa [Real.norm_eq_abs,abs_of_nonneg (flat_nonneg ..)]
  · rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ (fun z => flat_nonneg k n r F z (x z))) i h

theorem local_integral (s p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {t q : ℕ} (k n : ℕ) (r : ℝ) (F : Frame s t q) {x : Z s → Cols s q p → ℂ}
    (S : Set (Z s)), MeasurableSet S → S ⊆ {z | den 1 z ≤ 2} →
    (∀ u, Measurable (fun z => x z u)) → Integrable (fun z => flatPenalty k n r F z (x z)) →
    IntegrableOn (fun z => projectiveEnergy k r F z (x z)) S ∧
    (∫ z in S, projectiveEnergy k r F z (x z)) ≤ C * ∫ z, flatPenalty k n r F z (x z) := by
  obtain ⟨C,hC,bound⟩ := local_comparison s p
  refine ⟨C,hC,?_⟩
  intro t q k n r F x S hS hs hx ii
  have h : ∀ᵐ z ∂volume.restrict S, projectiveEnergy k r F z (x z) ≤ C*flatPenalty k n r F z (x z) :=
    (ae_restrict_iff' hS).mpr (ae_of_all _ (fun z hz => bound k n r F z (hs hz) (x z)))
  have i := (ii.const_mul C).integrableOn (s := S)
  constructor
  · apply i.mono' (projective_measurable k r F hx).aestronglyMeasurable
    filter_upwards [h] with z hz
    rwa [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ projectiveEnergy k r F z (x z) from mass_nonneg _)]
  · rw [←integral_const_mul]
    apply (integral_mono_of_nonneg (ae_of_all _ (fun z => mass_nonneg _)) i h).trans
    exact setIntegral_le_integral (ii.const_mul C) (ae_of_all _ (fun z => mul_nonneg hC (flat_nonneg k n r F z (x z))))

#print axioms global_integral
#print axioms local_integral
#print axioms global_comparison
#print axioms local_comparison
end ADMath.AffineProjectiveComparison
