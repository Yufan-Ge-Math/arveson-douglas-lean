import ADMath.FixedAffinePartition
import ADMath.AffineProjectiveComparison

/-! Intrinsic energy of a cutoff-supported affine solution and its
Leibniz error, independent of frame condition number and twist degree. -/
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate ContDiff
namespace ADMath.FixedCutoffResidual
open ProjectiveCurvature ProjectiveFormGreen ProjectiveHilbertGauge AlternatingGram
open AffineProjectiveComparison MatrixExteriorBochner
open ChartGreen (Scalar)
variable {s t q p : ℕ}

def er (J : Face s (p+1)) (i : Fin s) (hi : i∈J.val) : Face s p :=
  ⟨J.val.erase i,by rw [Finset.card_erase_of_mem hi,J.property,Nat.succ_sub_one]⟩

def symbol (a : Z s) (x : Face s p → ℂ) (J : Face s (p+1)) : ℂ :=
  ∑ i, if hi : i∈J.val then KahlerForm.sign (J.val.erase i) i * a i * x (er J i hi) else 0

def image (a : Z s) (x : Cols s q p → ℂ) (v : Cols s q (p+1)) : ℂ :=
  let J := (enc s (p+1) q).symm v
  symbol a (fun K => x (enc s p q (K,J.2))) J.1

def ordered (p : ℕ) (u : Forms s q) (z : Z s) (v : Cols s q p) :=
  let J := (enc s p q).symm v
  u J.1.val J.2 z

theorem image_escape (χ : Scalar s) (u : Forms s q) (z : Z s) :
    ordered (p+1) (ChernWeightedExhaustion.escape true (ChernJointCore.insertion s) χ u) z =
      image (fun i => wirtinger true i χ z) (ordered p u z) := by
  funext j
  obtain ⟨⟨J,v⟩,rfl⟩ := (enc s (p+1) q).surjective j
  simp only [ordered,image,symbol,Equiv.symm_apply_apply,ChernWeightedExhaustion.escape,ChernJointCore.insertion,
    ExteriorIncidence.wedge]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈J.val
  · simp [hi,er,ite_mul,mul_assoc]
  · simp [hi]

theorem commute (r : ℝ) (F : Frame s t q) (z a : Z s) (x : Cols s q p → ℂ) (v : Index s t) (J : Face s (p+1)) :
    flatColumns r F z (image a x) v J = symbol a (flatColumns r F z x v) J := by
  simp only [flatColumns,image,symbol,Equiv.symm_apply_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈J.val
  · simp only [hi,dif_pos,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  · simp [hi]

def wedgeBound (s p : ℕ) (G : ℝ) := (Fintype.card (Face s (p+1)):ℝ)*((s:ℝ)*G)^2

theorem wedge_nonnegative (s p : ℕ) (G : ℝ) : 0 ≤ wedgeBound s p G := by unfold wedgeBound; positivity

theorem wedge_estimate (a : Z s) {G : ℝ} (g0 : 0≤G) (ha : ∀ i, ‖a i‖ ≤ G)
    (x : Face s p → ℂ) : mass (symbol a x) ≤ wedgeBound s p G * mass x := by
  have b (K : Face s p) : ‖x K‖ ≤ Real.sqrt (mass x) := Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f:=fun K => ‖x K‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ K))
  have one (J : Face s (p+1)) : ‖symbol a x J‖ ≤ ((s:ℝ)*G)*Real.sqrt (mass x) := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _i : Fin s, G*Real.sqrt (mass x) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i∈J.val
        · simp only [hi,dif_pos,norm_mul,KahlerForm.sign,norm_pow,norm_neg,norm_one,one_pow,one_mul]
          exact mul_le_mul (ha i) (b _) (norm_nonneg _) g0
        · simp [hi,mul_nonneg g0 (Real.sqrt_nonneg _)]
      _ = _ := by simp [mul_assoc]
  unfold mass wedgeBound
  calc
    _ ≤ ∑ _J : Face s (p+1), ((s:ℝ)*G)^2 * mass x := by
      apply Finset.sum_le_sum
      intro J _
      have g := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (one J)
      have m0 : 0 ≤ mass x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      simpa only [mul_pow,Real.sq_sqrt m0] using g
    _ = _ := by simp [mul_assoc,mass]

theorem flat_error (k n : ℕ) (r : ℝ) (F : Frame s t q) (z a : Z s) (x : Cols s q p → ℂ)
    {G : ℝ} (g0 : 0≤G) (ha : ∀ i, ‖a i‖ ≤ G) :
    flatPenalty k n r F z (image a x) ≤ wedgeBound s p G * flatPenalty k n r F z x := by
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => wedge_estimate a g0 ha (flatColumns r F z x v))
  rw [←Finset.mul_sum] at bound
  have eq (v : Index s t) : flatColumns r F z (image a x) v = symbol a (flatColumns r F z x v) := funext (commute r F z a x v)
  simp only [flatPenalty,flatEnergy,eq]
  calc
    _ ≤ (ScalarChernTwist.attenuation n z).re*(fiberScale k z*(wedgeBound s p G*∑ v, mass (flatColumns r F z x v))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound
        (div_nonneg (ProjectiveChartVolume.weight_pos z).le (pow_nonneg (den_pos 1 z).le _))) (Real.exp_pos _).le
    _ = _ := by ring

theorem flat_mul (k n : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) (x : Cols s q p → ℂ) (c : ℂ) :
    flatPenalty k n r F z (c • x) = ‖c‖^2*flatPenalty k n r F z x := by
  have sm (v J) : flatColumns r F z (c • x) v J = c*flatColumns r F z x v J := by
    simp only [flatColumns,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [flatPenalty,flatEnergy,mass,sm,norm_mul,mul_pow,←Finset.mul_sum]
  ring

private theorem proj_zero (k : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) :
    projectiveEnergy k r F z (0 : Cols s q p → ℂ) = 0 := by simp [projectiveEnergy,mass]

theorem chart_error (s p : ℕ) {G : ℝ} (g0 : 0≤G) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {q t : ℕ} (k n : ℕ) (r : ℝ) (F : Frame s t q) (χ : Scalar s),
    (tsupport χ ⊆ {z | den 1 z ≤ 2}) → (∀ i z, ‖wirtinger true i χ z‖≤G) →
    ∀ (z : Z s) (x : Cols s q p → ℂ), projectiveEnergy k r F z (image (fun i => wirtinger true i χ z) x) ≤
      C*flatPenalty k n r F z x := by
  obtain ⟨B,b0,bound⟩ := local_comparison s (p+1)
  refine ⟨B*wedgeBound s p G,mul_nonneg b0 (wedge_nonnegative ..),?_⟩
  intro q t k n r F χ inside grad z x
  by_cases hz : z∈tsupport χ
  · rw [mul_assoc]
    exact (bound k n r F z (inside hz) _).trans (mul_le_mul_of_nonneg_left
      (flat_error k n r F z _ x g0 (fun i => grad i z)) b0)
  · have zero (i) : wirtinger true i χ z = 0 := by
      change (2:ℂ)⁻¹*(fderiv ℝ χ z _ + _*fderiv ℝ χ z _) = 0
      simp [fderiv_of_not_mem_tsupport (𝕜:=ℝ) hz]
    have vanish : image (fun i => wirtinger true i χ z) x = 0 := by
      funext J
      simp only [image,symbol,zero,mul_zero,zero_mul,Pi.zero_apply]
      apply Finset.sum_eq_zero
      intro i _
      split <;> rfl
    rw [vanish,proj_zero]
    exact mul_nonneg (mul_nonneg b0 (wedge_nonnegative ..)) (flat_nonneg ..)

theorem chart_value (s p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {q t : ℕ} (k n : ℕ) (r : ℝ) (F : Frame s t q) (χ : Scalar s),
    (tsupport χ ⊆ {z | den 1 z ≤ 2}) → (∀ z, ‖χ z‖≤1) →
    ∀ (z : Z s) (x : Cols s q p → ℂ), projectiveEnergy k r F z (χ z • x) ≤ C*flatPenalty k n r F z x := by
  obtain ⟨B,b0,bound⟩ := local_comparison s p
  refine ⟨B,b0,?_⟩
  intro q t k n r F χ inside hx z x
  by_cases hz : z∈tsupport χ
  · apply (bound k n r F z (inside hz) _).trans
    rw [flat_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (flat_nonneg ..)
      (by simpa using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr (hx z))) b0
  · have h : χ z = 0 := (not_mem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds
    rw [h,zero_smul,proj_zero]
    exact mul_nonneg b0 (flat_nonneg ..)

private theorem integral_bound {f g : Z s → ℝ} {C : ℝ} (hf : Measurable f) (h0 : ∀ z, 0≤f z)
    (ig : Integrable g) (bound : ∀ z, f z ≤ C*g z) :
    Integrable f ∧ (∫ z, f z) ≤ C * ∫ z, g z := by
  have i := ig.const_mul C
  have self := i.mono' hf.aestronglyMeasurable (ae_of_all _ (fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h0 z)]; exact bound z))
  exact ⟨self,by rw [←integral_const_mul]; exact integral_mono self i bound⟩

private theorem image_measurable {χ : Scalar s} (hχ : ChartGreen.Smooth χ) {x : Z s → Cols s q p → ℂ}
    (hx : ∀ j, Measurable (fun z => x z j)) (j) :
    Measurable (fun z => image (fun i => wirtinger true i χ z) (x z) j) := by
  let J := (enc s (p+1) q).symm j
  change Measurable (fun z => ∑ i, if hi : i∈J.1.val then _ else 0)
  apply Finset.measurable_sum
  intro i _
  by_cases hi : i∈J.1.val
  · simp only [hi,dif_pos]
    exact (measurable_const.mul (w_smooth hχ true i).continuous.measurable).mul (hx _)
  · simp only [hi,dif_neg]
    exact measurable_const

/-- Both local prolongation estimates for the same finite partition. The two
constants depend only on the dimension and form degree. The gauge in the
integrals represents the actual projective probability measure. -/
theorem partition_bounds_smooth (s p : ℕ) :
    ∃ patches : Finset (ProjectiveMeasure.Base s), ∃ C : ℝ, 0 ≤ C ∧
      (∀ x, ∑ a∈patches, ProjectiveCutoffs.partition patches FixedAffinePartition.radius a x = 1) ∧
      (∀ a : patches, ChartGreen.Smooth (FixedAffinePartition.cutAt patches a) ∧ HasCompactSupport (FixedAffinePartition.cutAt patches a)) ∧
      (∀ a x, 0≤ProjectiveCutoffs.partition patches FixedAffinePartition.radius a x ∧ ProjectiveCutoffs.partition patches FixedAffinePartition.radius a x≤1) ∧
      ∀ (a : patches) {q t : ℕ} (k n : ℕ) (r : ℝ) (F : Frame s t q) (x : Z s → Cols s q p → ℂ),
      (∀ j, Measurable (fun z => x z j)) → Integrable (fun z => flatPenalty k n r F z (x z)) →
      let χ := FixedAffinePartition.cutAt patches a
      let f := fun z => projectiveEnergy k r F z ((χ z) • x z)
      let g := fun z => projectiveEnergy k r F z (image (fun i => wirtinger true i χ z) (x z))
      Integrable f ∧ Integrable g ∧ (∫ z, f z) ≤ C*∫ z, flatPenalty k n r F z (x z) ∧
        (∫ z, g z) ≤ C*∫ z, flatPenalty k n r F z (x z) := by
  obtain ⟨patches,_,unit,bounded,smooth,G,g0,gr⟩ := FixedAffinePartition.fixed s
  obtain ⟨A,a0,hA⟩ := chart_value s p
  obtain ⟨B,b0,hB⟩ := chart_error s p g0
  refine ⟨patches,max A B,a0.trans (le_max_left ..),unit,smooth,bounded,?_⟩
  intro a q t k n r F x mx ix
  let χ := FixedAffinePartition.cutAt patches a
  have inner : tsupport χ ⊆ {z | den 1 z≤2} := fun _ h => FixedAffinePartition.inner h
  have hχ := (smooth a).1
  have absχ (z) : ‖χ z‖ ≤ 1 := by
    obtain ⟨l,u⟩ := bounded (a:ProjectiveMeasure.Base s) (MovingTensorNorm.chart (CenteredFrames.centered a) z)
    simpa only [χ,FixedAffinePartition.cutAt,ProjectiveGluingEstimate.chartCut,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg l] using u
  have val := integral_bound
    (projective_measurable k r F (fun j => hχ.continuous.measurable.mul (mx j)))
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ix
    (fun z => hA k n r F χ inner absχ z (x z))
  have err := integral_bound
    (projective_measurable k r F (image_measurable hχ mx))
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ix
    (fun z => hB k n r F χ inner (gr a) z (x z))
  have nneg : 0 ≤ ∫ z, flatPenalty k n r F z (x z) := integral_nonneg fun z => flat_nonneg ..
  exact ⟨val.1,err.1,val.2.trans (mul_le_mul_of_nonneg_right (le_max_left ..) nneg),
    err.2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) nneg)⟩

theorem partition_bounds (s p : ℕ) :
    ∃ patches : Finset (ProjectiveMeasure.Base s), ∃ C : ℝ, 0 ≤ C ∧
      (∀ x, ∑ a∈patches, ProjectiveCutoffs.partition patches FixedAffinePartition.radius a x = 1) ∧
      ∀ (a : patches) {q t : ℕ} (k n : ℕ) (r : ℝ) (F : Frame s t q) (x : Z s → Cols s q p → ℂ),
      (∀ j, Measurable (fun z => x z j)) → Integrable (fun z => flatPenalty k n r F z (x z)) →
      let χ := FixedAffinePartition.cutAt patches a
      let f := fun z => projectiveEnergy k r F z ((χ z) • x z)
      let g := fun z => projectiveEnergy k r F z (image (fun i => wirtinger true i χ z) (x z))
      Integrable f ∧ Integrable g ∧ (∫ z, f z) ≤ C*∫ z, flatPenalty k n r F z (x z) ∧
        (∫ z, g z) ≤ C*∫ z, flatPenalty k n r F z (x z) := by
  obtain ⟨F,C,c,unit,_,_,bound⟩ := partition_bounds_smooth s p
  exact ⟨F,C,c,unit,bound⟩

#print axioms partition_bounds
#print axioms chart_error
#print axioms chart_value
end ADMath.FixedCutoffResidual
