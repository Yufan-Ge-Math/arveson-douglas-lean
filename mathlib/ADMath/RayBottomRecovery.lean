import ADMath.RayHilbertHorizontal
import ADMath.WeakWeightedDivision

/-! Extraction of the homogeneous polynomial lift from the bottom physical
Hilbert space in the identity chart. The fixed-degree coefficient comparison
is used only for integrability and does not enter the division constant. -/
noncomputable section
open Matrix Set Filter MeasureTheory MvPolynomial
open scoped Topology ContDiff ENNReal ComplexConjugate ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayBottomRecovery
open RayResolution RayChartPair RayHilbertSection RayHilbertHorizontal CenteredGluing
open ProjectiveCurvature ProjectiveHilbertGauge ProjectiveFormGreen ProjectiveCochainSections
open ProjectiveMeasure ProjectiveInvariance ProjectiveGluingEstimate ProjectiveChartTransport
open ProjectiveChartVolume MovingTensorNorm ResolutionEmbedding TensorMetric WeakWeightedDivision
open SphereMoments SphereLift WeakProjectiveSections ProjectiveAtlas
variable {s : ℕ}

abbrev generator (M : Model s) (i : Fin (M.rank 1)) := M.B 0 i (0:Fin 1)

theorem tensor_lower {d t : ℕ} (v : Vector d) (hv : energy v = 1) {r : ℝ} (hr : 0<r)
    (h1 : r≤1) (u : Tensor d t) :
    energy u ≤ (r^2)⁻¹^t * energy (power (TensorMetric.transverse v r) u) := by
  let N : Matrix (Fin d) (Fin d) ℂ := 1
  have idM (c : Vector d) : act N c=c := by funext i; simp [N,act,Matrix.one_apply,ite_mul]
  have h := tensorize N (TensorMetric.transverse v r) (inv_nonneg.mpr (sq_nonneg _)) (fun c => by
    rw [idM,←div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos hr),mul_comm]
    exact transverse_lower v c hv hr.le h1) u
  simpa only [N,UnitaryResolution.power_id] using h

theorem coefficient_bound (M : Model s) (h1 : M.r≤1) :
    ∃ K : ℝ, 0≤K ∧ ∀ (z : Z s) (c : Fin (M.rank 1) → ℂ) (i : Fin (M.rank 1)),
      ‖c i‖^2 ≤ K * tensorEnergy M.r (assemble (embed M.B 0) c) (affine z) := by
  let N : Model s := { M with r:=1, positive:=zero_lt_one }
  let x := affineUnit (0:Z s)
  let T := physicalMap M.B 0 1 (hopf x)
  have inj : Function.Injective T := N.physical_injective 0 (Nat.zero_le _) (hopf x)
  obtain ⟨K,hK,h⟩ := T.injective_iff_antilipschitz.mp inj
  have pos : 0≤(M.r^2)⁻¹^M.D := by positivity
  refine ⟨(K:ℝ)^2 * (M.r^2)⁻¹^M.D,mul_nonneg (sq_nonneg _) pos,?_⟩
  intro z c i
  have coe : ‖c‖≤(K:ℝ)*‖T c‖ := by simpa using h.le_mul_dist c 0
  have a := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _))).mpr
    ((norm_le_pi_norm c i).trans coe)
  have unit : TensorMetric.transverse (WeightedDivision.coord x) 1=(1:Matrix _ _ ℂ) :=
    ResolutionScaling.transverse_one _
  have eq : ‖T c‖^2=energy (assemble (embed M.B 0) c) := by
    rw [show ‖T c‖^2=_ from physicalMap_sq ..,tensorEnergy_hopf]
    change energy (power (TensorMetric.transverse (WeightedDivision.coord x) 1) _) = _
    rw [unit,UnitaryResolution.power_id]
  have lower := tensor_lower _ (WeightedDivision.coord_unit (affineUnit z)) M.positive h1
    (assemble (embed M.B 0) c)
  change _ ≤ _ * tensorEnergy _ _ (hopf (affineUnit z))
  rw [tensorEnergy_hopf,mul_assoc]
  rw [mul_pow,eq] at a
  exact a.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left lower (sq_nonneg (K:ℝ)))

private def zeroFace (s : ℕ) : AlternatingGram.Face s 0 := ⟨∅,rfl⟩
private def zeroUnique (s : ℕ) : Unique (AlternatingGram.Face s 0) where
  default := zeroFace s
  uniq a := Subtype.ext (Finset.card_eq_zero.mp a.property)

theorem weight_zero (k : ℕ) (z : Z s) :
    (factor 0 k z)^2=weight z*(‖affineVec z‖⁻¹^k)^2 := by
  have hp := weight_pos z
  have hn := den_pos 1 z
  simp only [factor,pow_zero,mul_one,Fintype.card_unique,Nat.cast_one,div_one]
  rw [Real.sq_sqrt (div_nonneg hp.le (pow_pos hn _).le), ChartPhysicalTensor.den_norm]
  simp only [inv_pow,←pow_mul,div_eq_mul_inv,Nat.mul_comm 2 k]

theorem zero_encoded {t q : ℕ} (k : ℕ) (r : ℝ) (P : Frame s t q) (z : Z s)
    (v : EuclideanSpace ℂ (Cols s q 0)) :
    ‖lin (gauge 0 k r P z) v‖^2 =
      weight z * (‖affineVec z‖⁻¹^k)^2 *
        ∑ b, ‖(ChartMetricGreen.physicalColumns r P z).mulVec
          (fun i => v (enc s 0 q (zeroFace s,i))) b‖^2 := by
  letI := zeroUnique s
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,Fintype.sum_unique,←weight_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have eq : (gauge 0 k r P z).mulVec (fun i => v i) (default,b) =
      (factor 0 k z:ℂ) * (ChartMetricGreen.physicalColumns r P z).mulVec
        (fun i => v (enc s 0 q (zeroFace s,i))) b := by
    change (∑ i, gauge 0 k r P z (default,b) i * v i) = _
    rw [←(enc s 0 q).sum_comp,Fintype.sum_prod_type,Fintype.sum_unique]
    simp only [ProjectiveHilbertGauge.gauge,Equiv.symm_apply_apply,AlternatingGram.alternates,Matrix.det_isEmpty,mul_one]
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]; rfl
  change ‖(gauge 0 k r P z).mulVec (fun i => v i) (default,b)‖^2=_
  rw [eq,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

def bottomMass (M : Model s) (B : FrameAt M (standard s) 0) (u : Space M B 0) (z : Z s) :=
  fiber M.D (Order M 0) (generator M) M.r z (bottom M B u z)

theorem mass_formula (M : Model s) (B : FrameAt M (standard s) 0) (u : Space M B 0) (z : Z s) :
    bottomMass M B u z = (‖affineVec z‖⁻¹^(Order M 0))^2 *
      tensorEnergy M.r (assemble (embed M.B 0) (bottom M B u z)) (affine z) := by
  let a : ℂ := ((‖affineVec z‖⁻¹:ℝ):ℂ)^(Order M 0)
  let T := TensorMetric.transverse (WeightedDivision.coord (affineUnit z)) M.r
  let c := bottom M B u z
  have eq : (fun w => ∑ i, a*c i*TensorDerivative.tensor M.D (generator M i) w) =
      a • assemble (embed M.B 0) c := by
    funext w; simp [assemble,embed,mul_assoc,Finset.mul_sum]
  change (∑ w, ‖power T _ w‖^2)= _ * tensorEnergy _ _ (hopf _)
  rw [eq,tensorEnergy_hopf]
  change energy (power T (a • assemble _ c))=_ * energy (power T (assemble _ c))
  have h (w) : power T (a • assemble (embed M.B 0) c) w =
      a * power T (assemble (embed M.B 0) c) w := by
    simp only [power,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  simp only [energy,h,norm_mul,mul_pow,←Finset.mul_sum,a,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_inv,abs_norm]
  rfl

theorem norm_density (M : Model s) (B : FrameAt M (standard s) 0) (u : Space M B 0) :
    (fun z => ‖u.val z‖^2) =ᵐ[volume] fun z => weight z*bottomMass M B u z := by
  have h := HilbertGauge.realizes volume _ _ (reconstruct 0 (Order M 0) M.positive B.orth) u
  filter_upwards [h] with z hz
  rw [←hz,zero_encoded,mass_formula,←mul_assoc]
  congr 1
  have e := B.sq z (bottom M B u z)
  rw [bottom_def,LinearEquiv.apply_symm_apply,standard_point] at e
  exact e

theorem energy_integral (M : Model s) (B : FrameAt M (standard s) 0) (u : Space M B 0) :
    Integrable (bottomMass M B u) (chartMeasure s) ∧
      (∫ z, bottomMass M B u z ∂chartMeasure s) = ‖u‖^2 := by
  have eq := norm_density M B u
  have meas := (continuous_weight s).measurable.ennreal_ofReal
  have finite : ∀ᵐ z : Z s ∂volume, ENNReal.ofReal (weight z)<⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have real (z : Z s) : (ENNReal.ofReal (weight z)).toReal=weight z := ENNReal.toReal_ofReal (weight_pos _).le
  rw [chartMeasure,integrable_withDensity_iff_integrable_smul' meas finite,
    integral_withDensity_eq_integral_toReal_smul meas finite]
  simp only [real,smul_eq_mul]
  refine ⟨((Lp.memLp u.val).norm.integrable_sq).congr eq,?_⟩
  rw [←integral_congr_ae eq]
  have h := MeasureTheory.L2.inner_def (𝕜:=ℂ) u.val u.val
  simp only [inner_self_eq_norm_sq_to_K] at h
  change (‖u.val‖:ℂ)^2 = ∫ z, (‖u.val z‖:ℂ)^2 at h
  simp only [←Complex.ofReal_pow] at h
  rw [integral_complex_ofReal] at h
  exact (Complex.ofReal_injective h).symm

theorem closed_linear {q t : ℕ} (A : (Fin q → ℂ) →ₗ[ℂ] (Fin t → ℂ))
    (v : Z s → Fin q → ℂ) (hv : ∀ i, WeakDolbeault.Closed (fun z => v z i)) (j : Fin t) :
    WeakDolbeault.Closed (fun z => A (v z) j) := by
  let a := fun i : Fin q => A (fun k => if i=k then 1 else 0) j
  have e (z) : A (v z) j = ∑ i, a i*v z i := by
    simpa only [a,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using
      congrFun (A.pi_apply_eq_sum_univ (v z)) j
  simp_rw [e]
  have hu i := ((hv i).1).locallyIntegrableOn (Set.univ)
  refine ⟨locallyIntegrable_finset_sum _ (fun i _ => (hv i).1.smul (a i)),?_⟩
  intro k ψ smooth hc
  have test : WeakExteriorDolbeault.Test univ ψ := ⟨smooth,hc,subset_univ _⟩
  have it i := WeakExteriorDolbeault.integrable_pair (hu i) (WeakExteriorDolbeault.derivative_test test k)
  simp only [Finset.sum_mul,mul_assoc,integral_finset_sum _ (fun i _ => (it i).const_mul _),
    integral_const_mul,(hv _).2 k ψ smooth hc, mul_zero,Finset.sum_const_zero]

theorem closed_coeff (M : Model s) (B : FrameAt M (standard s) 0) (u : Space M B 0)
    (h : (u,0) ∈ (ProjectiveMaximal.dbar 0 (Order M 0) M.positive B.orth).graph)
    (i : Fin (M.rank 1)) : WeakDolbeault.Closed (fun z => bottom M B u z i) :=
  closed_linear B.A.symm.toLinearMap _ (ProjectiveMaximal.closed_bottom _ _ _ h) i

theorem scalar_line (M : Model s) (B : FrameAt M (standard s) 0) (u : Space M B 0)
    (i : Fin (M.rank 1)) (z : Z s) :
    lineSquare (Order M 0) (fun y => bottom M B u y i) z =
      (‖affineVec z‖⁻¹^(Order M 0))^2 * ‖bottom M B u z i‖^2 := by
  have eq : ‖affineVec z‖^2 = 1+AffineGaussian.squareNorm z := ProjectiveChordal.norm_affine_sq z |>.trans
    (congrArg (1+·) (PiLp.norm_sq_eq_of_L2 _ _))
  rw [lineSquare,←eq,div_eq_inv_mul]
  simp only [inv_pow,←pow_mul,Nat.mul_comm 2 (Order M 0)]

theorem line_integrable (M : Model s) (hr : M.r ≤ 1) (B : FrameAt M (standard s) 0) (u : Space M B 0)
    (h : (u,0) ∈ (ProjectiveMaximal.dbar 0 (Order M 0) M.positive B.orth).graph)
    (i : Fin (M.rank 1)) : Integrable (lineSquare (Order M 0) (fun z => bottom M B u z i)) (chartMeasure s) := by
  obtain ⟨K,hK,bd⟩ := coefficient_bound M hr
  have abscont : chartMeasure s ≪ volume := withDensity_absolutelyContinuous ..
  have vv := ((closed_coeff M B u h i).1.aestronglyMeasurable.mono_ac abscont).norm.pow 2
  have dc : Continuous (fun z : Z s => (1+AffineGaussian.squareNorm z)^(Order M 0)) := by
    unfold AffineGaussian.squareNorm; fun_prop
  apply ((energy_integral M B u).1.const_mul K).mono'
    (vv.mul ((dc.inv₀ (fun z => pow_ne_zero _ (by linarith [AffineGaussian.sq_nonnegative z] : (1:ℝ)+_≠0))).aestronglyMeasurable))
  apply Filter.Eventually.of_forall
  intro z
  change ‖lineSquare (Order M 0) (fun y => bottom M B u y i) z‖ ≤ _
  rw [scalar_line,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),mass_formula]
  exact (mul_le_mul_of_nonneg_left (bd z _ i) (sq_nonneg _)).trans_eq (by ring)

def extract (M : Model s) (hr : M.r ≤ 1) (B : FrameAt M (standard s) 0) (u : Space M B 0)
    (h : Poly (s+1)) (C : ℝ)
    (closed : (u,0) ∈ (ProjectiveMaximal.dbar 0 (Order M 0) M.positive B.orth).graph)
    (augment : ∀ᵐ z ∂volume, eval (fun i => vec (standard s) z i) h =
      RayPrecorrection.polynomialMap M (standard s) 0 z (bottom M B u z) (0:Fin 1))
    (bound : ‖u‖^2 ≤ C*(∫ x, descend (valueSq h) x ∂projectiveVolume s)) :
    WeakLiftAt (generator M) M.D (Order M 0) M.r C h where
  coeff i z := bottom M B u z i
  closed := closed_coeff M B u closed
  squareIntegrable := line_integrable M hr B u closed
  augment := by
    filter_upwards [augment] with z hz
    simp only [ResolutionTensors.chart_eval]
    exact hz
  estimate := (energy_integral M B u).2.trans_le bound

#print axioms extract
end ADMath.RayBottomRecovery
