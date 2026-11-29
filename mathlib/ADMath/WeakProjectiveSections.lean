import ADMath.WeightedAffineDegree
import ADMath.ProjectiveChartTransport
import ADMath.AffineHomogenization

/-! A distributionally holomorphic L² coefficient of O(B) on the full-volume
affine chart gives a unique homogeneous polynomial of precisely the prescribed
weight. No smoothness of intermediate solutions is used. -/
noncomputable section
open MeasureTheory MvPolynomial
namespace ADMath.WeakProjectiveSections
open ProjectiveCurvature ChartGreen WeakDolbeault WeakPolynomial WeightedAffineDegree
open ProjectiveChartVolume ProjectiveChartTransport
variable {s B : ℕ}

def lineSquare (B : ℕ) (u : Scalar s) (z : Z s) : ℝ :=
  ‖u z‖^2 / (1+AffineGaussian.squareNorm z)^B

theorem norm_comparison (z : Z s) :
    1+AffineGaussian.squareNorm z ≤ (1+s:ℝ)*(1+‖z‖)^2 := by
  have h : AffineGaussian.squareNorm z ≤ (s:ℝ)*‖z‖^2 := calc
    _ ≤ ∑ _ : Fin s, ‖z‖^2 := Finset.sum_le_sum fun i _ =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm z i)
    _ = _ := by simp
  nlinarith [norm_nonneg z, sq_nonneg ‖z‖,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (norm_nonneg z)]

theorem decay_of_lineSquare {u : Scalar s} (hu : LocallyIntegrable u volume)
    (h : Integrable (lineSquare B u) (chartMeasure s)) :
    Integrable (squareDecay (B+s+1) u) := by
  let N := B+s+1
  let C := (1+s:ℝ)^N / normalization s
  have pos : 0 < normalization s :=
    (weight_pos (0 : Z s)).trans_le (weight_le _)
  rw [chartMeasure,integrable_withDensity_iff_integrable_smul'
    ((continuous_weight s).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simp_rw [ENNReal.toReal_ofReal (weight_pos _).le,smul_eq_mul] at h
  have meas : AEStronglyMeasurable (squareDecay N u) volume := by
    unfold squareDecay; simp only [div_eq_mul_inv]
    exact (hu.aestronglyMeasurable.norm.pow _).mul
      (((continuous_const.add continuous_norm).pow _).inv₀ (fun z =>
        pow_ne_zero _ (by positivity : (1:ℝ)+‖z‖ ≠ 0))).aestronglyMeasurable
  apply (h.const_mul C).mono' meas
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold squareDecay; positivity)]
  have dpos : 0 < 1+AffineGaussian.squareNorm z := by linarith [AffineGaussian.sq_nonnegative z]
  have d : (1+AffineGaussian.squareNorm z)^N ≤ (1+s:ℝ)^N * (1+‖z‖)^(2*N) := by
    rw [pow_mul,←mul_pow]
    exact pow_le_pow_left₀ dpos.le (norm_comparison z) N
  change ‖u z‖^2/(1+‖z‖)^(2*N) ≤ C*(weight z * lineSquare B u z)
  have eqn : C*(weight z * lineSquare B u z) =
      (1+s:ℝ)^N * ‖u z‖^2 / (1+AffineGaussian.squareNorm z)^N := by
    dsimp only [C,weight,lineSquare,N]
    rw [show B+s+1=B+(s+1) by omega,pow_add]
    field_simp [pos.ne',dpos.ne']; rw [pow_add]; ring
  rw [eqn]
  apply (div_le_div_iff₀ (pow_pos (by positivity) _) (pow_pos dpos _)).mpr
  calc
    _ ≤ ‖u z‖^2 * ((1+s:ℝ)^N*(1+‖z‖)^(2*N)) := mul_le_mul_of_nonneg_left d (sq_nonneg _)
    _ = _ := by ring

theorem polynomial_eq_of_ae {p q : Poly s}
    (h : (fun z => eval z p) =ᵐ[volume] (fun z => eval z q)) : p = q := by
  apply MvPolynomial.funext
  exact congrFun (MeasureTheory.Measure.eq_of_ae_eq h
    (PolynomialSubmean.polynomial_continuous p) (PolynomialSubmean.polynomial_continuous q))

theorem homogeneous_representative {u : Scalar s} (hu : Closed u)
    (h : Integrable (lineSquare B u) (chartMeasure s)) :
    ∃! F : Poly (s+1), F.IsHomogeneous B ∧
      (fun z => eval z (AffineChart.restrict s F)) =ᵐ[volume] u := by
  have decay := decay_of_lineSquare hu.1 h
  obtain ⟨p,_,rep⟩ := represents hu (integrable_decay hu.1 decay)
  have sq : Integrable (squareDecay (B+s+1) (fun z => eval z p)) :=
    decay.congr (by filter_upwards [rep] with z hz; simp only [squareDecay,hz])
  obtain ⟨F,⟨hF,rest⟩,unique⟩ := AffineChart.existsUnique_homogeneous_lift (degree_le sq)
  refine ⟨F,⟨hF,by simpa only [rest] using rep⟩,?_⟩
  rintro Q ⟨hQ,qeq⟩
  exact unique Q ⟨hQ,polynomial_eq_of_ae (qeq.trans rep.symm)⟩

#print axioms homogeneous_representative
end ADMath.WeakProjectiveSections
