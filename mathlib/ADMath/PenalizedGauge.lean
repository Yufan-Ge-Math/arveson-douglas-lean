import ADMath.PenalizedExteriorGap
import ADMath.ChernStrongCore
import ADMath.ProjectiveHilbertGauge

/-! A rectangular square root and a continuous left inverse for the
full affine penalty metric, in the exact coordinates of the graph core. -/
noncomputable section
open Matrix
open scoped ComplexConjugate ContDiff
namespace ADMath.PenalizedGauge
open ProjectiveCurvature PenalizedNakano KahlerChern ChartMetricGreen ChernWeightedExhaustion
variable {s t q : ℕ}

abbrev height (s t : ℕ) := Fintype.card (Index s t)

def gauge (k n : ℕ) (r : ℝ) (F : Frame s t q) : Gauge s q (height s t) := fun j u z =>
  (Real.sqrt (scale k n z):ℂ) * physicalColumns r F z ((Fintype.equivFin _).symm j) u

def decoder (k n : ℕ) (r : ℝ) (F : Frame s t q) : Gauge s (height s t) q := fun u j z =>
  ∑ v, inverse (metric k n r F) u v z * conj (gauge k n r F j v z)

theorem gauge_cont (k n : ℕ) (r : ℝ) (F : Frame s t q) (j u) : Continuous (gauge k n r F j u) := by
  have den := @ProjectiveHilbertGauge.continuous_den s
  have cont : Continuous (@scale s k n) :=
    ((Real.continuous_exp.comp (continuous_const.mul AffineCurvatureBarrier.penalty_smooth.continuous)).mul
      ((den.pow (s+1)).inv₀ (fun z => pow_ne_zero _ (den_pos 1 z).ne'))).mul
      ((den.pow k).inv₀ (fun z => pow_ne_zero _ (den_pos 1 z).ne'))
  exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp cont)).mul (ProjectiveHilbertGauge.continuous_column ..)

theorem decoder_cont (k n : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (u j) : Continuous (decoder k n r F u j) :=
  continuous_finset_sum _ fun v _ =>
    ((MatrixBochner.inverse_smooth _ (metric_smooth k n hr F) (metric_nd k n hr hF) u v).continuous).mul
      (Complex.continuous_conj.comp (gauge_cont k n r F j v))

theorem gram (k n : ℕ) (r : ℝ) (F : Frame s t q) (z : Z s) (u v : Fin q) :
    metric k n r F u v z = ∑ j, conj (gauge k n r F j u z)*gauge k n r F j v z := by
  let A := physicalColumns r F z
  let e := (Fintype.equivFin (Index s t)).symm
  have base : physicalGram r F u v z = ∑ a, conj (A a u)*A a v :=
    congrArg (fun B : Matrix (Fin q) (Fin q) ℂ => B u v) (physical_eq r F z)
  have mat := congrArg (fun B : Matrix (Fin q) (Fin q) ℂ => B u v) (metric_matrix k n r F z)
  change metric k n r F u v z = (scale k n z : ℂ)*physicalGram r F u v z at mat
  rw [mat,base,Finset.mul_sum,←e.sum_comp (fun a => (scale k n z:ℂ)*(conj (A a u)*A a v))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [gauge,map_mul,Complex.conj_ofReal]
  have sq : ((Real.sqrt (scale k n z):ℝ):ℂ)^2 = (scale k n z:ℂ) := by
    exact_mod_cast Real.sq_sqrt (scale_pos k n z).le
  change (scale k n z:ℂ)*(conj (A (e j) u)*A (e j) v) =
    ((Real.sqrt (scale k n z):ℂ)*conj (A (e j) u))*((Real.sqrt (scale k n z):ℂ)*A (e j) v)
  linear_combination - (conj (A (e j) u) * A (e j) v) * sq

theorem left (k n : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F) :
    ChernStrongCore.Left (gauge k n r F) (decoder k n r F) := by
  intro z v u
  let H := metric k n r F
  let G : Matrix (Fin (height s t)) (Fin q) ℂ := fun j v => gauge k n r F j v z
  have gramEq : G.conjTranspose * G = matrix H z := by ext a b; exact (gram k n r F z a b).symm
  have e : (matrix H z)⁻¹ * G.conjTranspose * G = 1 := by
    rw [Matrix.mul_assoc,gramEq,(matrix H z).nonsing_inv_mul (metric_nd k n hr hF z)]
  change (((matrix H z)⁻¹ * G.conjTranspose).mulVec (G.mulVec v)) u = v u
  rw [Matrix.mulVec_mulVec,e,Matrix.one_mulVec]

theorem physical_gauge (k n : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F) :
    (∀ j m, Continuous (gauge k n r F j m)) ∧ (∀ m j, Continuous (decoder k n r F m j)) ∧
      ChernStrongCore.Left (gauge k n r F) (decoder k n r F) ∧
      ∀ z u v, metric k n r F u v z = ∑ j, conj (gauge k n r F j u z)*gauge k n r F j v z :=
  ⟨gauge_cont k n r F,decoder_cont k n hr hF,left k n hr hF,gram k n r F⟩

#print axioms physical_gauge
end ADMath.PenalizedGauge
