import ADMath.WeakDolbeault
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Weakly holomorphic coefficients with an integrable polynomial weight.
All regularized functions belong to a single finite-dimensional polynomial
space. Its restrictions to the full-measure convergence set are closed in
the topology of pointwise convergence. -/
noncomputable section
open MeasureTheory Set Metric Filter MvPolynomial ContinuousLinearMap
open scoped Topology ContDiff Convolution
namespace ADMath.WeakPolynomial
open WeakDolbeault ChartGreen ProjectiveCurvature
variable {s K : ℕ}

def decay (K : ℕ) (u : Scalar s) (y : Z s) := ‖u y‖ / (1+‖y‖)^K

def bump (s n : ℕ) : ContDiffBump (0 : Z s) where
  rIn := (1/((n:ℝ)+1))/2
  rOut := 1/((n:ℝ)+1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : 0 < 1/((n:ℝ)+1) := by positivity
    linarith

def kernel (s n : ℕ) (y : Z s) : ℂ := ((bump s n).normed volume y : ℝ)

theorem kernel_smooth (s n : ℕ) : Smooth (kernel s n) :=
  Complex.ofRealCLM.contDiff.comp (bump s n).contDiff_normed

theorem kernel_compact (s n : ℕ) : HasCompactSupport (kernel s n) :=
  ((bump s n).hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero

theorem kernel_support {n : ℕ} {y : Z s} (hy : kernel s n y ≠ 0) : ‖y‖ ≤ 1 := by
  have h : y ∈ Function.support ((bump s n).normed volume) := by
    intro hz; exact hy (by simp [kernel,hz])
  rw [ContDiffBump.support_normed_eq,mem_ball,dist_zero_right] at h
  have hr : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact h.le.trans hr

theorem kernel_converges {u : Scalar s} (hu : LocallyIntegrable u volume) :
    ∀ᵐ z, Tendsto (fun n => regularize u (kernel s n) z) atTop (𝓝 (u z)) := by
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := bump s) (K := 2) tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun n => by dsimp [bump]; linarith) hu
  filter_upwards [h] with z hz
  apply hz.congr
  intro n
  rw [regularize,convolution_lsmul_swap,convolution_def]
  apply integral_congr_ae
  filter_upwards with y
  simp [kernel,Complex.real_smul,mul_comm]

theorem regularize_growth {u : Scalar s} (hd : Integrable (decay K u))
    (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖regularize u (kernel s n) z‖ ≤ M*(1+‖z‖)^K := by
  obtain ⟨T,hT⟩ := (kernel_compact s n).exists_bound_of_continuous (kernel_smooth s n).continuous
  have tpos : 0 ≤ T := (norm_nonneg _).trans (hT 0)
  let J := ∫ y, decay K u y
  have jpos : 0 ≤ J := integral_nonneg fun y => div_nonneg (norm_nonneg _) (by positivity)
  refine ⟨T*2^K*J,by positivity,?_⟩
  intro z
  let F := fun y : Z s => u y * kernel s n (z-y)
  let A := T*2^K*(1+‖z‖)^K
  have apos : 0 ≤ A := by dsimp [A]; positivity
  have pt (y : Z s) : ‖F y‖ ≤ A * decay K u y := by
    by_cases h : kernel s n (z-y) = 0
    · simp only [F,h,mul_zero,norm_zero]
      exact mul_nonneg apos (div_nonneg (norm_nonneg _) (by positivity))
    have dest := kernel_support h
    have triangle := norm_sub_le z (z-y)
    rw [sub_sub_cancel] at triangle
    have bound : (1+‖y‖)^K ≤ 2^K*(1+‖z‖)^K := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg z]) _
    rw [show A*decay K u y = ‖u y‖ * (A/(1+‖y‖)^K) by dsimp [decay]; ring,show ‖F y‖ = ‖u y‖*‖kernel s n (z-y)‖ from norm_mul ..]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (hT _).trans
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [A,mul_assoc] using mul_le_mul_of_nonneg_left bound tpos
  calc
    ‖regularize u (kernel s n) z‖ ≤ ∫ y, ‖F y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, A * decay K u y := integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) (hd.const_mul A) (Eventually.of_forall pt)
    _ = T*2^K*J*(1+‖z‖)^K := by rw [integral_const_mul]; dsimp [J,A]; ring

theorem boundedDegree_limit (p : ℕ → Poly s) (degree : ∀ n, (p n).totalDegree ≤ K)
    {u : Scalar s} (conv : ∀ᵐ z, Tendsto (fun n => eval z (p n)) atTop (𝓝 (u z))) :
    ∃ P : Poly s, P.totalDegree ≤ K ∧ (fun z => eval z P) =ᵐ[volume] u := by
  let S := {z : Z s | Tendsto (fun n => eval z (p n)) atTop (𝓝 (u z))}
  let V := restrictTotalDegree (Fin s) ℂ K
  let L : V →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun v z => eval z.val v.val
      map_add' := by intro a b; ext z; simp
      map_smul' := by intro c v; ext z; simp [smul_eq_C_mul] }
  have hmem (n : ℕ) : (fun z : S => eval z.val (p n)) ∈ LinearMap.range L :=
    ⟨⟨p n,(mem_restrictTotalDegree _ _ _).mpr (degree n)⟩,rfl⟩
  have hlim : Tendsto (fun n => fun z : S => eval z.val (p n)) atTop (𝓝 (fun z => u z.val)) :=
    tendsto_pi_nhds.mpr fun z => z.property
  obtain ⟨P,hP⟩ := (LinearMap.range L).closed_of_finiteDimensional.mem_of_tendsto hlim
    (Eventually.of_forall hmem)
  refine ⟨P.val,(mem_restrictTotalDegree _ _ _).mp P.property,?_⟩
  filter_upwards [conv] with z hz
  exact congrFun hP ⟨z,hz⟩

theorem represents {u : Scalar s} (hu : Closed u) (hd : Integrable (decay K u)) :
    ∃ P : Poly s, P.totalDegree ≤ K ∧ (fun z => eval z P) =ᵐ[volume] u := by
  have each (n : ℕ) : ∃ p : Poly s, p.totalDegree ≤ K ∧ ∀ z, eval z p = regularize u (kernel s n) z := by
    obtain ⟨M,pos,bnd⟩ := regularize_growth hd n
    apply PolynomialGrowth.polynomial (M := M*2^K)
      (regularize_holomorphic hu (kernel_smooth s n) (kernel_compact s n))
    intro R hR w hw
    have hnorm : ‖w‖ ≤ 2*R := (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => (hw i).le
    calc
      _ ≤ M*(1+‖w‖)^K := bnd w
      _ ≤ M*(2*(2*R))^K := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) pos
      _ = _ := by rw [mul_pow,mul_assoc]
  choose p degree val using each
  apply boundedDegree_limit p degree
  simpa only [val] using kernel_converges hu.1

#print axioms boundedDegree_limit
#print axioms represents
end ADMath.WeakPolynomial
