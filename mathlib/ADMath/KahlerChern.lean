import ADMath.ProjectiveCurvature
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The Chern connection in a holomorphic trivialization. The connection
matrix uses the actual matrix inverse of the varying metric. All derivatives
below are real Fréchet derivatives combined into Wirtinger derivatives. -/
noncomputable section
open scoped ContDiff
open scoped BigOperators Topology ComplexConjugate
open ADMath.ProjectiveCurvature
namespace ADMath.KahlerChern

variable {s q t : ℕ}
abbrev Metric (s q : ℕ) := Fin q → Fin q → Z s → ℂ

def matrix (H : Metric s q) (z : Z s) : Matrix (Fin q) (Fin q) ℂ := fun u v => H u v z

def inverse (H : Metric s q) (u v : Fin q) (z : Z s) : ℂ := (matrix H z)⁻¹ u v

private theorem det_diff {A : Z s → Matrix (Fin q) (Fin q) ℂ} {x : Z s}
    (ha : ∀ u v, DifferentiableAt ℝ (fun z => A z u v) x) :
    DifferentiableAt ℝ (fun z => (A z).det) x := by
  classical
  simp_rw [Matrix.det_apply']
  apply DifferentiableAt.sum
  intro σ _
  apply DifferentiableAt.mul (differentiableAt_const _)
  have hp (S : Finset (Fin q)) :
      DifferentiableAt ℝ (fun z => ∏ k ∈ S, A z (σ k) k) x := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      simp only [Finset.prod_insert hk]
      exact (ha _ _).mul ih
  exact hp Finset.univ

private theorem matrix_zero {H : Metric s q}
    (h0 : ∀ u v, H u v 0 = if u=v then 1 else 0) : matrix H 0 = 1 := by
  ext u v
  exact (h0 u v).trans Matrix.one_apply.symm

private theorem inverse_zero {H : Metric s q} (h0 : ∀ u v, H u v 0 = if u=v then 1 else 0)
    (u v : Fin q) : inverse H u v 0 = if u=v then 1 else 0 := by
  simp [inverse,matrix_zero h0,Matrix.one_apply]

private theorem inverse_diff {H : Metric s q} (h0 : ∀ u v, H u v 0 = if u=v then 1 else 0)
    (hh : ∀ u v, DifferentiableAt ℝ (H u v) 0) (u v : Fin q) :
    DifferentiableAt ℝ (inverse H u v) 0 := by
  have hdet := det_diff (A := matrix H) hh
  have hn : (matrix H 0).det ≠ 0 := by simp [matrix_zero h0]
  unfold inverse
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  apply (hdet.inv hn).mul
  apply det_diff (A := fun z => (matrix H z).updateRow v (Pi.single u 1))
  intro i j
  by_cases h : i=v
  · simp only [Matrix.updateRow_apply,if_pos h]
    exact differentiableAt_const _
  · simpa only [Matrix.updateRow_apply,if_neg h] using hh i j

def dir (v : Z s) (f : Z s → ℂ) (z : Z s) := fderiv ℝ f z v

private theorem w_expand (b : Bool) (i : Fin s) (f : Z s → ℂ) (z : Z s) :
    wirtinger b i f z = (2:ℂ)⁻¹ * (dir (Pi.single i 1) f z +
    (if b then Complex.I else -Complex.I) * dir (Pi.single i Complex.I) f z) := rfl

private theorem w_const (b : Bool) (i : Fin s) (c : ℂ) (z : Z s) :
    wirtinger b i (fun _ => c) z = 0 := by simp [w_expand,dir]

private theorem w_congr {f g : Z s → ℂ} {z : Z s} (h : f =ᶠ[𝓝 z] g) (b : Bool) (i : Fin s) :
    wirtinger b i f z = wirtinger b i g z := by simp only [w_expand,dir,h.fderiv_eq]

/-- Differentiating the true inverse, at a center where the metric is the identity. -/
theorem inverse_first {H : Metric s q} (h0 : ∀ u v, H u v 0 = if u=v then 1 else 0)
    (hh : ∀ u v, DifferentiableAt ℝ (H u v) 0) (b : Bool) (i : Fin s) (u v : Fin q) :
    wirtinger b i (inverse H u v) 0 = -wirtinger b i (H u v) 0 := by
  have hn : (matrix H 0).det ≠ 0 := by simp [matrix_zero h0]
  have he := (det_diff (A := matrix H) hh).continuousAt.eventually_ne hn
  have hfg : (fun z => ∑ k, inverse H u k z * H k v z) =ᶠ[𝓝 0]
      fun _ => (if u=v then 1 else 0 : ℂ) := by
    apply he.mono
    intro z hz
    simpa only [Matrix.mul_apply,Matrix.one_apply] using congrArg
      (fun A : Matrix (Fin q) (Fin q) ℂ => A u v)
      ((matrix H z).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hz))
  have h := w_congr hfg b i
  rw [w_const,w_sum (fun k => (inverse_diff h0 hh u k).mul (hh k v))] at h
  simp only [w_prod (inverse_diff h0 hh u _) (hh _ v),h0,inverse_zero h0,ite_mul,
    one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at h
  linear_combination h

/-- The actual connection matrix H⁻¹ ∂ᵢH in a constant holomorphic frame. -/
def christoffel (H : Metric s q) (i : Fin s) (u v : Fin q) (z : Z s) : ℂ :=
  ∑ k, inverse H u k z * wirtinger false i (H k v) z

theorem christoffel_curvature {H : Metric s q} (h0 : ∀ u v, H u v 0 = if u=v then 1 else 0)
    (hh : ∀ u v, ContDiff ℝ ∞ (H u v)) (i j : Fin s) (u v : Fin q) :
    wirtinger true j (christoffel H i u v) 0 = centeredCurvature H i j u v := by
  have hd (a b : Fin q) := (hh a b).differentiable (by simp) 0
  have hw (a b : Fin q) := (w_smooth (hh a b) false i).differentiable (by simp) 0
  unfold christoffel centeredCurvature
  rw [w_sum (fun k => (inverse_diff h0 hd u k).mul (hw k v))]
  simp only [w_prod (inverse_diff h0 hd u _) (hw _ v),inverse_zero h0,inverse_first h0 hd,
    ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    mul_neg, Finset.sum_neg_distrib,sub_eq_add_neg]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  ring

#print axioms inverse_first
#print axioms christoffel_curvature

private theorem dir_diff {f : Z s → ℂ} (hf : ContDiff ℝ ∞ f) (v : Z s) (z : Z s) :
    DifferentiableAt ℝ (dir v f) z :=
  (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp z
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)

private theorem dir_dir {f : Z s → ℂ} (hf : ContDiff ℝ ∞ f) (u v z : Z s) :
    dir u (dir v f) z = fderiv ℝ (fderiv ℝ f) z u v := by
  have h := (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z
    (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt)
  change fderiv ℝ (dir v f) z u = _
  rw [show fderiv ℝ (dir v f) z = _ from h.fderiv]
  rfl

private theorem dir_w {f : Z s → ℂ} (hf : ContDiff ℝ ∞ f) (b : Bool) (i : Fin s) (u z : Z s) :
    dir u (wirtinger b i f) z = (2:ℂ)⁻¹ * (dir u (dir (Pi.single i 1) f) z +
      (if b then Complex.I else -Complex.I) * dir u (dir (Pi.single i Complex.I) f) z) := by
  let v : Z s := Pi.single i 1
  let w : Z s := Pi.single i Complex.I
  let c : ℂ := if b then Complex.I else -Complex.I
  change fderiv ℝ (fun z => (2:ℂ)⁻¹ * (dir v f z + c * dir w f z)) z u =
    (2:ℂ)⁻¹ * (fderiv ℝ (dir v f) z u + c * fderiv ℝ (dir w f) z u)
  have h := (dir_diff hf w z).const_mul c
  rw [fderiv_const_mul ((dir_diff hf v z).add h),fderiv_add (dir_diff hf v z) h,
    fderiv_const_mul (dir_diff hf w z)]
  rfl

/-- Schwarz symmetry of iterated Wirtinger derivatives in all coordinate directions. -/
theorem wirtinger_commute {f : Z s → ℂ} (hf : ContDiff ℝ ∞ f) (b c : Bool)
    (i j : Fin s) (z : Z s) :
    wirtinger b i (wirtinger c j f) z = wirtinger c j (wirtinger b i f) z := by
  rw [w_expand b i,w_expand c j]
  simp only [dir_w hf, dir_dir hf]
  have hs := hf.contDiffAt.isSymmSndFDerivAt (x := z)
    (by simp only [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  rw [hs (Pi.single i 1) (Pi.single j 1),hs (Pi.single i 1) (Pi.single j Complex.I),
    hs (Pi.single i Complex.I) (Pi.single j 1),hs (Pi.single i Complex.I) (Pi.single j Complex.I)]
  ring

/-- The covariant (1,0) derivative in a holomorphic frame with column-vector sections. -/
def nabla (H : Metric s q) (i : Fin s) (f : Fin q → Z s → ℂ) (u : Fin q) (z : Z s) : ℂ :=
  wirtinger false i (f u) z + ∑ v, christoffel H i u v z * f v z

def nablaBar (j : Fin s) (f : Fin q → Z s → ℂ) (u : Fin q) (z : Z s) : ℂ :=
  wirtinger true j (f u) z

/-- The commutator of the actual covariant derivatives is a zero-order
operator. In `dzᵢ ∧ dbar zⱼ` order its coefficient is minus `∂̄ⱼΓᵢ`. -/
theorem chern_commutator {H : Metric s q} (h0 : ∀ u v, H u v 0 = if u=v then 1 else 0)
    (hh : ∀ u v, ContDiff ℝ ∞ (H u v)) (i j : Fin s) (f : Fin q → Z s → ℂ)
    (hf : ∀ v, ContDiff ℝ ∞ (f v)) (u : Fin q) :
    nabla H i (nablaBar j f) u 0 - nablaBar j (nabla H i f) u 0 =
      -∑ v, centeredCurvature H i j u v * f v 0 := by
  have hd (a b : Fin q) := (hh a b).differentiable (by simp) 0
  have hΓ (v : Fin q) : DifferentiableAt ℝ (christoffel H i u v) 0 :=
    DifferentiableAt.sum fun k _ => (inverse_diff h0 hd u k).mul
      ((w_smooth (hh k v) false i).differentiable (by simp) 0)
  have hfd (v : Fin q) := (hf v).differentiable (by simp) 0
  unfold nabla nablaBar
  rw [w_add ((w_smooth (hf u) false i).differentiable (by simp) 0)
    (DifferentiableAt.sum fun v _ => (hΓ v).mul (hfd v)),
    w_sum (fun v => (hΓ v).mul (hfd v))]
  simp only [w_prod (hΓ _) (hfd _),christoffel_curvature h0 hh,Finset.sum_add_distrib]
  rw [wirtinger_commute (hf u) false true]
  simp only [add_sub_add_left_eq_sub,sub_add_cancel_left,neg_inj]
  congr 1
  funext v
  ring

/-- The Chern commutator for the manuscript's actual twisted metric, including
the positive diagonal contribution from the projective line bundle. -/
theorem twisted_commutator (k : ℕ) {r : ℝ} (hr : 0 < r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) (i j : Fin s) (f : Fin q → Z s → ℂ)
    (hf : ∀ v, ContDiff ℝ ∞ (f v)) (u : Fin q) :
    nabla (twistedGram k r F) i (nablaBar j f) u 0 -
      nablaBar j (nabla (twistedGram k r F) i f) u 0 =
      (if i=j then (k:ℂ)*f u 0 else 0) - ∑ v, centeredCurvature (physicalGram r F) i j u v * f v 0 := by
  have h0 (a b : Fin q) : twistedGram k r F a b 0 = if a=b then 1 else 0 := by
    simp [twistedGram,lineMetric_center,physicalGram_identity hr hF]
  rw [chern_commutator h0 (twistedGram_smooth k hr F) i j f hf u]
  simp only [curvature_twist k hr hF,sub_mul,Finset.sum_sub_distrib,neg_sub]
  congr 1
  by_cases h : i=j <;> simp [h,ite_mul,Finset.sum_ite_eq]

#print axioms wirtinger_commute
#print axioms chern_commutator
#print axioms twisted_commutator

/-- The scalar contraction of the actual coordinate commutators against
an arbitrary tuple of smooth coefficient sections at the center. -/
def commutatorForm (H : Metric s q) (f : Fin s → Fin q → Z s → ℂ) : ℝ :=
  (∑ b : Fin s × Fin q, ∑ i : Fin s,
    (nabla H i (nablaBar b.1 (f i)) b.2 0 -
     nablaBar b.1 (nabla H i (f i)) b.2 0) * conj (f b.1 b.2 0)).re

theorem commutatorForm_twisted (k : ℕ) {r : ℝ} (hr : 0 < r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) (f : Fin s → Fin q → Z s → ℂ)
    (hf : ∀ i v, ContDiff ℝ ∞ (f i v)) :
    commutatorForm (twistedGram k r F) f = twistedForm k r F (fun a => f a.1 a.2 0) := by
  have h0 (a b : Fin q) : twistedGram k r F a b 0 = if a=b then 1 else 0 := by
    simp [twistedGram,lineMetric_center,physicalGram_identity hr hF]
  unfold commutatorForm twistedForm
  simp only [chern_commutator h0 (twistedGram_smooth k hr F) _ _ _ (hf _), neg_mul,
    Finset.sum_mul, Finset.sum_neg_distrib]
  congr 2
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type]

/-- Critical-scale positivity for the evaluated Chern differential operators. -/
theorem critical_commutatorForm (s t q d : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ F : Frame s t q, IsOrthonormalFrame F →
    ∀ f : Fin s → Fin q → Z s → ℂ, (∀ i v, ContDiff ℝ ∞ (f i v)) →
    ((n:ℝ)/2) * ∑ a : Fin s × Fin q, ‖f a.1 a.2 0‖^2 ≤
      commutatorForm (twistedGram (n-d) (R/Real.sqrt n) F) f := by
  obtain ⟨R,hR,N,hN⟩ := critical_scale_nakano s t q d
  refine ⟨R,hR,max N 1,?_⟩
  intro n hn F hF f hf
  have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
  have hr : 0 < R/Real.sqrt n := div_pos hR (Real.sqrt_pos.mpr (by exact_mod_cast hn1))
  rw [commutatorForm_twisted _ hr hF f hf]
  exact hN n ((le_max_left N 1).trans hn) F hF _

#print axioms commutatorForm_twisted
#print axioms critical_commutatorForm
end ADMath.KahlerChern
