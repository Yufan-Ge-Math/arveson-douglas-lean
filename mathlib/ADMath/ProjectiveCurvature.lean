import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The transverse coefficient metric of §3 in the centered affine chart.
In a tensor product basis the normalized one-slot map T([1:rζ],r) T([1:0],r)⁻¹
extends smoothly across r=0. The entries of the induced tensor metric and
their normalized-coordinate derivatives are therefore bounded uniformly
over a compact range of frames, even as the scale collapses. -/
noncomputable section
open scoped ContDiff
open scoped BigOperators ComplexConjugate
namespace ADMath.ProjectiveCurvature

abbrev Z (s : ℕ) := Fin s → ℂ
abbrev Slot (s : ℕ) := Option (Fin s)
abbrev Index (s t : ℕ) := Fin t → Slot s
abbrev Frame (s t q : ℕ) := Index s t → Fin q → ℂ
variable {s t q : ℕ}

/-- Riesz vector of the affine covector (1,z), before its normalization. -/
def aff (z : Z s) : Slot s → ℂ
  | none => 1
  | some i => conj (z i)

def den (r : ℝ) (z : Z s) : ℝ :=
  1 + r^2 * ∑ i, ((z i).re^2 + (z i).im^2)

theorem den_pos (r : ℝ) (z : Z s) : 0 < den r z := by unfold den; positivity

/-- Rank-one projection onto the Riesz line of the affine covector [1:z]. -/
def projector (z : Z s) (a b : Slot s) : ℂ :=
  aff z a * conj (aff z b) / (den 1 z : ℂ)

theorem aff_sqnorm (z : Z s) : (∑ a, conj (aff z a) * aff z a) = (den 1 z : ℂ) := by
  rw [Fintype.sum_option]
  simp [aff, den, Complex.mul_conj, Complex.normSq_apply, sq, Complex.ofReal_sum]

theorem projector_hermitian (z : Z s) (a b : Slot s) :
    conj (projector z a b) = projector z b a := by
  simp [projector, mul_comm]

theorem projector_range (z : Z s) (v : Slot s → ℂ) (a : Slot s) :
    (∑ b, projector z a b * v b) =
      aff z a * ((∑ b, conj (aff z b) * v b) / (den 1 z : ℂ)) := by
  unfold projector
  rw [mul_div_assoc', Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem projector_fixes_line (z : Z s) (a : Slot s) :
    (∑ b, projector z a b * aff z b) = aff z a := by
  have hd : (den 1 z : ℂ) ≠ 0 := by exact_mod_cast (den_pos 1 z).ne'
  rw [projector_range, aff_sqnorm, div_self hd, mul_one]

theorem projector_idempotent (z : Z s) (a c : Slot s) :
    (∑ b, projector z a b * projector z b c) = projector z a c := by
  calc
    _ = ∑ b, (projector z a b * aff z b) * (conj (aff z c) / (den 1 z : ℂ)) := by
      apply Finset.sum_congr rfl
      intro b _
      unfold projector
      ring
    _ = _ := by rw [← Finset.sum_mul, projector_fixes_line]; unfold projector; ring

def transverse (r : ℝ) (z : Z s) (a b : Slot s) : ℂ :=
  (r:ℂ) * (if a=b then 1 else 0) + (1-(r:ℂ)) * projector z a b

/-- Explicit entries of T([1:rζ],r) T([1:0],r)⁻¹, including its smooth
extension at r=0. The first coordinate is indexed by none. -/
def regular (r : ℝ) (z : Z s) (a b : Slot s) : ℂ :=
  let h : ℂ := ((1-r) / den r z : ℝ)
  match a,b with
  | none,none => r+h
  | none,some j => h * z j
  | some i,none => h * r * conj (z i)
  | some i,some j => (if i=j then 1 else 0) + h * r * conj (z i) * z j

private theorem den_scale (r : ℝ) (z : Z s) : den 1 (r • z) = den r z := by
  simp only [den,one_pow,one_mul,Pi.smul_apply,Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.mul_im,add_zero]
  rw [Finset.mul_sum]
  apply congrArg (1+·)
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem normalized_entry {r : ℝ} (hr : 0 < r) (z : Z s) (a b : Slot s) :
    regular r z a b = transverse r (r • z) a b * (match b with | none => 1 | some _ => (r:ℂ)⁻¹) := by
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hden : (den r z:ℂ) ≠ 0 := by exact_mod_cast (den_pos r z).ne'
  cases a <;> cases b <;> simp only [regular, transverse, projector, aff, den_scale, Pi.smul_apply,
    Complex.real_smul, Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one, map_one, map_mul,
    Complex.conj_ofReal, RingHomCompTriple.comp_apply, starRingEnd_self_apply, if_true, Option.some.injEq, reduceCtorEq, if_false, mul_one, mul_zero,
    zero_add,one_mul]
  all_goals first | (split <;> field_simp <;> ring) | (field_simp <;> ring)

theorem regular_center (r : ℝ) (a b : Slot s) :
    regular r (0 : Z s) a b = if a=b then 1 else 0 := by
  cases a <;> cases b <;> simp [regular, den]

private theorem smooth_den : ContDiff ℝ ∞ (Function.uncurry (den (s := s))) := by
  unfold Function.uncurry den
  apply contDiff_const.add ((contDiff_fst.pow 2).mul ?_)
  apply ContDiff.sum
  intro i _
  have hi : ContDiff ℝ ∞ (fun p : ℝ × Z s => p.2 i) :=
    (contDiff_apply ℝ ℂ i).comp contDiff_snd
  exact ((Complex.reCLM.contDiff.comp hi).pow 2).add ((Complex.imCLM.contDiff.comp hi).pow 2)

private theorem smooth_inv_weight : ContDiff ℝ ∞ (fun p : ℝ × Z s => (((1-p.1)/den p.1 p.2 : ℝ):ℂ)) := by
  apply Complex.ofRealCLM.contDiff.comp
  apply (contDiff_const.sub contDiff_fst).div smooth_den
  intro p
  exact (den_pos ..).ne'

private theorem smooth_regular (a b : Slot s) :
    ContDiff ℝ ∞ (fun p : ℝ × Z s => regular p.1 p.2 a b) := by
  have hr : ContDiff ℝ ∞ (fun p : ℝ × Z s => (p.1:ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hz (k : Fin s) : ContDiff ℝ ∞ (fun p : ℝ × Z s => p.2 k) :=
    (contDiff_apply ℝ ℂ k).comp contDiff_snd
  cases a <;> cases b
  · exact hr.add smooth_inv_weight
  · exact smooth_inv_weight.mul (hz _)
  · exact (smooth_inv_weight.mul hr).mul (Complex.conjCLE.contDiff.comp (hz _))
  · exact contDiff_const.add (((smooth_inv_weight.mul hr).mul (Complex.conjCLE.contDiff.comp (hz _))).mul (hz _))

/-- Kronecker matrix of the t-fold tensor power, in the standard ON basis. -/
def tensor (r : ℝ) (z : Z s) (a b : Index s t) := ∏ j, regular r z (a j) (b j)

/-- Evaluation on the u-th column of a fixed frame in the tensor power. -/
def image (r : ℝ) (z : Z s) (F : Frame s t q) (a : Index s t) (u : Fin q) :=
  ∑ b, tensor r z a b * F b u

def gram (p : ℝ × Frame s t q) (z : Z s) (u v : Fin q) : ℂ :=
  ∑ a, conj (image p.1 z p.2 a u) * image p.1 z p.2 a v

private theorem smooth_gram (u v : Fin q) :
    ContDiff ℝ ∞ (fun x : (ℝ × Frame s t q) × Z s => gram x.1 x.2 u v) := by
  have him (a : Index s t) (k : Fin q) :
      ContDiff ℝ ∞ (fun x : (ℝ × Frame s t q) × Z s => image x.1.1 x.2 x.1.2 a k) := by
    apply ContDiff.sum
    intro b _
    apply ContDiff.mul
    · apply contDiff_prod
      intro j _
      exact (smooth_regular (a j) (b j)).comp (contDiff_fst.fst.prodMk contDiff_snd)
    · exact (contDiff_apply_apply ℝ ℂ b k).comp contDiff_fst.snd
  apply ContDiff.sum
  intro a _
  exact (Complex.conjCLE.contDiff.comp (him a u)).mul (him a v)

private theorem tensor_center (r : ℝ) (a b : Index s t) :
    tensor r 0 a b = if a=b then 1 else 0 := by
  classical
  simp only [tensor, regular_center]
  by_cases h : a=b
  · simp [h]
  · rw [if_neg h]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem gram_center (p : ℝ × Frame s t q) (u v : Fin q) :
    gram p 0 u v = ∑ a, conj (p.2 a u) * p.2 a v := by
  classical
  simp [gram, image, tensor_center, ite_mul]

private def direction (v : Z s) (f : Z s → ℂ) (z : Z s) := fderiv ℝ f z v

private theorem smooth_direction {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → Z s → ℂ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (v : Z s) :
    ContDiff ℝ ∞ (Function.uncurry (fun p => direction v (f p))) := by
  have hu : ContDiff ℝ ∞ (Function.uncurry (fun (x : P × Z s) z => f x.1 z)) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact hu.fderiv_apply contDiff_snd contDiff_const (by simp)

/-- Centered Wirtinger derivative; bar = true gives ∂/∂z̄ᵢ. -/
def wirtinger (bar : Bool) (i : Fin s) (f : Z s → ℂ) (z : Z s) :=
  ((2:ℂ)⁻¹) * (direction (Pi.single i 1) f z +
    (if bar then Complex.I else -Complex.I) * direction (Pi.single i Complex.I) f z)

theorem smooth_wirtinger {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → Z s → ℂ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (bar : Bool) (i : Fin s) :
    ContDiff ℝ ∞ (Function.uncurry (fun p => wirtinger bar i (f p))) :=
  contDiff_const.mul ((smooth_direction hf _).add (contDiff_const.mul (smooth_direction hf _)))

/-- Formula for a Chern curvature coefficient at a point where H is the
identity, in a constant holomorphic frame. The derivative indexing is
∂̄ⱼ∂ᵢ; the sign convention here is the one from ∂̄(H⁻¹∂H). -/
def centeredCurvature (H : Fin q → Fin q → Z s → ℂ) (i j : Fin s) (u v : Fin q) :=
  wirtinger true j (wirtinger false i (H u v)) 0 -
    ∑ k, wirtinger true j (H u k) 0 * wirtinger false i (H k v) 0

private theorem smooth_at_center {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → Z s → ℂ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun p => f p 0) := by
  have hc : ContDiff ℝ ∞ (fun p : P => (p,(0:Z s))) := contDiff_id.prodMk contDiff_const
  exact hf.comp hc

private theorem curvature_continuous (i j : Fin s) (u v : Fin q) : Continuous
    (fun p : ℝ × Frame s t q => centeredCurvature (fun l k z => gram p z l k) i j u v) := by
  have jet (l k : Fin q) (b : Bool) (a : Fin s) :
      ContDiff ℝ ∞ (fun p : ℝ × Frame s t q => wirtinger b a (fun z => gram p z l k) 0) :=
    smooth_at_center (f := fun p : ℝ × Frame s t q => wirtinger b a (fun z => gram p z l k))
      (smooth_wirtinger (f := fun (p : ℝ × Frame s t q) z => gram p z l k) (smooth_gram l k) b a)
  apply ContDiff.continuous (𝕜 := ℝ) (n := ∞)
  apply ContDiff.sub
  · apply smooth_at_center (f := fun p : ℝ × Frame s t q =>
      wirtinger true j (wirtinger false i (fun z => gram p z u v)))
    apply smooth_wirtinger (f := fun p : ℝ × Frame s t q => wirtinger false i (fun z => gram p z u v))
    exact smooth_wirtinger (f := fun (p : ℝ × Frame s t q) z => gram p z u v) (smooth_gram u v) false i
  · apply ContDiff.sum
    intro k _
    exact (jet u k true j).mul (jet k v false i)

/-- In normalized coordinates the center curvature coefficients admit
one bound over all r∈[0,1] and all frames in a fixed norm ball. -/
theorem scaled_curvature_uniform (s t q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ F : Frame s t q, ‖F‖ ≤ 1 →
      ∀ (i j : Fin s) (u v : Fin q),
        ‖centeredCurvature (fun l k z => gram (r,F) z l k) i j u v‖ ≤ C := by
  classical
  let K := (Set.Icc (0:ℝ) 1) ×ˢ Metric.closedBall (0:Frame s t q) 1
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  let all := fun p : ℝ × Frame s t q => ∑ i : Fin s, ∑ j : Fin s, ∑ u : Fin q, ∑ v : Fin q,
    ‖centeredCurvature (fun l k z => gram p z l k) i j u v‖
  have hall : Continuous all := by
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      continuous_finset_sum _ fun u _ => continuous_finset_sum _ fun v _ =>
        (curvature_continuous i j u v).norm
  obtain ⟨B,hB⟩ := hc.bddAbove_image hall.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro r hr F hF i j u v
  have hp : (r,F) ∈ K := ⟨hr, by simpa [Metric.mem_closedBall, dist_zero_right] using hF⟩
  apply le_trans _ ((hB (Set.mem_image_of_mem all hp)).trans (le_max_left B 0))
  apply le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ v))
  apply le_trans (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ u))
  apply le_trans (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j))
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  intro _ _
  positivity

/-- Tensor Gram in the affine coordinate z before magnification. Its constant
frame includes the inverse transverse scaling in each tensor slot. -/
def physicalGram (r : ℝ) (F : Frame s t q) (u v : Fin q) (z : Z s) : ℂ :=
  let T := fun a b : Slot s => transverse r z a b * (match b with | none => (1:ℂ) | some _ => (r:ℂ)⁻¹)
  let S := fun (a : Index s t) (k : Fin q) => ∑ b : Index s t, (∏ l, T (a l) (b l)) * F b k
  ∑ a, conj (S a u) * S a v

theorem physicalGram_eq {r : ℝ} (hr : 0 < r) (F : Frame s t q) (u v : Fin q) (z : Z s) :
    physicalGram r F u v z = gram (r,F) (r⁻¹ • z) u v := by
  have hs : r • (r⁻¹ • z) = z := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  simp only [gram,image,tensor,normalized_entry hr, hs, physicalGram]

private theorem fixParameter {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P → Z s → ℂ} (hf : ContDiff ℝ ∞ (Function.uncurry f)) (p : P) :
    ContDiff ℝ ∞ (f p) := by
  have hp : ContDiff ℝ ∞ (fun z : Z s => (p,z)) := contDiff_const.prodMk contDiff_id
  exact hf.comp hp

private theorem smooth_slice (p : ℝ × Frame s t q) (u v : Fin q) :
    ContDiff ℝ ∞ (fun z => gram p z u v) :=
  fixParameter (f := fun (a : ℝ × Frame s t q) z => gram a z u v)
    (smooth_gram (s := s) (t := t) u v) p

private theorem slice_jet (p : ℝ × Frame s t q) (u v : Fin q) (i : Fin s) (b : Bool) :
    ContDiff ℝ ∞ (wirtinger b i (fun z => gram p z u v)) :=
  fixParameter (f := fun (a : ℝ × Frame s t q) => wirtinger b i (fun z => gram a z u v))
    (smooth_wirtinger (f := fun (a : ℝ × Frame s t q) z => gram a z u v) (smooth_gram u v) b i) p

private theorem direction_rescale (c : ℝ) {f : Z s → ℂ} (hf : Differentiable ℝ f)
    (v z : Z s) : direction v (fun y => f (c • y)) z = (c:ℂ) * direction v f (c • z) := by
  let L : Z s →L[ℝ] Z s := c • ContinuousLinearMap.id ℝ (Z s)
  have hc : HasFDerivAt (fun y : Z s => f (c • y)) ((fderiv ℝ f (c • z)).comp L) z :=
    (hf (c • z)).hasFDerivAt.comp z L.hasFDerivAt
  unfold direction
  rw [hc.fderiv]
  change fderiv ℝ f (c • z) (c • v) = _
  rw [map_smul, Complex.real_smul]

private theorem wirtinger_rescale (c : ℝ) {f : Z s → ℂ} (hf : Differentiable ℝ f)
    (b : Bool) (i : Fin s) : wirtinger b i (fun y => f (c • y)) =
    fun z => (c:ℂ) * wirtinger b i f (c • z) := by
  funext z
  simp only [wirtinger, direction_rescale c hf]
  ring

private theorem wirtinger_mul (c : ℂ) {f : Z s → ℂ} (hf : Differentiable ℝ f)
    (b : Bool) (i : Fin s) (z : Z s) : wirtinger b i (fun y => c * f y) z =
      c * wirtinger b i f z := by
  have h (v : Z s) : direction v (fun y => c * f y) z = c * direction v f z := by
    change (fderiv ℝ (fun y => c • f y) z) v = _
    rw [fderiv_const_smul (hf z) c]
    rfl
  simp only [wirtinger, h]
  ring

theorem physical_curvature_eq {r : ℝ} (hr : 0 < r) (F : Frame s t q) (i j : Fin s) (u v : Fin q) :
    centeredCurvature (physicalGram r F) i j u v =
    ((r⁻¹:ℝ):ℂ)^2 * centeredCurvature (fun a b z => gram (r,F) z a b) i j u v := by
  have hp (a b : Fin q) : physicalGram r F a b = fun z => gram (r,F) (r⁻¹ • z) a b :=
    funext (physicalGram_eq hr F a b)
  have hjet (a b : Fin q) (k : Fin s) (bar : Bool) :
      wirtinger bar k (physicalGram r F a b) =
      fun z => ((r⁻¹:ℝ):ℂ) * wirtinger bar k (fun y => gram (r,F) y a b) (r⁻¹ • z) := by
    rw [hp]
    exact wirtinger_rescale _ ((smooth_slice (r,F) a b).differentiable (by simp)) _ _
  unfold centeredCurvature
  rw [hjet u v i false]
  let J := wirtinger false i (fun y => gram (r,F) y u v)
  have hj : Differentiable ℝ J := (slice_jet (r,F) u v i false).differentiable (by simp)
  have hc : Differentiable ℝ (fun z : Z s => J (r⁻¹ • z)) := hj.comp (differentiable_id.const_smul _)
  change wirtinger true j (fun z => ((r⁻¹:ℝ):ℂ)*J (r⁻¹ • z)) 0 - _ = _
  rw [wirtinger_mul _ hc, wirtinger_rescale _ hj]
  simp only [hjet, smul_zero, mul_sub, Finset.mul_sum]
  congr 1
  · dsimp [J]; ring
  · apply Finset.sum_congr rfl
    intro k _
    ring

/-- Uniform O(r⁻²) bound in the physical centered projective coordinate chart,
for every tensor power and every bounded choice of the normalized frame. -/
theorem physical_curvature_uniform (s t q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ F : Frame s t q, ‖F‖ ≤ 1 →
      ∀ (i j : Fin s) (u v : Fin q), ‖centeredCurvature (physicalGram r F) i j u v‖ ≤ C/r^2 := by
  obtain ⟨C,hC,scaled⟩ := scaled_curvature_uniform s t q
  refine ⟨C,hC,?_⟩
  intro r hr hr1 F hF i j u v
  rw [physical_curvature_eq hr, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  calc
    _ ≤ (r⁻¹)^2 * C := mul_le_mul_of_nonneg_left (scaled r ⟨hr.le,hr1⟩ F hF i j u v) (sq_nonneg _)
    _ = _ := by ring

#print axioms physicalGram_eq
#print axioms physical_curvature_eq
#print axioms physical_curvature_uniform

def IsOrthonormalFrame (F : Frame s t q) : Prop :=
  ∀ u v, (∑ a, conj (F a u) * F a v) = if u=v then 1 else 0

theorem orthonormal_bounded {F : Frame s t q} (hF : IsOrthonormalFrame F) : ‖F‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro u
  have hz (k : Index s t) : conj (F k u) * F k u = (Complex.normSq (F k u):ℂ) :=
    (mul_comm _ _).trans (Complex.mul_conj _)
  have hu : (∑ k, conj (F k u) * F k u) = (1:ℂ) := by simpa using hF u u
  simp only [hz, ← Complex.ofReal_sum] at hu
  have hsum : (∑ k, Complex.normSq (F k u)) = 1 := by exact_mod_cast hu
  have hle := (Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => Complex.normSq_nonneg (F k u))
    (Finset.mem_univ a)).trans_eq hsum
  rw [Complex.normSq_eq_norm_sq] at hle
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hle)

theorem physicalGram_identity {r : ℝ} (hr : 0 < r) {F : Frame s t q}
    (hF : IsOrthonormalFrame F) (u v : Fin q) :
    physicalGram r F u v 0 = if u=v then 1 else 0 := by
  rw [physicalGram_eq hr,smul_zero,gram_center,hF]

/-- Nakano quadratic expression for column-vector coefficients. With
`a=(i,v)` the input and `b=(j,u)` the output, the matrix entry is `Rᵢⱼuv`. -/
def nakano (r : ℝ) (F : Frame s t q) (ξ : Fin s × Fin q → ℂ) : ℂ :=
  ∑ a, ∑ b, centeredCurvature (physicalGram r F) a.1 b.1 b.2 a.2 * ξ a * conj (ξ b)

theorem nakano_bound (s t q : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ F : Frame s t q, IsOrthonormalFrame F →
      ∀ ξ : Fin s × Fin q → ℂ, ‖nakano r F ξ‖ ≤ D/r^2 * ∑ a, ‖ξ a‖^2 := by
  classical
  obtain ⟨C,hC,entries⟩ := physical_curvature_uniform s t q
  refine ⟨C*(s*q:ℕ), by positivity, ?_⟩
  intro r hr hr1 F hF ξ
  let A := C/r^2
  have hA : 0 ≤ A := div_nonneg hC (sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun a : Fin s × Fin q => ‖ξ a‖) (fun _ => 1)
  simp only [mul_one,one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at hcs
  have term (a b : Fin s × Fin q) :
      ‖centeredCurvature (physicalGram r F) a.1 b.1 b.2 a.2 * ξ a * conj (ξ b)‖ ≤ A * ‖ξ a‖ * ‖ξ b‖ := by
    simp only [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (entries r hr hr1 F
      (orthonormal_bounded hF) ..) (norm_nonneg _)) (norm_nonneg _)
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ a, ∑ b, A * ‖ξ a‖ * ‖ξ b‖ := Finset.sum_le_sum fun a _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => term a b)
    _ = ∑ a, (A*‖ξ a‖) * ∑ b, ‖ξ b‖ := by simp only [Finset.mul_sum]
    _ = (A * ∑ a, ‖ξ a‖) * ∑ b, ‖ξ b‖ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = A * (∑ a, ‖ξ a‖)^2 := by ring
    _ ≤ A * ((∑ a, ‖ξ a‖^2) * (s*q:ℕ)) := mul_le_mul_of_nonneg_left (by simpa using hcs) hA
    _ = _ := by dsimp [A]; ring

#print axioms physicalGram_identity
#print axioms nakano_bound

/-- Hermitian squared norm of the standard affine section of O(-1). -/
def fsDen (z : Z s) : ℂ := 1 + ∑ i, z i * conj (z i)

theorem fsDen_eq (z : Z s) : fsDen z = (den 1 z : ℂ) := by
  simp [fsDen, den, Complex.mul_conj, Complex.normSq_apply, sq, Complex.ofReal_sum]

private theorem fsDen_ne (z : Z s) : fsDen z ≠ 0 := by
  rw [fsDen_eq]
  exact_mod_cast (den_pos 1 z).ne'

theorem fsDen_smooth : ContDiff ℝ ∞ (fsDen (s := s)) := by
  apply contDiff_const.add
  apply ContDiff.sum
  intro i _
  exact (contDiff_apply ℝ ℂ i).mul (Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ i))

theorem w_add {f g : Z s → ℂ} {z : Z s} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (b : Bool) (i : Fin s) :
    wirtinger b i (fun y => f y + g y) z = wirtinger b i f z + wirtinger b i g z := by
  simp only [wirtinger,direction,fderiv_add hf hg, ContinuousLinearMap.add_apply]
  ring

theorem w_prod {f g : Z s → ℂ} {z : Z s} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (b : Bool) (i : Fin s) :
    wirtinger b i (fun y => f y * g y) z = f z * wirtinger b i g z + g z * wirtinger b i f z := by
  simp only [wirtinger,direction,fderiv_mul hf hg, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem w_coord (b : Bool) (i k : Fin s) (z : Z s) :
    wirtinger b i (fun y : Z s => y k) z = if b=false ∧ i=k then 1 else 0 := by
  have he : fderiv ℝ (fun y : Z s => y k) z = ContinuousLinearMap.proj k :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℂ) k).hasFDerivAt.fderiv
  cases b <;> by_cases h : i=k <;> simp [wirtinger, direction, he, Pi.single_apply, h, eq_comm, Complex.I_mul_I]
  all_goals norm_num

private theorem conj_diff (k : Fin s) : Differentiable ℝ (fun y : Z s => conj (y k)) :=
  Complex.conjCLE.differentiable.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℂ) k).differentiable

theorem w_conj_coord (b : Bool) (i k : Fin s) (z : Z s) :
    wirtinger b i (fun y : Z s => conj (y k)) z = if b=true ∧ i=k then 1 else 0 := by
  have he := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℂ) k).hasFDerivAt).fderiv
  change fderiv ℝ (fun y : Z s => conj (y k)) z = _ at he
  cases b <;> by_cases h : i=k <;> simp [wirtinger, direction, he, Pi.single_apply, h, eq_comm, Complex.I_mul_I]
  all_goals norm_num

theorem w_sum {ι : Type*} [Fintype ι] {f : ι → Z s → ℂ} {z : Z s}
    (hf : ∀ k, DifferentiableAt ℝ (f k) z) (b : Bool) (i : Fin s) :
    wirtinger b i (fun y => ∑ k, f k y) z = ∑ k, wirtinger b i (f k) z := by
  simp only [wirtinger,direction,fderiv_sum (fun k _ => hf k), ContinuousLinearMap.sum_apply,
    Finset.mul_sum, Finset.sum_add_distrib, mul_add]

theorem w_fsDen (b : Bool) (i : Fin s) (z : Z s) :
    wirtinger b i fsDen z = if b then z i else conj (z i) := by
  have h (k : Fin s) : DifferentiableAt ℝ (fun y : Z s => y k) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℂ) k).differentiable z
  have hp (k : Fin s) := (h k).mul (conj_diff k z)
  unfold fsDen
  rw [w_add (differentiableAt_const _) (DifferentiableAt.sum fun k _ => hp k), w_sum (fun k => hp k)]
  have hz : wirtinger b i (fun _ : Z s => (1:ℂ)) z = 0 := by simp [wirtinger,direction]
  simp only [hz, zero_add]
  cases b <;> simp [w_prod (h _) (conj_diff _ z), w_conj_coord, w_coord]

/-- Standard affine Hermitian metric of the positive projective line bundle O(k). -/
def lineMetric (k : ℕ) (z : Z s) : ℂ := (fsDen z ^ k)⁻¹

private def lineSlope (k : ℕ) (z : Z s) : ℂ :=
  -((k:ℂ) * fsDen z ^ (k-1)) / (fsDen z ^ k)^2

private theorem lineMetric_smooth (k : ℕ) : ContDiff ℝ ∞ (lineMetric (s := s) k) :=
  (fsDen_smooth.pow k).inv fun z => pow_ne_zero _ (fsDen_ne z)

private theorem lineSlope_smooth (k : ℕ) : ContDiff ℝ ∞ (lineSlope (s := s) k) := by
  change ContDiff ℝ ∞ (fun z : Z s => -((k:ℂ) * fsDen z ^ (k-1)) / (fsDen z ^ k)^2)
  simp only [div_eq_mul_inv]
  apply ContDiff.mul
  · exact (contDiff_const.mul (fsDen_smooth.pow _)).neg
  · exact ((fsDen_smooth.pow k).pow 2).inv fun z => pow_ne_zero _ (pow_ne_zero _ (fsDen_ne z))

theorem w_lineMetric (k : ℕ) (b : Bool) (i : Fin s) (z : Z s) :
    wirtinger b i (lineMetric k) z = lineSlope k z * (if b then z i else conj (z i)) := by
  have hh : HasDerivAt (fun w : ℂ => (w^k)⁻¹) (lineSlope k z) (fsDen z) :=
    (hasDerivAt_pow k (fsDen z)).inv (pow_ne_zero _ (fsDen_ne z))
  have hd := ((hh.hasFDerivAt.restrictScalars ℝ).comp z
    (fsDen_smooth.differentiable (by simp) z).hasFDerivAt).fderiv
  change fderiv ℝ (lineMetric k) z = _ at hd
  have h (v : Z s) : direction v (lineMetric k) z = lineSlope k z * direction v fsDen z := by
    unfold direction
    rw [hd]
    exact mul_comm _ _
  rw [← w_fsDen]
  simp only [wirtinger, h]
  ring

theorem lineMetric_center (k : ℕ) : lineMetric k (0 : Z s) = 1 := by simp [lineMetric,fsDen]

theorem lineMetric_first (k : ℕ) (b : Bool) (i : Fin s) :
    wirtinger b i (lineMetric k) 0 = 0 := by cases b <;> simp [w_lineMetric]

theorem lineMetric_mixed (k : ℕ) (i j : Fin s) :
    wirtinger true j (wirtinger false i (lineMetric k)) 0 = if i=j then -(k:ℂ) else 0 := by
  have hw : wirtinger false i (lineMetric k) = fun z => lineSlope k z * conj (z i) :=
    funext fun z => w_lineMetric k false i z
  rw [hw, w_prod ((lineSlope_smooth k).differentiable (by simp) 0) (conj_diff i 0)]
  by_cases h : i=j <;> simp [lineSlope,fsDen,w_conj_coord,h,eq_comm]

theorem w_smooth {f : Z s → ℂ} (hf : ContDiff ℝ ∞ f) (b : Bool) (i : Fin s) :
    ContDiff ℝ ∞ (wirtinger b i f) :=
  fixParameter (f := fun (_ : ℝ) => wirtinger b i f)
    (smooth_wirtinger (f := fun (_ : ℝ) z => f z) (hf.comp contDiff_snd) b i) 0

private theorem w_twist (k : ℕ) {f : Z s → ℂ} (hf : ContDiff ℝ ∞ f) (b : Bool) (i : Fin s) :
    wirtinger b i (fun z => lineMetric k z * f z) =
    fun z => lineMetric k z * wirtinger b i f z + f z * wirtinger b i (lineMetric k) z := by
  funext z
  exact w_prod ((lineMetric_smooth k).differentiable (by simp) z) (hf.differentiable (by simp) z) b i

private theorem mixed_twist (k : ℕ) {f : Z s → ℂ} (hf : ContDiff ℝ ∞ f) (i j : Fin s) :
    wirtinger true j (wirtinger false i (fun z => lineMetric k z * f z)) 0 =
    wirtinger true j (wirtinger false i f) 0 + f 0 * (if i=j then -(k:ℂ) else 0) := by
  have hf0 := hf.differentiable (by simp) 0
  have hdf := (w_smooth hf false i).differentiable (by simp) 0
  have hl := (lineMetric_smooth (s := s) k).differentiable (by simp) 0
  have hdl := (w_smooth (lineMetric_smooth (s := s) k) false i).differentiable (by simp) 0
  rw [w_twist k hf false i, w_add (hl.mul hdf) (hf0.mul hdl), w_prod hl hdf, w_prod hf0 hdl]
  simp [lineMetric_first,lineMetric_mixed,lineMetric_center]

/-- Affine metric for the tensor product of a coefficient metric with O(k). -/
def twistedGram (k : ℕ) (r : ℝ) (F : Frame s t q) (u v : Fin q) (z : Z s) :=
  lineMetric k z * physicalGram r F u v z

theorem physicalGram_smooth {r : ℝ} (hr : 0 < r) (F : Frame s t q) (u v : Fin q) :
    ContDiff ℝ ∞ (physicalGram r F u v) := by
  rw [show physicalGram r F u v = fun z => gram (r,F) (r⁻¹ • z) u v from funext (physicalGram_eq hr F u v)]
  exact (smooth_slice (r,F) u v).comp (contDiff_id.const_smul _)

theorem twistedGram_smooth (k : ℕ) {r : ℝ} (hr : 0 < r) (F : Frame s t q) (u v : Fin q) :
    ContDiff ℝ ∞ (twistedGram k r F u v) :=
  (lineMetric_smooth k).mul (physicalGram_smooth hr F u v)

/-- Curvature additivity for the actual O(k) weight in the centered chart:
the sign of the line contribution is negative with the dbar-wedge-dz ordering. -/
theorem curvature_twist (k : ℕ) {r : ℝ} (hr : 0 < r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (i j : Fin s) (u v : Fin q) :
    centeredCurvature (twistedGram k r F) i j u v =
      centeredCurvature (physicalGram r F) i j u v - (if i=j ∧ u=v then (k:ℂ) else 0) := by
  have hs := physicalGram_smooth hr F
  have hw (b : Bool) (a : Fin s) (h l : Fin q) :
      wirtinger b a (twistedGram k r F h l) 0 = wirtinger b a (physicalGram r F h l) 0 := by
    change wirtinger b a (fun z => lineMetric k z * physicalGram r F h l z) 0 = _
    rw [w_twist k (hs h l)]
    simp [lineMetric_first,lineMetric_center]
  unfold centeredCurvature
  simp only [hw]
  rw [show twistedGram k r F u v = fun z => lineMetric k z * physicalGram r F u v z from rfl,
    mixed_twist k (hs u v), physicalGram_identity hr hF]
  by_cases hi : i=j <;> by_cases hu : u=v <;> simp [hi,hu]
  ring

#print axioms projector_idempotent
#print axioms lineMetric_mixed
#print axioms curvature_twist

/-- Nakano form in dz-wedge-dbar order for the twisted coefficient bundle. -/
def twistedForm (k : ℕ) (r : ℝ) (F : Frame s t q) (ξ : Fin s × Fin q → ℂ) : ℝ :=
  (-(∑ a, ∑ b, centeredCurvature (twistedGram k r F) a.1 b.1 b.2 a.2 * ξ a * conj (ξ b))).re

theorem twistedForm_eq (k : ℕ) {r : ℝ} (hr : 0 < r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (ξ : Fin s × Fin q → ℂ) :
    twistedForm k r F ξ = (k:ℝ) * ∑ a, ‖ξ a‖^2 - (nakano r F ξ).re := by
  classical
  have hterm (a b : Fin s × Fin q) :
      (if a.1=b.1 ∧ b.2=a.2 then (k:ℂ) else 0) * ξ a * conj (ξ b)
        = if a=b then (k:ℂ) * ξ a * conj (ξ a) else 0 := by
    by_cases h : a=b
    · simp [h]
    · simp [h, show ¬(a.1=b.1 ∧ b.2=a.2) from fun h' => h (Prod.ext h'.1 h'.2.symm)]
  simp only [twistedForm, curvature_twist k hr hF, sub_mul, hterm, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, neg_sub, Complex.sub_re, nakano]
  congr 1
  have hh (a : Fin s × Fin q) :
      (k:ℂ) * ξ a * conj (ξ a) = ((k:ℝ) * ‖ξ a‖^2 : ℝ) := by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp only [hh, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]

/-- Quantitative pointwise Nakano lower bound for the actual affine twisted metric. -/
theorem twisted_nakano_lower (s t q : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (k : ℕ) (r : ℝ), 0 < r → r ≤ 1 →
    ∀ F : Frame s t q, IsOrthonormalFrame F → ∀ ξ : Fin s × Fin q → ℂ,
      ((k:ℝ) - D/r^2) * ∑ a, ‖ξ a‖^2 ≤ twistedForm k r F ξ := by
  obtain ⟨D,hD,hn⟩ := nakano_bound s t q
  refine ⟨D,hD,?_⟩
  intro k r hr h1 F hF ξ
  rw [twistedForm_eq k hr hF, sub_mul]
  exact sub_le_sub_left ((Complex.re_le_norm (nakano r F ξ)).trans (hn r hr h1 F hF ξ)) _

#print axioms twisted_nakano_lower

/-- At the manuscript's critical scale r=R/√n the curvature of O(n-d)
dominates the transverse metric uniformly in every large degree. -/
theorem critical_scale_nakano (s t q d : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ F : Frame s t q, IsOrthonormalFrame F →
    ∀ ξ : Fin s × Fin q → ℂ,
      ((n:ℝ)/2) * ∑ a, ‖ξ a‖^2 ≤ twistedForm (n-d) (R/Real.sqrt n) F ξ := by
  obtain ⟨D,hD,hbound⟩ := twisted_nakano_lower s t q
  let R := 2 * Real.sqrt (D+1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR2 : R^2 = 4*(D+1) := by
    dsimp [R]
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  obtain ⟨N,hN⟩ := exists_nat_gt (R^2 + 4*(d:ℝ) + 1)
  refine ⟨R,hR,N,?_⟩
  intro n hn F hF ξ
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : 0 ≤ (d:ℝ) := by positivity
  have hpos : 0 < (n:ℝ) := by linarith [sq_nonneg R]
  have hs := Real.sqrt_pos.mpr hpos
  have hr1 : R / Real.sqrt n ≤ 1 := by
    apply (div_le_one hs).2
    apply (Real.le_sqrt hR.le hpos.le).2
    linarith
  have hfrac : D/(R/Real.sqrt n)^2 ≤ (n:ℝ)/4 := by
    rw [div_pow, Real.sq_sqrt hpos.le, div_div_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos hR)).2
    rw [hR2]
    nlinarith
  have hdn : d ≤ n := by exact_mod_cast (show (d:ℝ) ≤ n by linarith [sq_nonneg R])
  apply le_trans _ (hbound (n-d) _ (div_pos hR hs) hr1 F hF ξ)
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun a _ => sq_nonneg ‖ξ a‖)
  rw [Nat.cast_sub hdn]
  linarith [sq_nonneg R]

#print axioms critical_scale_nakano

end ADMath.ProjectiveCurvature
