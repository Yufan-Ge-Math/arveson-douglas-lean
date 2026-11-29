import ADMath.PartitionedCochains
import ADMath.ChartFormsGreen

/-! Coordinate exterior algebra for glued, bundle-valued Dolbeault forms.
We use the same increasing-subset and Wirtinger conventions as ChartFormsGreen. -/
noncomputable section
open MvPolynomial Set Metric
open scoped ContDiff Topology
namespace ADMath.ExteriorDolbeault
open ProjectiveCurvature KahlerForm
variable {s q : ℕ}

abbrev Form (s q : ℕ) := Face s → Fin q → ℂ
abbrev Field (s q : ℕ) := Z s → Form s q
abbrev Scalar (s : ℕ) := Z s → ℂ

/-- Left exterior multiplication by the coordinate covector. -/
def L (i : Fin s) : Form s q →ₗ[ℂ] Form s q where
  toFun v := fun J m => create i (fun K => v K m) J
  map_add' a b := by ext J m; by_cases h : i ∈ J <;> simp [create,h,mul_add]
  map_smul' c a := by ext J m; by_cases h : i ∈ J <;> simp [create,h,mul_left_comm]

private theorem sign_erase_of_lt (J : Face s) {i j : Fin s} (ij : i<j) (hi : i∈J) :
    sign J j = -sign (J.erase i) j := by
  have mem : i ∈ J.filter (fun k => k < j) := Finset.mem_filter.mpr ⟨hi,ij⟩
  have eq := Finset.card_erase_add_one mem
  unfold sign
  rw [Finset.filter_erase,←eq,pow_succ]
  ring

private theorem sign_erase_of_le (J : Face s) {i j : Fin s} (ji : j ≤ i) :
    sign (J.erase i) j = sign J j := by
  unfold sign
  have hn : i ∉ J.filter (fun k => k < j) := fun h => (not_lt_of_ge ji) (Finset.mem_filter.mp h).2
  rw [Finset.filter_erase,Finset.erase_eq_of_not_mem hn]

private theorem anticomm_lt {i j : Fin s} (ij : i<j) (v : Form s q) :
    L i (L j v) = -(L j (L i v)) := by
  ext J m
  change create i (fun K => create j (fun T => v T m) K) J =
    -create j (fun K => create i (fun T => v T m) K) J
  by_cases hi : i∈J <;> by_cases hj : j∈J
  · have ha := Finset.mem_erase.mpr ⟨ij.ne',hj⟩
    have hb := Finset.mem_erase.mpr ⟨ij.ne,hi⟩
    simp only [create,hi,hj,ha,hb,if_true]
    have swap := Finset.erase_right_comm (s := J) (a := i) (b := j)
    have sa := sign_erase_of_le (J.erase i) ij.le
    have sb := sign_erase_of_lt (J.erase j) ij hb
    rw [←sa,sb,swap]
    ring
  all_goals simp [create,hi,hj,ij.ne,ij.ne']

theorem anticomm (i j : Fin s) (v : Form s q) : L i (L j v) = -(L j (L i v)) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact anticomm_lt h v
  · ext J m
    by_cases h : i∈J <;> simp [L,create,h]
  · rw [anticomm_lt h,neg_neg]

def componentD (i : Fin s) (f : Field s q) (z : Z s) : Form s q :=
  fun J m => wirtinger true i (fun y => f y J m) z

def dbar (f : Field s q) (z : Z s) : Form s q := ∑ i, L i (componentD i f z)

def wedge (a : Fin s → ℂ) : Form s q →ₗ[ℂ] Form s q := ∑ i, a i • L i

def Diff (f : Field s q) (z : Z s) : Prop :=
  ∀ J m, DifferentiableAt ℝ (fun y => f y J m) z

def gradient (g : Scalar s) (z : Z s) : Fin s → ℂ := fun i => wirtinger true i g z

theorem agrees_chart_green (f : Field s q) (J : Face s) (m : Fin q) (z : Z s) :
    ChartFormsGreen.firstOrder (ChartFormsGreen.wedge s q)
      (fun h y => f y ((ChartFormsGreen.coding s q).symm h).1 ((ChartFormsGreen.coding s q).symm h).2)
      (ChartFormsGreen.coding s q (J,m)) z = dbar f z J m := by
  rw [ChartFormsGreen.dbar_formula]
  simp [dbar,L,componentD]

theorem wirtinger_congr {f g : Scalar s} {z : Z s} (h : f =ᶠ[nhds z] g) (i : Fin s) :
    wirtinger true i f z = wirtinger true i g z := by
  change (2:ℂ)⁻¹ * (fderiv ℝ f z _ + Complex.I*fderiv ℝ f z _) = _
  rw [h.fderiv_eq]
  rfl

private theorem w_const (c : ℂ) (i : Fin s) (z : Z s) :
    wirtinger true i (fun _ => c) z = 0 :=
  PartitionedCochains.dbar_hol (differentiableAt_const _) i

theorem partial_sum {ι : Type*} [Fintype ι] (f : ι → Field s q) {z : Z s}
    (hf : ∀ k, Diff (f k) z) (i : Fin s) :
    componentD i (fun y => ∑ k, f k y) z = ∑ k, componentD i (f k) z := by
  ext J m; simpa [componentD,Finset.sum_apply] using w_sum (fun k => hf k J m) true i

theorem partial_scale (g : Scalar s) (f : Field s q) {z : Z s}
    (hg : DifferentiableAt ℝ g z) (hf : Diff f z) (i : Fin s) :
    componentD i (fun y => g y • f y) z =
      g z • componentD i f z + gradient g z i • f z := by
  ext J m
  simpa [componentD,gradient,mul_comm] using w_prod hg (hf J m) true i

theorem partial_L (j : Fin s) (f : Field s q) {z : Z s} (hf : Diff f z) (i : Fin s) :
    componentD i (fun y => L j (f y)) z = L j (componentD i f z) := by
  ext J m
  by_cases h : j∈J
  · simpa [componentD,L,create,h,w_const] using
      w_prod (differentiableAt_const (sign (J.erase j) j))
        (hf (J.erase j) m) true i
  · simp [componentD,L,create,h,w_const]

theorem diff_L (j : Fin s) {f : Field s q} {z : Z s} (hf : Diff f z) :
    Diff (fun y => L j (f y)) z := by
  intro J m
  by_cases h : j∈J
  · simpa [L,create,h] using (hf (J.erase j) m).const_mul (sign (J.erase j) j)
  · simpa [L,create,h] using (differentiableAt_const (c := (0:ℂ)) z)

theorem diff_scale {f : Field s q} {g : Scalar s} {z : Z s}
    (hg : DifferentiableAt ℝ g z) (hf : Diff f z) : Diff (fun y => g y • f y) z :=
  fun J m => hg.mul (hf J m)

theorem diff_sum {ι : Type*} [Fintype ι] (f : ι → Field s q) {z : Z s}
    (hf : ∀ j, Diff (f j) z) : Diff (fun y => ∑ j, f j y) z := by
  intro J m
  simpa only [Finset.sum_apply] using DifferentiableAt.sum (u := Finset.univ) (fun k _ => hf k J m)

theorem dbar_sum {ι : Type*} [Fintype ι] (f : ι → Field s q) {z : Z s}
    (hf : ∀ j, Diff (f j) z) : dbar (fun y => ∑ j, f j y) z = ∑ j, dbar (f j) z := by
  simp only [dbar,partial_sum f hf,map_sum]
  rw [Finset.sum_comm]

theorem wedge_apply (a : Fin s → ℂ) (v : Form s q) :
    wedge a v = ∑ i, a i • L i v := by simp [wedge,LinearMap.sum_apply]

theorem dbar_scale (g : Scalar s) (f : Field s q) {z : Z s}
    (hg : DifferentiableAt ℝ g z) (hf : Diff f z) :
    dbar (fun y => g y • f y) z = wedge (gradient g z) (f z) + g z • dbar f z := by
  simp only [dbar,partial_scale g f hg hf,map_add,map_smul,Finset.sum_add_distrib,
    wedge_apply,Finset.smul_sum]
  abel

theorem dbar_L (j : Fin s) {f : Field s q} {z : Z s} (hf : Diff f z) :
    dbar (fun y => L j (f y)) z = -(L j (dbar f z)) := by
  simp only [dbar,partial_L j f hf,map_sum,anticomm _ j,Finset.sum_neg_distrib]


theorem symmetric_zero (H : Fin s → Fin s → Form s q) (hs : ∀ i j, H i j = H j i) :
    (∑ j, ∑ i, L i (L j (H i j))) = 0 := by
  let T := ∑ j, ∑ i, L i (L j (H i j))
  have neg : T = -T := by
    dsimp [T]
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs i j,anticomm]
  ext K m
  apply CharZero.eq_neg_self_iff.mp
  exact congrArg (fun v : Form s q => v K m) neg

theorem diff_wedge_gradient (g : Scalar s) (hg : ContDiff ℝ ∞ g) {f : Field s q} {z : Z s}
    (hf : Diff f z) : Diff (fun y => wedge (gradient g y) (f y)) z := by
  simp only [wedge_apply]
  exact diff_sum _ (fun j => diff_scale ((w_smooth hg true j).differentiable (by simp) z) (diff_L j hf))

/-- Graded Leibniz for exterior multiplication by an exact (0,1)-form.
The symmetric Wirtinger Hessian vanishes after exterior alternation. -/
theorem dbar_wedge_gradient (g : Scalar s) (hg : ContDiff ℝ ∞ g) {f : Field s q} {z : Z s}
    (hf : Diff f z) : dbar (fun y => wedge (gradient g y) (f y)) z =
      -wedge (gradient g z) (dbar f z) := by
  let a (j : Fin s) : Scalar s := wirtinger true j g
  have da j : DifferentiableAt ℝ (a j) z := (w_smooth hg true j).differentiable (by simp) z
  let H (i j : Fin s) : Form s q := gradient (a j) z i • f z
  have sym i j : H i j = H j i := by
    change wirtinger true i (wirtinger true j g) z • _ = wirtinger true j (wirtinger true i g) z • _
    rw [KahlerChern.wirtinger_commute hg]
  have cancel : (∑ j, wedge (gradient (a j) z) (L j (f z))) = 0 := by
    simpa only [H,map_smul,wedge_apply] using symmetric_zero H sym
  simp only [wedge_apply]
  change dbar (fun y => ∑ j, a j y • L j (f y)) z = -∑ j, a j z • L j (dbar f z)
  rw [dbar_sum _ (fun j => diff_scale (da j) (diff_L j hf))]
  simp only [dbar_scale _ _ (da _) (diff_L _ hf),dbar_L _ hf,Finset.sum_add_distrib,cancel,
    zero_add,smul_neg,Finset.sum_neg_distrib]

/-- Square-zero for the true coordinate Dolbeault differential on
arbitrary smooth arrays, including the file's full exterior algebra. -/
theorem dbar_square (f : Field s q) (hf : ∀ J m, ContDiff ℝ ∞ (fun y => f y J m)) (z : Z s) :
    dbar (dbar f) z = 0 := by
  have df j : Diff (componentD j f) z := fun J m => (w_smooth (hf J m) true j).differentiable (by simp) z
  let H (i j : Fin s) := componentD i (componentD j f) z
  have sym i j : H i j = H j i := by
    ext J m
    exact KahlerChern.wirtinger_commute (hf J m) true true i j z
  change dbar (fun y => ∑ j, L j (componentD j f y)) z = _
  rw [dbar_sum _ (fun j => diff_L j (df j))]
  change (∑ j, ∑ i, L i (componentD i (fun y => L j (componentD j f y)) z)) = _
  simp only [partial_L _ _ (df _)]
  exact symmetric_zero H sym

#print axioms dbar_wedge_gradient
#print axioms dbar_square
end ADMath.ExteriorDolbeault
