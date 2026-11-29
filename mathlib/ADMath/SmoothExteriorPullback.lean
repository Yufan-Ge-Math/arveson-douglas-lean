import ADMath.ExteriorFrameChange
import ADMath.WeakExteriorDolbeault

/-! Pullback of arbitrary smooth coefficient arrays in the actual
increasing-subset basis. Exterior powers of the antiholomorphic
Jacobian are obtained by differentiating conjugate coordinate functions. -/
noncomputable section
open Matrix Set
open scoped ComplexConjugate ContDiff Topology
namespace ADMath.SmoothExteriorPullback
open ProjectiveCurvature ExteriorDolbeault DirectionalCochains GluedDolbeault AlternatingGram ExteriorCoordinates
variable {s p q : ℕ}

def jac (T : Z s → Z s) (z : Z s) : Matrix (Fin s) (Fin s) ℂ :=
  fun l i => fderiv ℂ T z (Pi.single i 1) l

theorem chain {f : Scalar s} {T : Z s → Z s} {z : Z s} (hf : DifferentiableAt ℝ f (T z))
    (hT : DifferentiableAt ℂ T z) (i : Fin s) :
    gradient (fun y => f (T y)) z i = ∑ l, gradient f (T z) l * conj (jac T z l i) := by
  rw [←antiDir_basis,antiDir_comp hf hT,ExteriorFrameChange.anti_coordinates]
  rfl

def product (g : Fin p → Scalar s) (c : Fin q → ℂ) (z : Z s) : Form s q :=
  rows p (fun b => gradient (g b) z) c

theorem product_diff (g : Fin p → Scalar s) (hg : ∀ b, ChartGreen.Smooth (g b)) (c : Fin q → ℂ)
    (z : Z s) : Diff (product g c) z := by
  induction p with
  | zero => exact fun _ _ => differentiableAt_const _
  | succ p ih =>
    exact diff_wedge_gradient (g 0) (hg 0) (ih (fun b => g b.succ) (fun b => hg b.succ))

private theorem deriv_const (f : Form s q) (z : Z s) : dbar (fun _ => f) z = 0 := by
  funext J m
  rw [WeakExteriorDolbeault.dbar_component]
  simp only [Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  change _*((2:ℂ)⁻¹*(fderiv ℝ (fun _ : Z s => f (J.erase i) m) z _ + _*fderiv ℝ _ z _))=0
  simp

theorem product_closed (g : Fin p → Scalar s) (hg : ∀ b, ChartGreen.Smooth (g b)) (c : Fin q → ℂ)
    (z : Z s) : dbar (product g c) z = 0 := by
  induction p with
  | zero => exact deriv_const (zeroForm c) z
  | succ p ih =>
    change dbar (fun y => wedge (gradient (g 0) y) (product (fun b => g b.succ) c y)) z = _
    rw [dbar_wedge_gradient (g 0) (hg 0) (product_diff _ (fun b => hg b.succ) c z),ih _ (fun b => hg b.succ),map_zero,neg_zero]

def block (f : Scalar s) (g : Fin p → Scalar s) (c : Fin q → ℂ) (z : Z s) : Form s q :=
  f z • product g c z

theorem block_diff {f : Scalar s} {g : Fin p → Scalar s} (hf : ChartGreen.Smooth f)
    (hg : ∀ b, ChartGreen.Smooth (g b)) (c : Fin q → ℂ) (z : Z s) : Diff (block f g c) z :=
  diff_scale (hf.differentiable (by simp) z) (product_diff _ hg c z)

private theorem product_cons (f : Scalar s) (g : Fin p → Scalar s) (c : Fin q → ℂ) (z : Z s) :
    product (Fin.cons f g) c z = wedge (gradient f z) (product g c z) := by
  simp only [product,rows,Fin.cons_zero,Fin.cons_succ]

theorem block_derivative {f : Scalar s} {g : Fin p → Scalar s} (hf : ChartGreen.Smooth f)
    (hg : ∀ b, ChartGreen.Smooth (g b)) (c : Fin q → ℂ) (z : Z s) :
    dbar (block f g c) z = product (Fin.cons f g) c z := by
  change dbar (fun y => f y • product g c y) z = _
  rw [dbar_scale _ _ (hf.differentiable (by simp) z) (product_diff _ hg c z),product_closed _ hg,smul_zero,add_zero]
  exact (product_cons f g c z).symm

theorem product_pull (g : Fin p → Scalar s) (hg : ∀ b, ChartGreen.Smooth (g b)) (c : Fin q → ℂ)
    (T : Z s → Z s) {z : Z s} (hT : DifferentiableAt ℂ T z) (K : Face s p) (m : Fin q) :
    product (fun b => g b ∘ T) c z K.val m =
    ∑ J : Face s p, CompoundJacobian.pull p (jac T z) K J * product g c (T z) J.val m := by
  let X : Matrix (Fin p) (Fin s) ℂ := fun b => gradient (g b) (T z)
  have M : (Matrix.of (fun b => gradient (g b ∘ T) z)) = X*(jac T z).map (starRingEnd ℂ) := by
    funext b i
    exact chain ((hg b).differentiable (by simp) _) hT i
  change rows p (Matrix.of (fun b => gradient (g b ∘ T) z)) _ K.val m = _
  rw [M]
  exact transform_rows X _ c K m

theorem block_pull {f : Scalar s} {g : Fin p → Scalar s} (hg : ∀ b, ChartGreen.Smooth (g b)) (c : Fin q → ℂ)
    (T : Z s → Z s) {z : Z s} (hT : DifferentiableAt ℂ T z) (K : Face s p) (m : Fin q) :
    block (f ∘ T) (fun b => g b ∘ T) c z K.val m =
      ∑ J : Face s p, CompoundJacobian.pull p (jac T z) K J * block f g c (T z) J.val m := by
  simp only [block,Pi.smul_apply,smul_eq_mul,Function.comp_apply,product_pull _ hg c T hT,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem block_natural {f : Scalar s} {g : Fin p → Scalar s} (hf : ChartGreen.Smooth f)
    (hg : ∀ b, ChartGreen.Smooth (g b)) (c : Fin q → ℂ) {T : Z s → Z s} (ht : ContDiff ℝ ∞ T)
    {z : Z s} (hT : DifferentiableAt ℂ T z) (K : Face s (p+1)) (m : Fin q) :
    dbar (block (f ∘ T) (fun b => g b ∘ T) c) z K.val m =
      ∑ J : Face s (p+1), CompoundJacobian.pull (p+1) (jac T z) K J * dbar (block f g c) (T z) J.val m := by
  simp only [block_derivative hf hg,block_derivative (hf.comp ht) (fun b => (hg b).comp ht)]
  let fg : Fin (p+1) → Scalar s := Fin.cons f g
  have eq : (Fin.cons (f ∘ T) (fun b => g b ∘ T) : Fin (p+1) → Scalar s) = fun b => fg b ∘ T := by
    funext b; cases b using Fin.cases <;> rfl
  rw [eq]
  apply product_pull _ _ c T hT
  intro b
  cases b using Fin.cases with
  | zero => exact hf
  | succ b => exact hg b

def coord (J : Face s p) (b : Fin p) (z : Z s) : ℂ := conj (z (order J b))
theorem coord_smooth (J : Face s p) (b : Fin p) : ChartGreen.Smooth (coord J b) :=
  Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ (order J b))

theorem coord_det (J K : Face s p) (z : Z s) (c : Fin q → ℂ) (m : Fin q) :
    product (coord J) c z K.val m = (if J=K then (1:ℂ) else 0)*c m := by
  rw [product,coordinates]
  congr 1
  convert ordered_row (0:Z s) J K using 1
  apply congrArg Matrix.det
  ext i j
  change wirtinger true (order K j) (fun y : Z s => conj (y (order J i))) z = if order J i = order K j then 1 else 0
  simp [w_conj_coord,eq_comm]

abbrev Coords (s p q : ℕ) := Face s p × Fin q
def elem (u : Field s q) (a : Coords s p q) : Scalar s := fun z => u z a.1.val a.2
def atBase (u : Field s q) (a : Coords s p q) : Field s q :=
  block (elem u a) (coord a.1) (Pi.single a.2 1)

theorem base_coordinates (u : Field s q) (z : Z s) (K : Face s p) (m : Fin q) :
    (∑ a : Coords s p q, atBase u a z) K.val m = u z K.val m := by
  simp [atBase,block,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coord_det,Fintype.sum_prod_type,
    Pi.single_apply,elem,ite_mul,mul_ite]

def transport (p : ℕ) (T : Z s → Z s) (u : Field s q) (z : Z s) : Form s q :=
  ∑ a : Coords s p q, block (elem u a ∘ T) (fun b => coord a.1 b ∘ T) (Pi.single a.2 1) z

theorem values (p : ℕ) (T : Z s → Z s) (u : Field s q) {z : Z s} (hT : DifferentiableAt ℂ T z)
    (K : Face s p) (m : Fin q) :
    transport p T u z K.val m = ∑ J : Face s p, CompoundJacobian.pull p (jac T z) K J * u (T z) J.val m := by
  simp only [transport,Finset.sum_apply,block_pull (fun b => coord_smooth _ b) _ T hT]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [← Finset.mul_sum,←base_coordinates u (T z) J m]
  simp only [Finset.sum_apply,atBase]

private theorem base_derivative (u : Field s q) (hu : ∀ J m, ChartGreen.Smooth (fun y => u y J m))
    (z : Z s) (K : Face s (p+1)) (m : Fin q) :
    dbar u z K.val m = ∑ a : Coords s p q, dbar (atBase u a) z K.val m := by
  let U : Field s q := fun y => ∑ a : Coords s p q, atBase u a y
  have e : dbar u z K.val m = dbar U z K.val m := by
    simp only [WeakExteriorDolbeault.dbar_component]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i∈K.val
    · let J : Face s p := ⟨K.val.erase i,by rw [Finset.card_erase_of_mem h,K.property,Nat.succ_sub_one]⟩
      have eq : (fun y => u y (K.val.erase i) m) = fun y => U y (K.val.erase i) m :=
        funext (fun y => (base_coordinates u y J m).symm)
      rw [eq]
    · simp [WeakExteriorDolbeault.incidence,h]
  rw [e,dbar_sum (fun a : Coords s p q => atBase u a)
    (fun a => block_diff (hu a.1.val a.2) (coord_smooth a.1) _ z)]
  simp only [Finset.sum_apply]

theorem natural (p : ℕ) (u : Field s q) (hu : ∀ J m, ChartGreen.Smooth (fun y => u y J m))
    {T : Z s → Z s} (ht : ContDiff ℝ ∞ T) {z : Z s} (hT : DifferentiableAt ℂ T z)
    (K : Face s (p+1)) (m : Fin q) :
    dbar (transport p T u) z K.val m =
      ∑ J : Face s (p+1), CompoundJacobian.pull (p+1) (jac T z) K J * dbar u (T z) J.val m := by
  let B := fun a : Coords s p q => block (elem u a ∘ T) (fun b => coord a.1 b ∘ T) (Pi.single a.2 1)
  have db (a : Coords s p q) : Diff (B a) z :=
    block_diff ((hu a.1.val a.2).comp ht) (fun b => (coord_smooth a.1 b).comp ht) _ z
  change dbar (fun y => ∑ a, B a y) z K.val m = _
  rw [dbar_sum B db]
  have term (a : Coords s p q) : dbar (B a) z K.val m = ∑ J : Face s (p+1),
      CompoundJacobian.pull (p+1) (jac T z) K J * dbar (atBase u a) (T z) J.val m :=
    block_natural (f := elem u a) (g := coord a.1) (hu a.1.val a.2) (coord_smooth a.1) _ ht hT K m
  simp only [Finset.sum_apply,term]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [←Finset.mul_sum,base_derivative u hu (T z) J m]

private theorem congr_dbar {u v : Field s q} {z : Z s} (h : u =ᶠ[nhds z] v)
    (K : KahlerForm.Face s) (m : Fin q) : dbar u z K m = dbar v z K m := by
  simp only [WeakExteriorDolbeault.dbar_component]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (WeakExteriorDolbeault.incidence i K * ·)
    (ExteriorDolbeault.wirtinger_congr (h.mono fun y hy => congrArg (fun f : Form s q => f (K.erase i) m) hy) i)

private theorem transport_congr {T S : Z s → Z s} {z : Z s} (h : T =ᶠ[nhds z] S)
    (p : ℕ) (u : Field s q) : transport p T u =ᶠ[nhds z] transport p S u := by
  filter_upwards [h.eventuallyEq_nhds] with y e
  have deriv (J : Face s p) (b : Fin p) : gradient (coord J b ∘ T) y = gradient (coord J b ∘ S) y :=
    funext (fun i => ExteriorDolbeault.wirtinger_congr (e.fun_comp (coord J b)) i)
  simp only [transport,block,Function.comp_apply,e.self_of_nhds]
  apply Finset.sum_congr rfl
  intro a _
  rw [product,product]
  simp_rw [deriv]

theorem natural_germ (p : ℕ) (u : Field s q) (hu : ∀ J m, ChartGreen.Smooth (fun y => u y J m))
    {T : Z s → Z s} {z : Z s} {S : Z s → Z s} (hs : ContDiff ℝ ∞ S) (germ : T =ᶠ[nhds z] S)
    (hT : DifferentiableAt ℂ T z) (K : Face s (p+1)) (m : Fin q) :
    dbar (transport p T u) z K.val m =
      ∑ J : Face s (p+1), CompoundJacobian.pull (p+1) (jac T z) K J * dbar u (T z) J.val m := by
  rw [congr_dbar (transport_congr germ p u) K.val m,natural p u hu hs (hT.congr_of_eventuallyEq germ.symm)]
  have e : jac S z = jac T z := by ext i j; exact congrArg (fun D : Z s →L[ℂ] Z s => D (Pi.single j 1) i) germ.fderiv_eq.symm
  rw [e,germ.self_of_nhds]

#print axioms natural_germ
#print axioms values
#print axioms block_natural
end ADMath.SmoothExteriorPullback
