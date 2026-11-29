import ADMath.LinearGeneration

/-! Linear presentations and degreewise Koszul lifting for their actual syzygies. -/
noncomputable section
open MvPolynomial
namespace ADMath.ResolutionStep
open KoszulStrands FilteredKoszul IdealLimits LinearGeneration InitialIdeals

variable {d r c : ℕ}
abbrev Rows (d r : ℕ) := Fin r → Poly d
abbrev Chain (d r : ℕ) := Face d → Rows d r
abbrev Family (d r : ℕ) := ℕ → Submodule ℂ (Rows d r)

def homogeneous (k : ℕ) (u : Rows d r) : Prop := ∀ i, (u i).IsHomogeneous k

def boundary (f : Chain d r) : Chain d r := fun e i => differential X (fun v => f v i) e

def supported (p : ℕ) (f : Chain d r) : Prop := ∀ e, size e ≠ p → f e = 0

def level (M : Family d r) (k p : ℕ) (f : Chain d r) : Prop :=
  (∀ e, f e ∈ M k) ∧ supported p f

def Regular (M : Family d r) : Prop :=
  ∀ k p f, level M (k+1) p f → boundary f = 0 →
    ∃ u, level M k (p+1) u ∧ boundary u = f

def act (g : Fin c → Rows d r) (u : Rows d c) : Rows d r :=
  fun j => ∑ i, g i j * u i

theorem act_zero (g : Fin c → Rows d r) : act g 0 = 0 := by
  funext i; simp [act]

theorem act_sub (g : Fin c → Rows d r) (u v : Rows d c) :
    act g (u-v) = act g u - act g v := by
  funext i; simp [act,mul_sub,Finset.sum_sub_distrib]

theorem boundary_sub (f g : Chain d r) : boundary (f-g) = boundary f - boundary g := by
  funext e i
  exact congrFun (FilteredKoszul.boundary_sub (fun v => f v i) (fun v => g v i)) e

theorem boundary_boundary (f : Chain d r) : boundary (boundary f) = 0 := by
  funext e i
  exact differential_sq X (fun e => f e i) e

private theorem differential_sum {ι : Type*} (s : Finset ι) (f : ι → Face d → Poly d) (e) :
    differential X (fun v => ∑ i ∈ s, f i v) e = ∑ i ∈ s, differential X (f i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differential_zero]
  | insert k s hk ih => simp [Finset.sum_insert hk,differential_add,ih]

theorem boundary_act (g : Fin c → Rows d r) (f : Chain d c) :
    boundary (fun e => act g (f e)) = fun e => act g (boundary f e) := by
  funext e j
  simp [boundary,act,differential_sum,differential_mul]

def homogeneousSpace (d r k : ℕ) : Submodule ℂ (Rows d r) where
  carrier := {u | homogeneous k u}
  zero_mem' := fun _ => isHomogeneous_zero _ _ _
  add_mem' h h' := fun j => (h j).add (h' j)
  smul_mem' a _ h := fun j => (degreeSpace d k).smul_mem a (h j)

theorem free_boundary {k p : ℕ} {f : Chain d r}
    (h : level (homogeneousSpace d r) k (p+1) f) :
    level (homogeneousSpace d r) (k+1) p (boundary f) := by
  have hs (i : Fin r) : Strand (⊤ : Ideal (Poly d)) k (p+1) (fun v => f v i) := by
    intro e
    refine ⟨Submodule.mem_top, h.1 e i,fun hn => ?_⟩
    by_contra he
    exact hn (congrFun (h.2 e he) i)
  refine ⟨fun e i => ((hs i).boundary e).2.1,fun e he => ?_⟩
  funext j
  by_contra hn
  exact he (((hs j).boundary e).2.2 hn)

theorem free_regular (m : MonomialOrder (Fin d)) : Regular (homogeneousSpace d r) := by
  intro k p f hf hδ
  have heads (a : Exponent d) :
      Head m (⊤ : Ideal (Poly d)) a ↔ ∃ g ∈ ({0} : Finset (Exponent d)), g ≤ a := by
    simp only [Finset.mem_singleton,exists_eq_left,zero_le,iff_true]
    refine ⟨term a,Submodule.mem_top,isHomogeneous_monomial _ rfl,by simp [term],?_⟩
    simp [term,m.degree_monomial]
  have solve (i : Fin r) := filtered_koszul_exact m ⊤ {0} heads
    (q := k) (p := p) (by simp [boxBound]) (fun e => f e i)
    (fun e => ⟨Submodule.mem_top,hf.1 e i,fun hn =>
      Classical.byContradiction fun he => hn (congrFun (hf.2 e he) i)⟩)
    (funext fun e => congrFun (congrFun hδ e) i)
  choose w hw dw using solve
  refine ⟨fun e i => w i e,⟨fun e i => (hw i e).2.1,fun e he => ?_⟩,?_⟩
  · funext i
    exact Classical.byContradiction fun hn => he ((hw i e).2.2 hn)
  · funext e i
    exact congrFun (dw i) e

/-- The rows of relative degree k in the first syzygy module have actual
polynomial coefficient degree k+1. -/
def kernelFamily (g : Fin c → Rows d r) (k : ℕ) : Submodule ℂ (Rows d c) where
  carrier := {u | homogeneous (k+1) u ∧ act g u = 0}
  zero_mem' := ⟨(homogeneousSpace d c (k+1)).zero_mem,act_zero g⟩
  add_mem' := by
    rintro u v ⟨hu,eu⟩ ⟨hv,ev⟩
    refine ⟨(homogeneousSpace d c (k+1)).add_mem hu hv,?_⟩
    funext i
    simpa [act,mul_add,Finset.sum_add_distrib] using congrArg (fun w : Rows d r => w i) (congrArg₂ (·+·) eu ev)
  smul_mem' := by
    rintro a u ⟨hu,eu⟩
    refine ⟨(homogeneousSpace d c (k+1)).smul_mem a hu,?_⟩
    funext i
    change (∑ j, g j i * (a • u j)) = 0
    simp_rw [smul_eq_C_mul, mul_left_comm (g _ _) (C a), ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (congrFun eu i)

structure Presents (M : Family d r) (g : Fin c → Rows d r) : Prop where
  maps : ∀ k u, homogeneous k u → act g u ∈ M k
  onto : ∀ k v, v ∈ M k → ∃ u, homogeneous k u ∧ act g u = v

/-- Lift a chain without introducing components outside its exterior degree. -/
theorem lift_chain {M : Family d r} {g : Fin c → Rows d r} (hg : Presents M g)
    {k p : ℕ} {f : Chain d r} (hf : level M k p f) :
    ∃ u, level (homogeneousSpace d c) k p u ∧ ∀ e, act g (u e) = f e := by
  classical
  choose u hu he using fun e => hg.onto k (f e) (hf.1 e)
  let v : Chain d c := fun e => if size e = p then u e else 0
  refine ⟨v,⟨fun e => ?_,fun e h => by simp [v,h]⟩,fun e => ?_⟩
  · by_cases h : size e = p
    · simpa [v,h] using hu e
    · simp [v,h]
  · by_cases h : size e = p
    · simpa [v,h] using he e
    · simp [v,h,act_zero,hf.2 e h]

/-- Dimension shifting on the actual polynomial Koszul complexes. A free
preimage of the given cycle maps to a cycle one exterior degree higher.
Lift a boundary for that cycle and subtract it from the free preimage. -/
theorem regular_kernel (m : MonomialOrder (Fin d)) {M : Family d r}
    {g : Fin c → Rows d r} (reg : Regular M) (hg : Presents M g) :
    Regular (kernelFamily g) := by
  intro k p f hf df
  obtain ⟨w,hw,dw⟩ := free_regular m (k+1) p f ⟨fun e => (hf.1 e).1,hf.2⟩ df
  let v : Chain d r := fun e => act g (w e)
  have hv : level M (k+1) (p+1) v :=
    ⟨fun e => hg.maps _ _ (hw.1 e),fun e he => by simp [v,hw.2 e he,act_zero]⟩
  have dv : boundary v = 0 := by
    rw [show v = fun e => act g (w e) from rfl,boundary_act,dw]
    exact funext fun e => (hf.1 e).2
  obtain ⟨y,hy,dy⟩ := reg k (p+1) v hv dv
  obtain ⟨z,hz,az⟩ := lift_chain hg hy
  let b := boundary z
  have hb := free_boundary hz
  have ab : (fun e => act g (b e)) = v := (boundary_act g z).symm.trans ((congrArg boundary (funext az)).trans dy)
  refine ⟨w-b,⟨fun e => ⟨(homogeneousSpace d c (k+1)).sub_mem (hw.1 e) (hb.1 e),?_⟩,
    fun e he => by simp [Pi.sub_apply,b,hw.2 e he,hb.2 e he]⟩,?_⟩
  · change act g (w e - b e) = 0
    rw [act_sub,congrFun ab e]
    exact sub_self _
  · rw [boundary_sub,show boundary b = 0 from boundary_boundary _,sub_zero,dw]

#print axioms free_regular
#print axioms regular_kernel
end ADMath.ResolutionStep
