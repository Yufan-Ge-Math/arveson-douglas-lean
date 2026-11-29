import ADMath.ResolutionStep

/-! Minimal homogeneous free covers and dimension shifting at the lowest
coefficient degree. All maps are constructed on finite polynomial arrays. -/
noncomputable section
open MvPolynomial
namespace ADMath.ResolutionStages
open KoszulStrands FilteredKoszul IdealLimits InitialIdeals LinearGeneration ResolutionStep
variable {d r : ℕ}
def times (a : Poly d) (x : Rows d r) : Rows d r := fun i => a*x i

theorem act_times {c : ℕ} (g : Fin c → Rows d r) (a : Poly d) (x : Rows d c) :
    act g (times a x) = times a (act g x) := by
  funext i
  simp only [act,times,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

def atEmpty (x : Rows d r) : Chain d r := fun e => if size e=0 then x else 0

theorem atEmpty_level {M : Family d r} {k : ℕ} {x : Rows d r} (h : x ∈ M k) :
    level M k 0 (atEmpty x) := by
  refine ⟨fun e => ?_, fun e he => by simp [atEmpty,he]⟩
  by_cases he : size e = 0 <;> simp [atEmpty,he,h]

theorem atEmpty_cycle (x : Rows d r) : boundary (atEmpty x) = 0 := by
  funext e i
  have h (v : Face d) : atEmpty x v i = concentrated (x i) v := by
    by_cases hv : size v = 0 <;> simp [atEmpty,concentrated,hv]
  change differential X (fun v => atEmpty x v i) e = _
  simp_rw [h]
  exact congrFun (concentrated_cycle _) e

theorem degree_step {M : Family d r} (reg : Regular M) {k : ℕ}
    (x : Rows d r) (hx : x ∈ M (k+1)) :
    ∃ g : Fin d → Rows d r, (∀ j, g j ∈ M k) ∧ x = ∑ j, times (X j) (g j) := by
  obtain ⟨u,hu,du⟩ := reg k 0 (atEmpty x) (atEmpty_level hx) (atEmpty_cycle x)
  refine ⟨fun j => u (singletonFace j),fun j => hu.1 _,?_⟩
  funext i
  have h := congrFun (congrFun du (emptyFace d)) i
  simpa [boundary,boundary_empty,atEmpty,times,Finset.sum_apply] using h.symm

theorem finite_slice {V : Submodule ℂ (Rows d r)} {n : ℕ}
    (h : ∀ x ∈ V, homogeneous n x) : FiniteDimensional ℂ V := by
  let f : V →ₗ[ℂ] (Fin r → degreeSpace d n) :=
    { toFun := fun x i => ⟨x.val i,h x.val x.property i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective f (fun x y he => Subtype.ext <|
    funext fun i => congrArg Subtype.val (congrFun he i))

def basisList (V : Submodule ℂ (Rows d r)) (finite : FiniteDimensional ℂ V) :
    Fin (Module.finrank ℂ V) → Rows d r :=
  letI := finite
  fun i => ((Module.finBasis ℂ V) i).val

theorem basisList_mem (V : Submodule ℂ (Rows d r)) (finite : FiniteDimensional ℂ V)
    (i : Fin (Module.finrank ℂ V)) : basisList V finite i ∈ V := by
  letI := finite
  exact ((Module.finBasis ℂ V) i).property

theorem constant_unique (V : Submodule ℂ (Rows d r)) (finite : FiniteDimensional ℂ V)
    (u : Rows d (Module.finrank ℂ V)) (hu : homogeneous 0 u) (hz : act (basisList V finite) u = 0) :
    u = 0 := by
  letI := finite
  let b := Module.finBasis ℂ V
  let c := fun i => coeff 0 (u i)
  have hc (i) : u i = C (c i) := totalDegree_eq_zero_iff_eq_C.mp
    ((totalDegree_zero_iff_isHomogeneous (Fin d)).mpr (hu i))
  have lr : ∑ i, c i • b i = 0 := by
    apply Subtype.ext
    change V.subtype (∑ i, c i • b i) = 0
    funext j
    have H := congrFun hz j
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_C_mul]
    change (∑ i, C (c i) * basisList V finite i j) = 0
    simpa only [act,hc,mul_comm (basisList V finite _ _),Pi.zero_apply] using H
  have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent c lr
  funext i
  simp [hc i,h0 i]

def Stable (M : Family d r) : Prop := ∀ k q a, a.IsHomogeneous q →
  ∀ x ∈ M k, times a x ∈ M (k+q)

theorem basis_presents {M : Family d r} (reg : Regular M) (stable : Stable M)
    (finite : FiniteDimensional ℂ (M 0)) : Presents M (basisList (M 0) finite) := by
  letI := finite
  let b := Module.finBasis ℂ (M 0)
  let g := basisList (M 0) finite
  constructor
  · intro k u hu
    have he : act g u = ∑ i, times (u i) (g i) := by
      funext j; simp [act,Finset.sum_apply,times,mul_comm]
    rw [show act (basisList (M 0) finite) u = _ from he]
    apply (M k).sum_mem
    intro i _
    simpa using stable 0 k (u i) (hu i) (g i) (basisList_mem _ _ i)
  · intro k
    induction k with
    | zero =>
      intro x hx
      let v : M 0 := ⟨x,hx⟩
      refine ⟨fun i => C (b.repr v i),fun i => isHomogeneous_C _ _,?_⟩
      have he := congrArg ((M 0).subtype) (b.sum_repr v)
      funext j
      simpa [act,map_sum,map_smul,Finset.sum_apply,smul_eq_C_mul,g,basisList,b,mul_comm] using congrFun he j
    | succ k ih =>
      intro x hx
      obtain ⟨w,hw,ex⟩ := degree_step reg x hx
      choose u hu eu using fun j => ih (w j) (hw j)
      refine ⟨fun i => ∑ j, X j * u j i,fun i => (degreeSpace d (k+1)).sum_mem
        fun j _ => by simpa [add_comm] using (isHomogeneous_X ℂ j).mul (hu j i),?_⟩
      rw [ex]
      funext l
      simp only [act,Finset.sum_apply,times,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← eu j]
      simp only [act,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

def BaseVanishes (M : Family d r) (p : ℕ) : Prop :=
  ∀ f, level M 0 p f → boundary f = 0 → f = 0

theorem kernel_base_vanishes (m : MonomialOrder (Fin d)) {M : Family d r}
    (finite : FiniteDimensional ℂ (M 0)) (hg : Presents M (basisList (M 0) finite))
    {p : ℕ} (prev : BaseVanishes M (p+1)) :
    BaseVanishes (kernelFamily (basisList (M 0) finite)) p := by
  let g := basisList (M 0) finite
  intro f hf df
  obtain ⟨w,hw,dw⟩ := free_regular m 0 p f ⟨fun e => (hf.1 e).1,hf.2⟩ df
  have hv : level M 0 (p+1) (fun e => act g (w e)) :=
    ⟨fun e => hg.maps _ _ (hw.1 e),fun e he => by simp [hw.2 e he,act_zero]⟩
  have dv : boundary (fun e => act g (w e)) = 0 := by
    rw [boundary_act,dw]
    exact funext fun e => (hf.1 e).2
  have zero := prev _ hv dv
  have wz : w = 0 := funext fun e => constant_unique _ finite _ (hw.1 e) (congrFun zero e)
  rw [← dw,wz]
  funext e i
  exact differential_zero X e

theorem kernel_stable {c : ℕ} (g : Fin c → Rows d r) : Stable (kernelFamily g) := by
  rintro k q a ha x ⟨hx,he⟩
  refine ⟨fun i => ?_,?_⟩
  · simpa only [times,show q+(k+1)=k+q+1 by omega] using ha.mul (hx i)
  · rw [act_times,he]; funext j; simp [times]

theorem size_le {d : ℕ} (e : Face d) : size e ≤ d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => rcases e with ⟨b,e⟩; cases b <;> simp [size]; all_goals have := ih e; omega

structure Stage (d r j : ℕ) where
  M : Family d r
  offset : ℕ
  hom : ∀ k x, x ∈ M k → homogeneous (offset+k) x
  stable : Stable M
  regular : Regular M
  terminates : ∀ p, d < p+j → BaseVanishes M p

def Stage.finite {j : ℕ} (A : Stage d r j) : FiniteDimensional ℂ (A.M 0) :=
  finite_slice (n := A.offset+0) (A.hom 0)

def Stage.rank {j : ℕ} (A : Stage d r j) := Module.finrank ℂ (A.M 0)
def Stage.cols {j : ℕ} (A : Stage d r j) : Fin A.rank → Rows d r := basisList _ A.finite

theorem Stage.presents {j : ℕ} (A : Stage d r j) : Presents A.M A.cols :=
  basis_presents A.regular A.stable A.finite

def Stage.next (m : MonomialOrder (Fin d)) {j : ℕ} (A : Stage d r j) : Stage d A.rank (j+1) where
  M := kernelFamily A.cols
  offset := 1
  hom k _ hx i := by simpa only [add_comm 1 k] using hx.1 i
  stable := kernel_stable _
  regular := regular_kernel m A.regular A.presents
  terminates p high := kernel_base_vanishes m A.finite A.presents (A.terminates (p+1) (by omega))

theorem Stage.zero_space {j : ℕ} (A : Stage d r j) (high : d < j) (k : ℕ) (x : Rows d r)
    (hx : x ∈ A.M k) : x = 0 := by
  have base (v : Rows d r) (hv : v ∈ A.M 0) : v=0 := by
    have h := A.terminates 0 (by omega) _ (atEmpty_level hv) (atEmpty_cycle v)
    simpa [atEmpty] using congrFun h (emptyFace d)
  obtain ⟨u,_,e⟩ := A.presents.onto k x hx
  rw [← e]
  funext i
  change (∑ j, A.cols j i * u j) = 0
  apply Finset.sum_eq_zero
  intro j _
  rw [base (A.cols j) (basisList_mem (A.M 0) A.finite j)]
  simp

#print axioms basis_presents
#print axioms kernel_base_vanishes
#print axioms Stage.next
#print axioms Stage.zero_space
end ADMath.ResolutionStages
