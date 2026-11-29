import ADMath.ResolutionStages

/-! Constructing the finite matrices for the linear resolution of the
truncation. Positive syzygy matrices have entries of degree precisely one
(with zero entries allowed). All kernel/image claims are polynomial ones. -/
noncomputable section
open MvPolynomial
namespace ADMath.ResolutionTower
open KoszulStrands FilteredKoszul InitialIdeals LinearGeneration IdealLimits ResolutionStep ResolutionStages
variable {d r : ℕ}

def slices (I : Ideal (Poly d)) (D : ℕ) (k : ℕ) : Submodule ℂ (Rows d 1) where
  carrier := {x | x 0 ∈ I ∧ (x 0).IsHomogeneous (D+k)}
  zero_mem' := ⟨I.zero_mem,isHomogeneous_zero _ _ _⟩
  add_mem' := fun a b => ⟨I.add_mem a.1 b.1,a.2.add b.2⟩
  smul_mem' := fun c _ h => ⟨(I.restrictScalars ℂ).smul_mem c h.1,(degreeSpace d _).smul_mem c h.2⟩

def base (I : Ideal (Poly d)) (D : ℕ)
    (reg : ∀ p q, D < (q+1)+p → ∀ f : Face d → Poly d,
      Strand I (q+1) p f → differential X f = 0 → ∃ u, Strand I q (p+1) u ∧ differential X u = f) :
    Stage d 1 0 where
  M := slices I D
  offset := D
  hom _ _ hx i := Subsingleton.elim i (0 : Fin 1) ▸ hx.2
  stable k q a ha x hx := ⟨I.mul_mem_left _ hx.1,by
    change (a * x 0).IsHomogeneous (D+(k+q))
    simpa only [show q+(D+k) = D+(k+q) by omega] using ha.mul hx.2⟩
  regular := by
    intro k p f hf df
    have h : Strand I ((D+k)+1) p (fun e => f e 0) := fun e =>
      ⟨(hf.1 e).1,by simpa [Nat.add_assoc] using (hf.1 e).2,
        fun hn => Classical.byContradiction fun he => hn (congrFun (hf.2 e he) 0)⟩
    obtain ⟨u,hu,du⟩ := reg p (D+k) (by omega) _ h (funext fun e => congrFun (congrFun df e) 0)
    refine ⟨fun e _ => u e,⟨fun e => ⟨(hu e).1,(hu e).2.1⟩,fun e he => ?_⟩,?_⟩
    · funext
      exact Classical.byContradiction fun h => he ((hu e).2.2 h)
    · funext e i
      simpa [Subsingleton.elim i (0 : Fin 1)] using congrFun du e
  terminates p hp f hf _ := funext fun e => hf.2 e (by have := size_le e; omega)

def stages (m : MonomialOrder (Fin d)) (A : Stage d r 0) : (j : ℕ) → Σ n, Stage d n j
  | 0 => ⟨r,A⟩
  | j+1 => let a := stages m A j; ⟨a.2.rank, a.2.next m⟩

def ranks (m : MonomialOrder (Fin d)) (A : Stage d r 0) (j : ℕ) := (stages m A j).1
def cols (m : MonomialOrder (Fin d)) (A : Stage d r 0) (j : ℕ) :
    Fin (ranks m A (j+1)) → Rows d (ranks m A j) := (stages m A j).2.cols

theorem entry_degree (m : MonomialOrder (Fin d)) (A : Stage d r 0) (j : ℕ) (i) (l) :
    ((cols m A j i) l).IsHomogeneous (if j=0 then A.offset else 1) := by
  have h := (stages m A j).2.hom 0 ((stages m A j).2.cols i) (basisList_mem _ _ i) l
  cases j <;> simpa [cols,stages,Stage.next] using h

theorem consecutive (m : MonomialOrder (Fin d)) (A : Stage d r 0) (j : ℕ)
    (x : Rows d (ranks m A (j+2))) :
    act (cols m A j) (act (cols m A (j+1)) x) = 0 := by
  have h (i : Fin (ranks m A (j+2))) : act (cols m A j) (cols m A (j+1) i) = 0 :=
    (show cols m A (j+1) i ∈ kernelFamily (cols m A j) 0 from basisList_mem _ _ i).2
  funext l
  simp only [act,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  simp_rw [← mul_assoc,← Finset.sum_mul]
  exact mul_eq_zero_of_left (congrFun (h i) l) _

theorem zero_linear_term (m : MonomialOrder (Fin d)) (A : Stage d r 0) (j : ℕ)
    (x : Rows d (ranks m A (j+1))) (h0 : homogeneous 0 x) (h : act (cols m A j) x = 0) : x=0 :=
  constant_unique _ (stages m A j).2.finite x h0 h

theorem next_lift (m : MonomialOrder (Fin d)) (A : Stage d r 0) (j k : ℕ)
    (x : Rows d (ranks m A (j+1))) (hom : homogeneous (k+1) x) (h : act (cols m A j) x = 0) :
    ∃ y, homogeneous k y ∧ act (cols m A (j+1)) y = x :=
  (stages m A (j+1)).2.presents.onto k x ⟨hom,h⟩

theorem top_slice (m : MonomialOrder (Fin d)) (A : Stage d r 0) (k : ℕ)
    (x : Rows d (ranks m A (d+1))) (hom : homogeneous k x) (h : act (cols m A d) x = 0) : x=0 := by
  cases k with
  | zero => exact zero_linear_term m A d x hom h
  | succ k => exact (stages m A (d+1)).2.zero_space (by omega) k x ⟨hom,h⟩

def component (k : ℕ) (x : Rows d r) : Rows d r := fun i => homogeneousComponent k (x i)
def maxDegree (x : Rows d r) := Finset.univ.sup (fun i => (x i).totalDegree)

theorem decompose (x : Rows d r) : ∑ k ∈ Finset.range (maxDegree x+1), component k x = x := by
  funext i
  simp only [component,Finset.sum_apply]
  calc
    _ = ∑ k ∈ Finset.range ((x i).totalDegree+1), homogeneousComponent k (x i) := by
      symm; apply Finset.sum_subset
      · exact Finset.range_mono (Nat.add_le_add_right (Finset.le_sup (f := fun j => (x j).totalDegree) (Finset.mem_univ i)) _)
      · intro k _ hk
        exact homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range] at hk; omega)
    _ = _ := sum_homogeneousComponent _

theorem component_mul {a b : Poly d} {D : ℕ} (ha : a.IsHomogeneous D) (k : ℕ) :
    homogeneousComponent (D+k) (a*b) = a * homogeneousComponent k b := by
  let N := max (b.totalDegree+1) (k+1)
  have decomp : ∑ i ∈ Finset.range N, homogeneousComponent i b = b := by
    calc
      _ = ∑ i ∈ Finset.range (b.totalDegree+1), homogeneousComponent i b := by
        symm; apply Finset.sum_subset (Finset.range_mono (Nat.le_max_left _ _))
        intro j _ hj
        exact homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range] at hj; omega)
      _ = _ := sum_homogeneousComponent b
  conv_lhs => rw [← decomp,Finset.mul_sum,map_sum]
  have one (i : ℕ) : homogeneousComponent (D+k) (a * homogeneousComponent i b) =
      if k=i then a * homogeneousComponent i b else 0 := by
    simpa only [Nat.add_right_inj] using (homogeneousComponent_of_mem (m := D+k)
      (ha.mul (homogeneousComponent_isHomogeneous i b)))
  simp_rw [one]
  have hk : k ∈ Finset.range N := Finset.mem_range.mpr ((Nat.lt_succ_self k).trans_le (Nat.le_max_right _ _))
  simp [hk]

theorem act_component {c : ℕ} {g : Fin c → Rows d r} {D : ℕ}
    (hg : ∀ i, homogeneous D (g i)) (x : Rows d c) (k : ℕ) :
    act g (component k x) = component (D+k) (act g x) := by
  funext j
  simp only [act,component,map_sum]
  exact Finset.sum_congr rfl (fun i _ => (component_mul (hg i j) k).symm)

theorem act_sum {ι : Type*} {c : ℕ} (g : Fin c → Rows d r) (F : Finset ι) (u : ι → Rows d c) :
    act g (∑ i ∈ F, u i) = ∑ i ∈ F, act g (u i) := by
  funext j; simp only [act,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

theorem exact_at (m : MonomialOrder (Fin d)) (A : Stage d r 0) (j : ℕ)
    (x : Rows d (ranks m A (j+1))) (h : act (cols m A j) x = 0) :
    ∃ y, act (cols m A (j+1)) y = x := by
  classical
  have ker (k : ℕ) : act (cols m A j) (component k x) = 0 := by
    rw [act_component (entry_degree m A j),h]
    funext i; exact map_zero _
  have lift (k : ℕ) : ∃ y, act (cols m A (j+1)) y = component k x := by
    cases k with
    | zero =>
      rw [zero_linear_term m A j (component 0 x) (fun i => homogeneousComponent_isHomogeneous _ _) (ker 0)]
      exact ⟨0,act_zero _⟩
    | succ k =>
      obtain ⟨y,_,he⟩ := next_lift m A j k _ (fun i => homogeneousComponent_isHomogeneous _ _) (ker _)
      exact ⟨y,he⟩
  choose y hy using lift
  refine ⟨∑ k ∈ Finset.range (maxDegree x+1), y k,?_⟩
  rw [act_sum]
  simpa only [hy] using decompose x

theorem injective_top (m : MonomialOrder (Fin d)) (A : Stage d r 0) :
    Function.Injective (act (cols m A d)) := by
  intro x y eq
  have h0 : act (cols m A d) (x-y) = 0 := by rw [act_sub,eq,sub_self]
  apply sub_eq_zero.mp
  rw [← decompose (x-y)]
  apply Finset.sum_eq_zero
  intro k _
  apply top_slice m A k (component k (x-y)) (fun i => homogeneousComponent_isHomogeneous _ _)
  rw [act_component (entry_degree m A d),h0]
  funext i; exact map_zero _

#print axioms exact_at
#print axioms injective_top
#print axioms consecutive
end ADMath.ResolutionTower
