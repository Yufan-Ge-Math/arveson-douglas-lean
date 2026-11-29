import ADMath.UnitaryResolution

/-! The tensor spaces of a linear resolution are intrinsic to its ideal.
Constant comparison matrices are built degree by degree by taking the
homogeneous degree-zero part of polynomial lifts. -/
noncomputable section
open MvPolynomial
namespace ADMath.IntrinsicResolution
open ResolutionStep ResolutionFamily ResolutionTower ResolutionEmbedding
variable {d D : ℕ} {H : ℕ → ℕ}

def mix {R : Type*} [CommSemiring R] {a b : ℕ} (P : Fin a → Fin b → R) (u : Fin a → R)
    (l : Fin b) : R := ∑ i, P i l * u i

def constants {a b : ℕ} (P : Fin a → Fin b → ℂ) (i : Fin a) (k : Fin b) : Poly d := C (P i k)

theorem compose_mix {R : Type*} [CommSemiring R] {a b c : ℕ} (A : Fin b → Fin c → R)
    (B : Fin a → Fin b → R) (u : Fin a → R) :
    mix A (mix B u) = mix (fun i => mix A (B i)) u := by
  funext k
  simp only [mix,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem basis_column {a b : ℕ} (A : Fin a → Rows d b) (k : Fin a) :
    act A (fun l => if k=l then 1 else 0) = A k := by
  funext i; simp [act,mul_ite]

theorem constant_lift {a b t : ℕ} {A : Fin a → Rows d b} (hA : ∀ i, homogeneous t (A i))
    {v : Rows d b} (hv : homogeneous t v) {u : Rows d a} (eq : act A u=v) :
    ∃ c : Fin a → ℂ, act A (fun i => C (c i)) = v := by
  let u₀ := component 0 u
  have hc (i) : u₀ i = C (coeff 0 (u₀ i)) := totalDegree_eq_zero_iff_eq_C.mp
    ((totalDegree_zero_iff_isHomogeneous (Fin d)).mpr (homogeneousComponent_isHomogeneous 0 (u i)))
  refine ⟨fun i => coeff 0 (u₀ i),?_⟩
  simp_rw [←hc]
  rw [show act A u₀ = component (t+0) (act A u) from act_component hA u 0,eq,Nat.add_zero]
  funext k
  simp [component,homogeneousComponent_of_mem (hv k)]

abbrev Idx (d D : ℕ) (H : ℕ → ℕ) (j : ℕ) := Fin (sizes d D H j)
abbrev MatrixAt (d D : ℕ) (H : ℕ → ℕ) (j : ℕ) := Idx d D H j → Idx d D H j → ℂ

def ColumnEq (B B' : Matrices d D H) (j : ℕ) (P : MatrixAt d D H j) (Q : MatrixAt d D H (j+1)) :=
  ∀ k, act (B' j) (fun i => C (Q k i)) = mix (constants P) (B j k)

theorem chain {B B' : Matrices d D H} {j P Q} (h : ColumnEq B B' j P Q)
    (u : Rows d (sizes d D H (j+1))) :
    act (B' j) (mix (constants Q) u) = mix (constants P) (act (B j) u) := by
  change mix (B' j) (mix (constants Q) u) = mix (constants P) (mix (B j) u)
  rw [compose_mix,compose_mix]
  exact congrArg (fun A => mix A u) (funext h)

theorem first {I : Ideal (Poly d)} {B B' : Matrices d D H} (hB : Resolves I D _ B)
    (hB' : Resolves I D _ B') :
    ∃ Q, ColumnEq B B' 0 (fun _ _ => 1) Q := by
  have one (f : Rows d 1) : mix (constants (fun _ _ : Fin 1 => (1:ℂ))) f = f := by
    funext i; simp [mix,constants,Subsingleton.elim i (0:Fin 1)]
  have bottom (k) : ∃ c : Idx d D H 1 → ℂ, act (B' 0) (fun i => C (c i)) = B 0 k := by
    have ef : (fun _ : Fin 1 => B 0 k (0 : Fin 1)) = B 0 k :=
      funext fun i => congrArg (B 0 k) (Subsingleton.elim 0 i)
    have mem := (hB.bottom (B 0 k (0:Fin 1))).mp ⟨_,(basis_column _ k).trans ef.symm⟩
    obtain ⟨u,hu⟩ := (hB'.bottom _).mpr mem
    exact constant_lift (hB'.degrees 0) (hB.degrees 0 k) (hu.trans ef)
  choose Q hQ using bottom
  exact ⟨Q,fun k => (hQ k).trans (one _).symm⟩

theorem next {I : Ideal (Poly d)} {B B' : Matrices d D H} (hB : Resolves I D _ B)
    (hB' : Resolves I D _ B') {j P Q} (hj : j<d) (h : ColumnEq B B' j P Q) :
    ∃ T, ColumnEq B B' (j+1) Q T := by
  have each (k : Idx d D H (j+2)) : ∃ c : Idx d D H (j+2) → ℂ,
      act (B' (j+1)) (fun i => C (c i)) = mix (constants Q) (B (j+1) k) := by
    have cycle : act (B j) (B (j+1) k) = 0 := by
      rw [←basis_column (B (j+1)) k]
      exact hB.comp_zero j _
    have cycle' := chain h (B (j+1) k)
    rw [cycle] at cycle'
    have zz : mix (constants (d:=d) P) 0 = 0 := by funext l; simp [mix]
    obtain ⟨u,hu⟩ := hB'.exact j hj _ (cycle'.trans zz)
    apply constant_lift (hB'.degrees (j+1)) _ hu
    intro i
    exact (IdealLimits.degreeSpace d _).sum_mem fun k' _ => (hB.degrees (j+1) k k').C_mul _
  choose T hT using each
  exact ⟨T,hT⟩

def dot {a : ℕ} (u v : Fin a → ℂ) := ∑ i, u i * v i

theorem dot_mix {a b : ℕ} (P : Fin a → Fin b → ℂ) (u : Fin a → ℂ) (v : Fin b → ℂ) :
    dot u (fun i => dot (P i) v) = dot (mix P u) v := by
  simp only [dot,mix,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun l _ => by ring

def Represents (B B' : Matrices d D H) (j : ℕ) (Q : MatrixAt d D H (j+1)) :=
  ∀ k, embed B j k = assemble (embed B' j) (Q k)

theorem represents_first {B B' : Matrices d D H} {Q} (h : ColumnEq B B' 0 (fun _ _ => 1) Q) :
    Represents B B' 0 Q := by
  intro k
  have e := congrFun (h k) (0:Fin 1)
  have p : B 0 k (0:Fin 1) = MovingFrame.combination (fun i => B' 0 i (0:Fin 1)) (Q k) := by
    simpa only [mix,constants,act,sizes,Fintype.sum_unique,MovingFrame.combination,map_one,one_mul,
      mul_comm (B' 0 _ _)] using e.symm
  change TensorDerivative.tensor D (B 0 k (0:Fin 1)) = _
  rw [p,tensor_combination]
  rfl

theorem represents_next {B B' : Matrices d D H} {j P Q}
    (prev : Represents B B' j P) (h : ColumnEq B B' (j+1) P Q) : Represents B B' (j+1) Q := by
  intro k
  funext w
  rw [←Fin.cons_self_tail w]
  let i := w 0
  let v := Fin.tail w
  let A := fun t l => linear (B' (j+1) t l) i
  let f := fun l => linear (B (j+1) k l) i
  let g := fun l => embed B' j l v
  have e : mix A (Q k) = mix P f := by
    funext t
    have eq := congrArg (fun p => linear p i) (congrFun (h k) t)
    simp only [act,mix,constants,linear,mul_comm (B' _ _ _) (C _),
      ResolutionTensors.tensor_sum,ResolutionTensors.tensor_scalar] at eq
    simpa only [mix,A,f,linear,mul_comm _ (Q k _)] using eq
  calc
    _ = dot f (fun l => dot (P l) g) := by
      simp only [embed_cons,dot,f,i,g,v]
      exact Finset.sum_congr rfl (fun l _ => congrArg (_ * ·) (congrFun (prev l) v))
    _ = dot (mix P f) g := dot_mix P f g
    _ = dot (mix A (Q k)) g := congrArg (fun c => dot c g) e.symm
    _ = dot (Q k) (fun t => dot (A t) g) := (dot_mix A (Q k) g).symm
    _ = _ := by simp only [assemble,embed_cons,dot,A,i,g,v]

/-- A constant matrix simultaneously compares the differential columns
and the full embedded tensors at every stage, including the terminal one. -/
theorem comparison {I : Ideal (Poly d)} {B B' : Matrices d D H}
    (hB : Resolves I D _ B) (hB' : Resolves I D _ B') (j : ℕ) (hj : j≤d) :
    ∃ P Q, ColumnEq B B' j P Q ∧ Represents B B' j Q := by
  induction j with
  | zero =>
    obtain ⟨Q,h⟩ := first hB hB'
    exact ⟨_,_,h,represents_first h⟩
  | succ j ih =>
    obtain ⟨P,Q,h,rep⟩ := ih (by omega)
    obtain ⟨T,ht⟩ := next hB hB' (by omega : j<d) h
    exact ⟨Q,T,ht,represents_next rep ht⟩

theorem reassemble {B B' : Matrices d D H} {j Q} (rep : Represents B B' j Q)
    (c : Idx d D H (j+1) → ℂ) :
    assemble (embed B j) c = assemble (embed B' j) (mix Q c) := by
  funext w
  change dot c (fun l => embed B j l w) = _
  rw [show (fun l => embed B j l w) = (fun l => dot (Q l) (fun t => embed B' j t w)) from
    funext fun l => congrFun (rep l) w]
  exact dot_mix Q c (fun l => embed B' j l w)

/-- Any two resolutions of the same ideal and fixed degree and ranks give
exactly the same physical tensor subspace at all syzygy levels. -/
theorem tensor_image_eq {I : Ideal (Poly d)} {B B' : Matrices d D H}
    (hB : Resolves I D _ B) (hB' : Resolves I D _ B') (j : ℕ) (hj : j≤d) :
    Set.range (assemble (embed B j)) = Set.range (assemble (embed B' j)) := by
  apply Set.Subset.antisymm
  · obtain ⟨_,_,_,rep⟩ := comparison hB hB' j hj
    rintro _ ⟨c,rfl⟩
    exact ⟨_,(reassemble rep c).symm⟩
  · obtain ⟨_,_,_,rep⟩ := comparison hB' hB j hj
    rintro _ ⟨c,rfl⟩
    exact ⟨_,(reassemble rep c).symm⟩

theorem constant_kernel {I : Ideal (Poly d)} {B : Matrices d D H} (hB : Resolves I D _ B)
    {j : ℕ} (hj : j≤d) {c : Idx d D H (j+1) → ℂ} (hc : act (B j) (fun i => C (c i))=0) : c=0 := by
  by_cases hj' : j=d
  · subst j
    have eq := hB.top_injective (hc.trans (act_zero _).symm)
    funext i
    simpa using congrArg (constantCoeff : Poly d →+* ℂ) (congrFun eq i)
  · obtain ⟨v,hv⟩ := hB.exact j (by omega) _ hc
    have z (i l) : constantCoeff (B (j+1) i l)=0 := by
      change coeff 0 _ = 0
      apply (hB.degrees (j+1) i l).coeff_eq_zero
      simp
    funext l
    have eq := congrArg (constantCoeff : Poly d →+* ℂ) (congrFun hv l)
    simpa only [act,map_sum,map_mul,z,zero_mul,Finset.sum_const_zero,constantCoeff_C,Pi.zero_apply] using eq.symm

theorem polynomial_zero {t : ℕ} {p : Poly d} (h : p.IsHomogeneous t)
    (ht : TensorDerivative.tensor t p = 0) : p=0 := by
  apply MvPolynomial.funext
  intro z
  rw [←TensorDerivative.evaluate_tensor z h,ht]
  simp

theorem embed_kernel {I : Ideal (Poly d)} {B : Matrices d D H} (hB : Resolves I D _ B)
    (j : ℕ) (hj : j≤d) (c : Idx d D H (j+1) → ℂ) (hc : assemble (embed B j) c=0) : c=0 := by
  induction j with
  | zero =>
    apply constant_kernel hB hj
    funext l
    have eq := (tensor_combination (D := D) (fun k => B 0 k (0:Fin 1)) c).trans hc
    have hg : (MovingFrame.combination (fun k => B 0 k (0:Fin 1)) c).IsHomogeneous D :=
      (IdealLimits.degreeSpace d D).sum_mem (fun i _ => (hB.degrees 0 i (0:Fin 1)).C_mul _)
    change Fin 1 at l
    simpa only [act,Subsingleton.elim l (0:Fin 1),MovingFrame.combination,mul_comm _ (C _),
      Pi.zero_apply] using polynomial_zero hg eq
  | succ j ih =>
    apply constant_kernel hB hj
    let q := fun l => MovingFrame.combination (fun k => B (j+1) k l) c
    have vanish (i) : (fun l => linear (q l) i) = 0 := by
      apply ih (by omega)
      funext w
      exact (assemble_cons B j c i w).symm.trans (congrFun hc (Fin.cons i w))
    funext l
    have hg : (q l).IsHomogeneous 1 :=
      (IdealLimits.degreeSpace d 1).sum_mem (fun k _ => (hB.degrees (j+1) k l).C_mul _)
    have ht : TensorDerivative.tensor 1 (q l)=0 := by
      funext w
      have eq : (fun _ : Fin 1 => w 0) = w := funext fun t => congrArg w (Subsingleton.elim 0 t)
      exact eq ▸ congrFun (vanish (w 0)) l
    simpa only [act,q,MovingFrame.combination,mul_comm _ (C _),Pi.zero_apply] using polynomial_zero hg ht

theorem embed_injective {I : Ideal (Poly d)} {B : Matrices d D H} (hB : Resolves I D _ B)
    (j : ℕ) (hj : j≤d) : Function.Injective (assemble (embed B j)) := by
  intro c e he
  apply sub_eq_zero.mp
  apply embed_kernel hB j hj
  funext w
  simpa only [assemble,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,Pi.zero_apply,sub_eq_zero] using congrFun he w

def mixLinear {a b : ℕ} (Q : Fin a → Fin b → ℂ) : (Fin a → ℂ) →ₗ[ℂ] (Fin b → ℂ) where
  toFun := mix Q
  map_add' u v := by funext i; simp [mix,mul_add,Finset.sum_add_distrib]
  map_smul' t u := by
    funext i
    simp only [mix,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

theorem change_bijective {I : Ideal (Poly d)} {B B' : Matrices d D H}
    (hB : Resolves I D _ B) (hB' : Resolves I D _ B') {j Q} (hj : j≤d)
    (h : Represents B B' j Q) : Function.Bijective (mixLinear Q) := by
  constructor
  · intro a b eq
    apply embed_injective hB j hj
    rw [reassemble h a,reassemble h b]
    exact congrArg (assemble (embed B' j)) eq
  · intro b
    have mem : assemble (embed B' j) b ∈ Set.range (assemble (embed B j)) :=
      (tensor_image_eq hB hB' j hj).symm ▸ ⟨b,rfl⟩
    obtain ⟨a,ha⟩ := mem
    exact ⟨a,embed_injective hB' j hj ((reassemble h a).symm.trans ha)⟩

/-- The unique constant linear change between the two embedded frames. -/
theorem exists_frame_change {I : Ideal (Poly d)} {B B' : Matrices d D H}
    (hB : Resolves I D _ B) (hB' : Resolves I D _ B') (j : ℕ) (hj : j≤d) :
    ∃! e : (Idx d D H (j+1) → ℂ) ≃ₗ[ℂ] (Idx d D H (j+1) → ℂ),
      ∀ c, assemble (embed B j) c = assemble (embed B' j) (e c) := by
  obtain ⟨_,Q,_,h⟩ := comparison hB hB' j hj
  refine ⟨LinearEquiv.ofBijective (mixLinear Q) (change_bijective hB hB' hj h),reassemble h,?_⟩
  intro e he
  apply LinearEquiv.ext
  intro c
  exact embed_injective hB' j hj ((he c).symm.trans (reassemble h c))

/-- The frame change preserves the physical fiber metric for every
projective point and every transverse scale, with no Euclidean condition
number on the comparison matrix. -/
theorem pointwise_naturality {s : ℕ} {I : Ideal (Poly (s+1))} {B B' : Matrices (s+1) D H}
    (hB : Resolves I D _ B) (hB' : Resolves I D _ B') (j : ℕ) (hj : j≤s+1) :
    ∃ e : (Idx (s+1) D H (j+1) → ℂ) ≃ₗ[ℂ] (Idx (s+1) D H (j+1) → ℂ),
      ∀ c, assemble (embed B j) c = assemble (embed B' j) (e c) ∧
        ∀ r : ℝ, ∀ y : ProjectiveMeasure.Base s,
          MovingTensorNorm.tensorEnergy r (assemble (embed B j) c) y =
            MovingTensorNorm.tensorEnergy r (assemble (embed B' j) (e c)) y := by
  obtain ⟨e,he,_⟩ := exists_frame_change hB hB' j hj
  refine ⟨e,fun c => ⟨he c,?_⟩⟩
  intro r y
  rw [he c]

#print axioms exists_frame_change
#print axioms pointwise_naturality
#print axioms tensor_image_eq
end ADMath.IntrinsicResolution
