import ADMath.ResolutionFamily

/-! The rank and incidence test for polynomial resolutions in arbitrary
frames. Exactness is recovered from the fixed Hilbert function and linear
independence of the limiting columns. -/
noncomputable section
open MvPolynomial
namespace ADMath.ResolutionFrames
open KoszulStrands FilteredKoszul IdealLimits InitialIdeals LinearGeneration
open ResolutionStep ResolutionStages ResolutionTower ResolutionFamily
variable {d r c D : ℕ} {H : ℕ → ℕ}

theorem constant_injective {g : Fin c → Rows d r} (ind : LinearIndependent ℂ g)
    {u : Rows d c} (hu : homogeneous 0 u) (eq : act g u = 0) : u = 0 := by
  let a := fun i => coeff 0 (u i)
  have hc (i) : u i = C (a i) := totalDegree_eq_zero_iff_eq_C.mp
    ((totalDegree_zero_iff_isHomogeneous (Fin d)).mpr (hu i))
  have lr : ∑ i, a i • g i = 0 := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_C_mul]
    simpa only [act,hc,mul_comm (g _ _),Pi.zero_apply] using congrFun eq j
  have h0 := Fintype.linearIndependent_iff.mp ind a lr
  funext i; simp [hc i,h0 i]

theorem arbitrary_cover {M : Family d r} {g : Fin c → Rows d r} (stable : Stable M)
    (regular : Regular M) (finite : FiniteDimensional ℂ (M 0))
    (belongs : ∀ i, g i ∈ M 0) (ind : LinearIndependent ℂ g)
    (count : c = Module.finrank ℂ (M 0)) : Presents M g := by
  letI := finite
  let v := fun i => (⟨g i,belongs i⟩ : M 0)
  have li : LinearIndependent ℂ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a eq
    apply Fintype.linearIndependent_iff.mp ind a
    simpa only [map_sum,map_smul,map_zero] using congrArg (M 0).subtype eq
  let b := Basis.mk li (li.span_eq_top_of_card_eq_finrank' (by simpa using count)).ge
  have bval (i : Fin c) : (b i).val = g i := by simp [b,v]
  constructor
  · intro k u hu
    have he : act g u = ∑ i, times (u i) (g i) := by
      funext j; simp [act,Finset.sum_apply,times,mul_comm]
    rw [he]
    apply (M k).sum_mem
    intro i _
    simpa using stable 0 k _ (hu i) _ (belongs i)
  · intro k x hx
    let b₀ := basisList (M 0) finite
    obtain ⟨u,hu,eu⟩ := (basis_presents regular stable finite).onto k x hx
    let a := fun (t : Fin (Module.finrank ℂ (M 0))) => b.repr ⟨b₀ t,basisList_mem _ _ t⟩
    have rep (t : Fin (Module.finrank ℂ (M 0))) (j : Fin r) : ∑ i, C (a t i) * g i j = b₀ t j := by
      have eq := congrArg (M 0).subtype (b.sum_repr ⟨b₀ t,basisList_mem _ _ t⟩)
      have eq' := congrFun eq j
      simpa [a,map_sum,map_smul,Finset.sum_apply,smul_eq_C_mul,bval] using eq'
    refine ⟨fun i => ∑ t, C (a t i) * u t,fun i => (degreeSpace d k).sum_mem
      (fun t _ => (hu t).C_mul _),?_⟩
    rw [← eu]
    funext j
    simp only [act,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    calc
      _ = ∑ i, (C (a t i) * g i j) * u t := Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [← Finset.sum_mul,rep]

theorem kernel_base {M : Family d r} {g : Fin c → Rows d r} (m : MonomialOrder (Fin d))
    (cover : Presents M g) (ind : LinearIndependent ℂ g) {p : ℕ}
    (prev : BaseVanishes M (p+1)) : BaseVanishes (kernelFamily g) p := by
  intro f hf df
  obtain ⟨w,hw,dw⟩ := free_regular m 0 p f ⟨fun e => (hf.1 e).1,hf.2⟩ df
  have hv : level M 0 (p+1) (fun e => act g (w e)) :=
    ⟨fun e => cover.maps _ _ (hw.1 e),fun e he => by simp [hw.2 e he,act_zero]⟩
  have dv : boundary (fun e => act g (w e)) = 0 := by
    rw [boundary_act,dw]
    exact funext fun e => (hf.1 e).2
  have zero := prev _ hv dv
  have wz : w = 0 := funext fun e => constant_injective ind (hw.1 e) (congrFun zero e)
  rw [← dw,wz]
  funext e i
  exact differential_zero X e

abbrev Matrices (d D : ℕ) (H : ℕ → ℕ) := (j : ℕ) →
  Fin (sizes d D H (j+1)) → Rows d (sizes d D H j)

structure FrameConditions (I : Ideal (Poly d)) (D : ℕ) (H : ℕ → ℕ) (B : Matrices d D H) : Prop where
  bottom : ∀ i, B 0 i (0:Fin 1) ∈ I
  degrees : ∀ j i l, (B j i l).IsHomogeneous (if j=0 then D else 1)
  independent : ∀ j, LinearIndependent ℂ (B j)
  incidence : ∀ j i, act (B j) (B (j+1) i) = 0

def terms (I : Ideal (Poly d)) (B : Matrices d D H) :
    (j : ℕ) → Family d (sizes d D H j)
  | 0 => slices I D
  | j+1 => kernelFamily (B j)

def KoszulBound (I : Ideal (Poly d)) (D : ℕ) : Prop :=
  ∀ p q, D < (q+1)+p → ∀ f : Face d → Poly d,
    Strand I (q+1) p f → differential X f = 0 → ∃ u, Strand I q (p+1) u ∧ differential X u = f

theorem full_stage (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) (D : ℕ) (H : ℕ → ℕ)
    (hilb : ∀ n, hilbertValue I n = H n) (reg : KoszulBound I D)
    (B : Matrices d D H) (F : FrameConditions I D H B) (j : ℕ) :
    ∃ A : Stage d (sizes d D H j) j, A.M = terms I B j ∧
      (∀ k, Module.finrank ℂ (A.M k) = dimensions d D H j k) ∧ Presents A.M (B j) := by
  have belongs (j) (i) : B j i ∈ terms I B j 0 := by
    cases j with
    | zero => exact ⟨F.bottom i,by simpa using F.degrees 0 i (0:Fin 1)⟩
    | succ j => exact ⟨fun l => by simpa using F.degrees (j+1) i l,F.incidence j i⟩
  induction j with
  | zero =>
    let A := base I D reg
    have dim (k) := tower_dimensions m I D H hilb reg 0 k
    refine ⟨A,rfl,dim,arbitrary_cover A.stable A.regular A.finite (belongs 0) (F.independent 0) (dim 0).symm⟩
  | succ j ih =>
    obtain ⟨A,eA,hA,cover⟩ := ih
    let A' : Stage d (sizes d D H (j+1)) (j+1) :=
      { M := kernelFamily (B j), offset := 1
        hom k _ hx i := by simpa only [add_comm 1 k] using hx.1 i
        stable := kernel_stable _
        regular := regular_kernel m A.regular cover
        terminates p high := kernel_base m cover (F.independent j) (A.terminates (p+1) (by omega)) }
    have dim (k) : Module.finrank ℂ (A'.M k) = dimensions d D H (j+1) k := by
      change Module.finrank ℂ (kernelFamily (B j) k) = _
      rw [kernel_dimension cover,hA]
      rfl
    exact ⟨A',rfl,dim,arbitrary_cover A'.stable A'.regular A'.finite
      (belongs (j+1)) (F.independent _) (dim 0).symm⟩

theorem resolves_of_frames (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) (D : ℕ) (H : ℕ → ℕ)
    (gr : GradedIdeal I) (hilb : ∀ n, hilbertValue I n = H n) (reg : KoszulBound I D)
    (B : Matrices d D H) (F : FrameConditions I D H B) : Resolves I D (sizes d D H) B := by
  have covers (j : ℕ) : Presents (terms I B j) (B j) := by
    obtain ⟨A,h,_,cover⟩ := full_stage m I D H hilb reg B F j
    exact h ▸ cover
  have kernelPieces (j : ℕ) (x : Rows d (sizes d D H (j+1))) (hx : act (B j) x = 0) (k : ℕ) :
      act (B j) (component k x) = 0 := by
    rw [act_component (F.degrees j),hx]
    funext i; exact map_zero _
  constructor
  · intro h
    constructor
    · rintro ⟨u,eu⟩
      have e : h = ∑ i, B 0 i (0:Fin 1) * u i := (congrFun eu (0:Fin 1)).symm
      refine ⟨e ▸ I.sum_mem (fun i _ => I.mul_mem_right _ (F.bottom i)),?_⟩
      intro k hk
      rw [e,map_sum]
      apply Finset.sum_eq_zero
      intro i _
      conv in (u i) => rw [← sum_homogeneousComponent (u i)]
      rw [Finset.mul_sum,map_sum]
      apply Finset.sum_eq_zero
      intro j _
      have hg : (B 0 i (0:Fin 1)).IsHomogeneous D := by simpa using F.degrees 0 i (0:Fin 1)
      rw [homogeneousComponent_of_mem (hg.mul (homogeneousComponent_isHomogeneous j (u i)))]
      simp [show k ≠ D+j by omega]
    · rintro ⟨hi,low⟩
      have lift (k : ℕ) : ∃ u, act (B 0) u = fun _ => homogeneousComponent k h := by
        by_cases hd : D ≤ k
        · have M : (fun _ : Fin 1 => homogeneousComponent k h) ∈ terms I B 0 (k-D) :=
            ⟨gr h hi k,by simpa only [Nat.add_sub_of_le hd] using homogeneousComponent_isHomogeneous k h⟩
          obtain ⟨u,_,eq⟩ := (covers 0).onto _ _ M
          exact ⟨u,eq⟩
        · exact ⟨0,by rw [act_zero,low k (by omega)]; rfl⟩
      choose u hu using lift
      refine ⟨∑ k ∈ Finset.range (h.totalDegree+1), u k,?_⟩
      rw [act_sum]
      funext i
      simpa only [Finset.sum_apply,hu] using sum_homogeneousComponent h
  · exact F.degrees
  · intro j x
    funext l
    simp only [act,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp_rw [← mul_assoc,← Finset.sum_mul]
    exact mul_eq_zero_of_left (congrFun (F.incidence j i) l) _
  · intro j _ x hx
    have lift (k : ℕ) : ∃ y, act (B (j+1)) y = component k x := by
      cases k with
      | zero =>
        have hz : component 0 x = 0 := constant_injective (F.independent j)
          (fun i => homogeneousComponent_isHomogeneous _ _) (kernelPieces j x hx 0)
        exact ⟨0,(act_zero _).trans hz.symm⟩
      | succ k =>
        obtain ⟨y,_,he⟩ := (covers (j+1)).onto k (component (k+1) x)
          ⟨fun _ => homogeneousComponent_isHomogeneous _ _,kernelPieces j x hx _⟩
        exact ⟨y,he⟩
    choose y hy using lift
    refine ⟨∑ k ∈ Finset.range (maxDegree x+1), y k,?_⟩
    rw [act_sum]
    simpa only [hy] using decompose x
  · intro x y eq
    have hz : act (B d) (x-y) = 0 := by rw [act_sub,eq,sub_self]
    let z := x-y
    obtain ⟨A,eA,_,_⟩ := full_stage m I D H hilb reg B F (d+1)
    apply sub_eq_zero.mp
    change z = 0
    rw [← decompose z]
    apply Finset.sum_eq_zero
    intro k _
    cases k with
    | zero =>
      exact constant_injective (F.independent d) (fun i => homogeneousComponent_isHomogeneous _ _)
        (kernelPieces d z hz 0)
    | succ k =>
      apply A.zero_space (by omega) k
      rw [eA]
      exact ⟨fun i => homogeneousComponent_isHomogeneous _ _,kernelPieces d z hz _⟩

theorem uniform_frame_criterion (m : MonomialOrder (Fin d)) (H : ℕ → ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ I : Ideal (Poly d), GradedIdeal I → (∀ n, hilbertValue I n = H n) →
      ∀ B : Matrices d D H, FrameConditions I D H B → Resolves I D (sizes d D H) B := by
  obtain ⟨D,hD,reg⟩ := uniform_koszul_exact m H
  exact ⟨D,hD,fun I gr hilb => resolves_of_frames m I D H gr hilb (reg I hilb)⟩

#print axioms resolves_of_frames
#print axioms uniform_frame_criterion
end ADMath.ResolutionFrames
