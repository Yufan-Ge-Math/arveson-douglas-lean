import ADMath.ResolutionCompact

/-! Every ideal in the fixed Hilbert family has a parameter in the compact
incidence space, using an orthonormal basis chosen at each syzygy stage. -/
noncomputable section
open MvPolynomial Set Metric
open scoped ADMath.CompletedQuotient InnerProductSpace
namespace ADMath.ResolutionRealization
open KoszulStrands FilteredKoszul InitialIdeals LinearGeneration IdealLimits
open ResolutionStep ResolutionStages ResolutionTower ResolutionFamily ResolutionFrames ResolutionCompact
variable {d r n D : ℕ} {H : ℕ → ℕ}

def coordinateLift (v : Rows d r) (h : homogeneous n v) : Space d r n :=
  fun i => ⟨v i,h i⟩

def coordIso (V : Submodule ℂ (Rows d r)) (hom : ∀ v ∈ V, homogeneous n v) :
    V.comap (toRows (n := n)) ≃ₗ[ℂ] V where
  toFun x := ⟨toRows x.val,x.property⟩
  invFun x := ⟨coordinateLift x.val (hom _ x.property),x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem has_frame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (W : Submodule ℂ E) (c : ℕ) (rank : Module.finrank ℂ W = c) :
    ∃ F : Fin c → closedBall (0:E) 1,
      Orthonormal ℂ (fun i => (F i).val) ∧ ∀ i, (F i).val ∈ W := by
  let b := (stdOrthonormalBasis ℂ W).reindex (finCongr rank)
  let F : Fin c → closedBall (0:E) 1 := fun i => ⟨b i,by
    rw [mem_closedBall,dist_zero_right]; exact (b.orthonormal.norm_eq_one i).le⟩
  refine ⟨F,?_,fun i => (b i).property⟩
  rw [orthonormal_iff_ite]
  intro i j
  exact orthonormal_iff_ite.mp b.orthonormal i j

theorem choose_frame (V : Submodule ℂ (Rows d r)) (hom : ∀ v ∈ V, homogeneous n v)
    (c : ℕ) (dim : Module.finrank ℂ V = c) :
    ∃ F : Fin c → closedBall (0:Space d r n) 1,
      Orthonormal ℂ (fun i => (F i).val) ∧ ∀ i, toRows (F i).val ∈ V :=
  has_frame (V.comap toRows) c ((coordIso V hom).finrank_eq.trans dim)

structure State (d D : ℕ) (H : ℕ → ℕ) (j : ℕ) where
  stage : Stage d (sizes d D H j) j
  offset : stage.offset = deg D j
  dim : ∀ k, Module.finrank ℂ (stage.M k) = dimensions d D H j k

def State.selection {j : ℕ} (s : State d D H j) :
    ∃ F : Fin (sizes d D H (j+1)) → closedBall (0:E d D H j) 1,
      Orthonormal ℂ (fun i => (F i).val) ∧ ∀ i, toRows (F i).val ∈ s.stage.M 0 :=
  choose_frame _ (fun x hx i => by simpa only [s.offset,Nat.add_zero] using s.stage.hom 0 x hx i)
    _ (s.dim 0)

def State.frame {j : ℕ} (s : State d D H j) := s.selection.choose
def State.rows {j : ℕ} (s : State d D H j) := fun i => toRows (s.frame i).val

theorem State.orth {j : ℕ} (s : State d D H j) :
    Orthonormal ℂ (fun i => (s.frame i).val) := s.selection.choose_spec.1

theorem State.mem {j : ℕ} (s : State d D H j) (i) : s.rows i ∈ s.stage.M 0 := s.selection.choose_spec.2 i

theorem State.independent {j : ℕ} (s : State d D H j) : LinearIndependent ℂ s.rows :=
  s.orth.linearIndependent.map' toRows (LinearMap.ker_eq_bot.mpr toRows_injective)

theorem State.presents {j : ℕ} (s : State d D H j) : Presents s.stage.M s.rows :=
  arbitrary_cover s.stage.stable s.stage.regular s.stage.finite s.mem s.independent (s.dim 0).symm

def State.next {j : ℕ} (m : MonomialOrder (Fin d)) (s : State d D H j) : State d D H (j+1) where
  stage :=
    { M := kernelFamily s.rows, offset := 1
      hom k _ h i := by simpa only [add_comm 1 k] using h.1 i
      stable := kernel_stable _
      regular := regular_kernel m s.stage.regular s.presents
      terminates p high := kernel_base m s.presents s.independent (s.stage.terminates (p+1) (by omega)) }
  offset := rfl
  dim k := by
    change Module.finrank ℂ (kernelFamily s.rows k) = _
    rw [kernel_dimension s.presents,s.dim]; rfl

def first (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) (reg : KoszulBound I D)
    (hilb : ∀ k, hilbertValue I k = H k) : State d D H 0 where
  stage := base I D reg
  offset := rfl
  dim k := tower_dimensions m I D H hilb reg 0 k

def sequence (m : MonomialOrder (Fin d)) (a : State d D H 0) : (j : ℕ) → State d D H j
  | 0 => a
  | j+1 => (sequence m a j).next m

theorem realize {T : Type*} (m : MonomialOrder (Fin d)) (I : T → Ideal (Poly d)) (t : T)
    (reg : KoszulBound (I t) D) (hilb : ∀ k, hilbertValue (I t) k = H k) :
    ∃ F : Param D H I, F.val.1 = t := by
  let A := first m (I t) reg hilb
  let F : Raw d D H := fun j => (sequence m A j).frame
  have h (j i) : act (data F j) (data F (j+1) i) = 0 :=
    (show (sequence m A (j+1)).rows i ∈ kernelFamily (sequence m A j).rows 0 from
      (sequence m A (j+1)).mem i).2
  refine ⟨⟨(t,F),fun j => (sequence m A j).orth,?_,h⟩,rfl⟩
  intro i
  exact (show (sequence m A 0).rows i ∈ slices (I t) D 0 from (sequence m A 0).mem i).1

#print axioms choose_frame
#print axioms realize
end ADMath.ResolutionRealization
