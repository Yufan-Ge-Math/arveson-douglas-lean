import ADMath.ResolutionFrames
import ADMath.CompactFrames
import ADMath.CompletedQuotient

/-! Compact orthonormal frames for high truncation resolutions. Every
point of the parameter space satisfies polynomial incidence equalities. -/
noncomputable section
open MvPolynomial Set Metric
open scoped ADMath.CompletedQuotient InnerProductSpace
namespace ADMath.ResolutionCompact
open IdealLimits InitialIdeals FilteredKoszul ResolutionStep ResolutionStages ResolutionFamily ResolutionFrames
variable {d D r n : ℕ} {H : ℕ → ℕ}

abbrev Space (d r n : ℕ) := PiLp 2 (fun _ : Fin r => degreeSpace d n)
abbrev deg (D j : ℕ) := if j=0 then D else 1
abbrev E (d D : ℕ) (H : ℕ → ℕ) (j : ℕ) := Space d (sizes d D H j) (deg D j)
abbrev Raw (d D : ℕ) (H : ℕ → ℕ) :=
  CompactFrames.Family (E d D H) (fun j => sizes d D H (j+1))

def toRows : Space d r n →ₗ[ℂ] Rows d r where
  toFun x i := (x i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toRows_injective : Function.Injective (@toRows d r n) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

def data (F : Raw d D H) : Matrices d D H := fun j i => toRows (CompactFrames.col F j i)

theorem data_degree (F : Raw d D H) (j i l) : (data F j i l).IsHomogeneous (deg D j) :=
  ((CompactFrames.col F j i) l).property

theorem data_independent (F : Raw d D H) (j : ℕ)
    (h : Orthonormal ℂ (CompactFrames.col F j)) : LinearIndependent ℂ (data F j) :=
  h.linearIndependent.map' toRows (LinearMap.ker_eq_bot.mpr toRows_injective)

def coefficientMap (a : Exponent d) (l : Fin r) : Space d r n →ₗ[ℂ] ℂ where
  toFun x := coeff a (toRows x l)
  map_add' _ _ := coeff_add ..
  map_smul' _ _ := coeff_smul ..

def evalMap (z : Fin d → ℂ) (l : Fin r) : Space d r n →ₗ[ℂ] ℂ where
  toFun x := eval z (toRows x l)
  map_add' _ _ := map_add _ _ _
  map_smul' a x := by change eval z (a • toRows x l) = a * _; simp [smul_eq_C_mul]

theorem continuous_data_coeff (j i l a) : Continuous (fun F : Raw d D H => coeff a (data F j i l)) :=
  ((coefficientMap a l).continuous_of_finiteDimensional).comp
    (CompactFrames.continuous_col (E := E d D H) (r := fun j => sizes d D H (j+1)) j i)

theorem continuous_data_eval (j i l z) : Continuous (fun F : Raw d D H => eval z (data F j i l)) :=
  ((evalMap z l).continuous_of_finiteDimensional).comp
    (CompactFrames.continuous_col (E := E d D H) (r := fun j => sizes d D H (j+1)) j i)

theorem compactRaw : CompactSpace (Raw d D H) := by
  letI (j : ℕ) : ProperSpace (E d D H j) := FiniteDimensional.proper ℂ _
  letI (j : ℕ) : CompactSpace (closedBall (0:E d D H j) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  infer_instance

private theorem closed_all {T ι : Type*} [TopologicalSpace T] {P : T → ι → Prop}
    (h : ∀ i, IsClosed {t : T | P t i}) : IsClosed {t : T | ∀ i, P t i} := by
  rw [setOf_forall]; exact isClosed_iInter h

theorem closed_composition (j : ℕ) (i : Fin (sizes d D H (j+2))) :
    IsClosed {F : Raw d D H | act (data F j) (data F (j+1) i) = 0} := by
  have eq : {F : Raw d D H | act (data F j) (data F (j+1) i) = 0} =
      {F | ∀ l z, (∑ k, eval z (data F j k l) * eval z (data F (j+1) i k)) = 0} := by
    ext F
    constructor
    · intro h l z
      simpa only [act,map_sum,map_mul,map_zero,Pi.zero_apply] using congrArg (eval z) (congrFun h l)
    · intro h
      funext l
      have hh : (act (data F j) (data F (j+1) i) l).IsHomogeneous (deg D j + deg D (j+1)) :=
        (degreeSpace d _).sum_mem fun k _ => (data_degree F j k l).mul (data_degree F (j+1) i k)
      apply hh.eq_zero_of_forall_eval_eq_zero
      intro z
      simpa only [act,map_sum,map_mul,map_zero,Pi.zero_apply] using h l z
  rw [eq]
  exact closed_all fun l => closed_all fun z => isClosed_eq
    (continuous_finset_sum _ fun k _ => (continuous_data_eval j k l z).mul (continuous_data_eval (j+1) i k z))
    continuous_const

variable {T : Type*} [TopologicalSpace T]

def Admissible (I : T → Ideal (Poly d)) (p : T × Raw d D H) : Prop :=
  (∀ j, Orthonormal ℂ (CompactFrames.col p.2 j)) ∧
  (∀ i, data p.2 0 i (0:Fin 1) ∈ I p.1) ∧
  ∀ j i, act (data p.2 j) (data p.2 (j+1) i) = 0

abbrev Param (D : ℕ) (H : ℕ → ℕ) (I : T → Ideal (Poly d)) :=
  {p : T × Raw d D H // Admissible I p}

theorem closed_admissible (I : T → Ideal (Poly d))
    (bottomClosed : IsClosed {p : T × degreeSpace d D | p.2.val ∈ I p.1}) :
    IsClosed {p : T × Raw d D H | Admissible I p} := by
  refine IsClosed.inter (closed_all (fun j => (CompactFrames.isClosed_orth j).preimage continuous_snd))
    (IsClosed.inter (closed_all (fun i => ?_)) (closed_all (fun j => closed_all (fun i =>
      (closed_composition j i).preimage continuous_snd))))
  let pr : Space d 1 D →ₗ[ℂ] degreeSpace d D :=
    { toFun := fun w => w (0:Fin 1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact bottomClosed.preimage (continuous_fst.prodMk (pr.continuous_of_finiteDimensional.comp
    ((CompactFrames.continuous_col (E := E d D H) (r := fun j => sizes d D H (j+1)) 0 i).comp continuous_snd)))

theorem compact_param [CompactSpace T] (I : T → Ideal (Poly d))
    (bottomClosed : IsClosed {p : T × degreeSpace d D | p.2.val ∈ I p.1}) :
    CompactSpace (Param D H I) := by
  letI : CompactSpace (Raw d D H) := compactRaw
  exact isCompact_iff_compactSpace.mp (closed_admissible I bottomClosed).isCompact

omit [TopologicalSpace T] in
theorem parameter_resolves (m : MonomialOrder (Fin d)) (I : T → Ideal (Poly d))
    (gr : ∀ t, GradedIdeal (I t)) (hilb : ∀ t n, hilbertValue (I t) n = H n)
    (reg : ∀ t, KoszulBound (I t) D) (p : Param D H I) :
    Resolves (I p.val.1) D (sizes d D H) (data p.val.2) :=
  resolves_of_frames m _ D H (gr _) (hilb _) (reg _) _
    ⟨p.property.2.1,data_degree _,fun j => data_independent _ j (p.property.1 j),p.property.2.2⟩

#print axioms continuous_data_coeff
#print axioms compact_param
#print axioms parameter_resolves
end ADMath.ResolutionCompact
