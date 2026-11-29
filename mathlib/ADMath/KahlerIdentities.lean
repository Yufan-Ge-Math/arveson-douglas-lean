import ADMath.KoszulStrands
import ADMath.FormCurvature
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The algebraic Kähler commutators on the ordered exterior algebra in a
unitary coframe. Λ₀ is the phase-free contraction; the Hermitian adjoint of
wedging by i Σ dzⱼ∧dżⱼ is −iΛ₀. -/
noncomputable section
open scoped BigOperators InnerProductSpace
namespace ADMath.KahlerIdentities
open KoszulStrands

def comm {R : Type*} [Ring R] (a b : R) := a*b-b*a
def anti {R : Type*} [Ring R] (a b : R) := a*b+b*a

private theorem same_anti {R : Type*} [Ring R] (a b : R) : anti a b=anti b a := add_comm _ _

private theorem comm_pair {R : Type*} [Ring R] (a b c : R) :
    comm (a*b) c = a*(anti b c) - (anti a c)*b := by
  unfold comm anti
  noncomm_ring

private theorem comm_product {R : Type*} [Ring R] (a b c : R) :
    comm a (b*c) = comm a b * c + b * comm a c := by unfold comm; noncomm_ring

private theorem neg_expand {R : Type*} [Ring R] (a b c u : R) :
    -(a*b+c*(-u)) = c*u-a*b := by noncomm_ring

theorem comm_sum_right {d : ℕ} {R : Type*} [Ring R] (a : R) (b : Fin d → R) :
    comm a (∑ j,b j) = ∑ j, comm a (b j) := by simp [comm,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]

theorem comm_sum_left {d : ℕ} {R : Type*} [Ring R] (a : Fin d → R) (b : R) :
    comm (∑ j,a j) b = ∑ j, comm (a j) b := by simp [comm,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]

variable {d s : ℕ}
abbrev Exterior (d : ℕ) := Face d → ℂ
abbrev Operator (d : ℕ) := Module.End ℂ (Exterior d)

def wedge (i : Fin d) : Operator d where
  toFun := insertExterior i
  map_add' f g := by funext a; exact insert_add i f g a
  map_smul' c f := by funext a; exact insert_mul i c f a

def interior (i : Fin d) : Operator d where
  toFun := differential (fun j => if j=i then 1 else 0)
  map_add' f g := by funext a; exact differential_add _ f g a
  map_smul' c f := by funext a; exact differential_mul _ c f a

theorem interior_wedge (i j : Fin d) :
    anti (interior i) (wedge j) = if i=j then 1 else 0 := by
  ext x a
  change differential _ (insertExterior j x) a + insertExterior j (differential _ x) a = _
  rw [contraction_identity]
  by_cases h : i=j
  · subst j; simp
  · simp [h,Ne.symm h]

abbrev hol (i : Fin s) := i.castAdd s
abbrev antihol (i : Fin s) := Fin.natAdd s i

private theorem disjoint_indices (i j : Fin s) : hol i ≠ antihol j := by
  intro h
  have E := congrArg Fin.val h
  change i.val = s+j.val at E
  omega

def lambda (s : ℕ) : Operator (s+s) := ∑ k : Fin s, interior (antihol k) * interior (hol k)

theorem lambda_wedge_hol (i : Fin s) :
    comm (lambda s) (wedge (hol i)) = interior (antihol i) := by
  unfold lambda
  rw [comm_sum_left]
  simp_rw [comm_pair,interior_wedge]
  rw [Finset.sum_eq_single i]
  · simp only [if_pos rfl,if_neg (disjoint_indices i i).symm,if_true,mul_one,zero_mul,sub_zero]
  · intro k _ hk
    have hn : hol k ≠ hol i := fun e => hk (Fin.castAdd_inj.mp e)
    simp only [if_neg hn,if_neg (disjoint_indices i k).symm,mul_zero,zero_mul,sub_zero]
  · simp

theorem lambda_wedge_antihol (j : Fin s) :
    comm (lambda s) (wedge (antihol j)) = -interior (hol j) := by
  unfold lambda
  rw [comm_sum_left]
  simp_rw [comm_pair,interior_wedge]
  rw [Finset.sum_eq_single j]
  · simp only [if_pos rfl,if_neg (disjoint_indices j j),if_true,mul_zero,one_mul,zero_sub]
  · intro k _ hk
    have hn : antihol k ≠ antihol j := fun e => hk ((Fin.natAdd_inj s).mp e)
    simp only [if_neg hn,if_neg (disjoint_indices k j),mul_zero,zero_mul,sub_zero]
  · simp

/-- The curvature commutator in a unitary coframe, including both the
holomorphic and antiholomorphic contributions. -/
theorem curvature_basis (i j : Fin s) :
    comm (wedge (hol i)*wedge (antihol j)) (lambda s) =
      wedge (antihol j)*interior (antihol i) - interior (hol j)*wedge (hol i) := by
  let H := wedge (hol i)
  let B := wedge (antihol j)
  have h₁ := lambda_wedge_hol i
  have h₂ := lambda_wedge_antihol j
  have eq : comm (H*B) (lambda s) = -(comm (lambda s) H*B + H*comm (lambda s) B) := by
    rw [← comm_product]; unfold comm; noncomm_ring
  change comm (H*B) (lambda s) = _
  rw [eq,show comm (lambda s) H = _ from h₁,show comm (lambda s) B = _ from h₂]
  have c1 := interior_wedge (hol j) (hol i)
  have c2 := interior_wedge (antihol i) (antihol j)
  simp only [hol,antihol,Fin.castAdd_inj,Fin.natAdd_inj] at c1 c2
  have ec : anti (interior (hol j)) (wedge (hol i)) = anti (interior (antihol i)) (wedge (antihol j)) := by
    rw [c1,c2]; by_cases h : i=j <;> simp [h,eq_comm]
  change interior (hol j) * H + H * interior (hol j) =
    interior (antihol i)*B+B*interior (antihol i) at ec
  change -(interior (antihol i)*B+H*(-interior (hol j))) = B*interior (antihol i)-interior (hol j)*H
  calc
    _ = H*interior (hol j)-interior (antihol i)*B := neg_expand .. 
    _ = _ := sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using ec)

/-- The positive-degree Bochner--Kodaira--Nakano identity in the algebra
of total test-form operators. Phases have been absorbed into Λ₀. -/
theorem laplacian_identity {R : Type*} [Ring R] (P Q L Pstar Qstar : R)
    (hP : Pstar = comm L Q) (hQ : Qstar = -comm L P) :
    anti Q Qstar = anti P Pstar + comm (anti P Q) L := by
  rw [hP,hQ]
  unfold anti comm
  noncomm_ring

#print axioms interior_wedge
#print axioms lambda_wedge_hol
#print axioms lambda_wedge_antihol
#print axioms curvature_basis
#print axioms laplacian_identity
theorem curvature_basis_top (i j : Fin s) (x : Exterior (s+s))
    (top : wedge (hol i) x = 0) :
    (comm (wedge (hol i)*wedge (antihol j)) (lambda s)) x =
      wedge (antihol j) (interior (antihol i) x) := by
  simp only [curvature_basis,LinearMap.sub_apply,Module.End.mul_apply,top,map_zero,sub_zero]

section Green
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
local notation "⟪" x ", " y "⟫" => inner (𝕜 := ℂ) x y

/-- Integration by parts on a common test space. Its inner product can be
the integral L² pairing; completeness is not needed. -/
def Green (T S : Module.End ℂ V) : Prop := ∀ x y, ⟪T x,y⟫ = ⟪x,S y⟫

theorem green_energy {T S : Module.End ℂ V} (adj : Green T S) (x : V) :
    (⟪(anti T S) x,x⟫).re = ‖T x‖^2+‖S x‖^2 := by
  change (⟪T (S x) + S (T x),x⟫).re = _
  rw [inner_add_left, Complex.add_re,adj]
  have hh := congrArg Complex.re (adj x (T x))
  have hs : (⟪S (T x),x⟫).re = (⟪x,S (T x)⟫).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [hs,← hh]
  have self (y : V) : (⟪y,y⟫).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
  rw [self,self,add_comm]

theorem bkn_energy {P Q L Pstar Qstar : Module.End ℂ V}
    (hP : Pstar = comm L Q) (hQ : Qstar = -comm L P)
    (gP : Green P Pstar) (gQ : Green Q Qstar) (x : V) :
    ‖Q x‖^2 + ‖Qstar x‖^2 = ‖P x‖^2+‖Pstar x‖^2 + (⟪comm (anti P Q) L x,x⟫).re := by
  rw [← green_energy gQ,← green_energy gP,laplacian_identity P Q L Pstar Qstar hP hQ]
  simp only [LinearMap.add_apply,inner_add_left, Complex.add_re]

theorem bkn_inequality {P Q L Pstar Qstar : Module.End ℂ V}
    (hP : Pstar = comm L Q) (hQ : Qstar = -comm L P)
    (gP : Green P Pstar) (gQ : Green Q Qstar) (x : V) :
    (⟪comm (anti P Q) L x,x⟫).re ≤ ‖Q x‖^2+‖Qstar x‖^2 := by
  rw [bkn_energy hP hQ gP gQ]
  linarith [sq_nonneg ‖P x‖,sq_nonneg ‖Pstar x‖]
end Green

#print axioms curvature_basis_top
#print axioms bkn_energy
#print axioms bkn_inequality
end ADMath.KahlerIdentities
