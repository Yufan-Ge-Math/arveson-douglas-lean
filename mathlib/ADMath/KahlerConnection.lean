import ADMath.KahlerIdentities
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! Symbolic covariant derivatives on the tensor product of the ordered
exterior algebra and a space of smooth coefficient sections. The connection
operators need not commute. Their mixed commutator is computed explicitly. -/
noncomputable section
open scoped TensorProduct
namespace ADMath.KahlerConnection
open KoszulStrands KahlerIdentities

private theorem insert_zero {d : ℕ} (j : Fin d) (u : Face d) :
    insertExterior j (fun _ => (0:ℂ)) u = 0 := by
  simpa using insert_mul j (0:ℂ) (fun _ => (0:ℂ)) u

private theorem insert_anti {d : ℕ} (i j : Fin d) (f : Exterior d) (u : Face d) :
    insertExterior i (insertExterior j f) u = - insertExterior j (insertExterior i f) u := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rcases u with ⟨b,u⟩
    cases b <;> refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [insertExterior,Fin.cases_zero,Fin.cases_succ,insert_neg,insert_zero,neg_neg,neg_zero] <;>
      apply ih

theorem wedge_anticommute {d : ℕ} (i j : Fin d) : wedge i * wedge j = -(wedge j*wedge i) := by
  ext f u
  exact insert_anti i j f u

variable {E M : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup M] [Module ℂ M]
abbrev tens := TensorProduct.mapBilinear ℂ E M E M

private theorem tens_neg_left (x : Module.End ℂ E) (y : Module.End ℂ M) :
    tens (-x) y = -tens x y := map_neg (tens.flip y) x

private theorem tens_mul (a b : Module.End ℂ E) (c d : Module.End ℂ M) :
    tens a c * tens b d = tens (a*b) (c*d) := (TensorProduct.map_comp a b c d).symm

private theorem tens_comm (a b : Module.End ℂ E) (c : Module.End ℂ M) :
    comm (tens a (1:Module.End ℂ M)) (tens b c) = tens (comm a b) c := by
  simp only [KahlerIdentities.comm,tens_mul,one_mul,mul_one,map_sub,LinearMap.sub_apply]

private theorem tens_comm_symm (a b : Module.End ℂ E) (c : Module.End ℂ M) :
    comm (tens a c) (tens b (1:Module.End ℂ M)) = tens (comm a b) c := by
  simp only [KahlerIdentities.comm,tens_mul,one_mul,mul_one,map_sub,LinearMap.sub_apply]

variable {s : ℕ}
abbrev Field (s : ℕ) (M : Type*) [AddCommGroup M] [Module ℂ M] := Exterior (s+s) ⊗[ℂ] M

def first (d : Fin s → Module.End ℂ M) : Module.End ℂ (Field s M) :=
  ∑ i, tens (wedge (hol i)) (d i)

def second (b : Fin s → Module.End ℂ M) : Module.End ℂ (Field s M) :=
  ∑ j, tens (wedge (antihol j)) (b j)

def firstStar (b : Fin s → Module.End ℂ M) : Module.End ℂ (Field s M) :=
  -∑ i, tens (interior (hol i)) (b i)

def secondStar (d : Fin s → Module.End ℂ M) : Module.End ℂ (Field s M) :=
  -∑ i, tens (interior (antihol i)) (d i)

def traceOp (s : ℕ) (M : Type*) [AddCommGroup M] [Module ℂ M] : Module.End ℂ (Field s M) :=
  tens (lambda s) 1

theorem firstStar_kahler (b : Fin s → Module.End ℂ M) :
    firstStar b = comm (traceOp s M) (second b) := by
  unfold second traceOp firstStar
  rw [comm_sum_right]
  simp only [tens_comm,lambda_wedge_antihol,tens_neg_left]
  exact (Finset.sum_neg_distrib (s := Finset.univ)
    (f := fun i : Fin s => tens (interior (hol i)) (b i))).symm

theorem secondStar_kahler (d : Fin s → Module.End ℂ M) :
    secondStar d = -comm (traceOp s M) (first d) := by
  unfold first traceOp secondStar
  rw [comm_sum_right]
  simp only [tens_comm,lambda_wedge_hol]

theorem mixed_curvature (d b : Fin s → Module.End ℂ M) :
    anti (first d) (second b) = ∑ i, ∑ j,
      tens (wedge (hol i)*wedge (antihol j)) (comm (d i) (b j)) := by
  unfold anti first second
  simp only [Finset.mul_sum,Finset.sum_mul,tens_mul]
  conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [wedge_anticommute (antihol j) (hol i)]
  rw [tens_neg_left]
  let U := tens (M := M) (wedge (hol i)*wedge (antihol j))
  exact (sub_eq_add_neg (U (d i*b j)) (U (b j*d i))).symm.trans (map_sub U _ _).symm

/-- The curvature term in the normal-frame BKN identity in every bidegree,
with arbitrary coefficient operators. -/
theorem curvature_action (d b : Fin s → Module.End ℂ M) :
    comm (anti (first d) (second b)) (traceOp s M) = ∑ i, ∑ j,
      tens (wedge (antihol j)*interior (antihol i)-interior (hol j)*wedge (hol i))
        (comm (d i) (b j)) := by
  rw [mixed_curvature]
  simp only [comm_sum_left,traceOp,tens_comm_symm,curvature_basis]

#print axioms wedge_anticommute
#print axioms firstStar_kahler
#print axioms secondStar_kahler
#print axioms mixed_curvature
#print axioms curvature_action
/-- The normal-coordinate Laplacian identity, with explicit curvature
computed from the commutator of the coefficient-direction operators. -/
theorem normal_frame_laplacian (d b : Fin s → Module.End ℂ M) :
    anti (second b) (secondStar d) = anti (first d) (firstStar b) +
      ∑ i, ∑ j,
        tens (wedge (antihol j)*interior (antihol i)-interior (hol j)*wedge (hol i))
          (comm (d i) (b j)) := by
  rw [← curvature_action]
  exact laplacian_identity _ _ _ _ _ (firstStar_kahler b) (secondStar_kahler d)

/-- On a top holomorphic exterior factor, exactly the antiholomorphic
creation-after-contraction term survives in every mixed coefficient. -/
theorem curvature_top_tensor (d b : Fin s → Module.End ℂ M) (x : Exterior (s+s))
    (top : ∀ i : Fin s, wedge (hol i) x = 0) (v : M) :
    (comm (anti (first d) (second b)) (traceOp s M)) (x ⊗ₜ[ℂ] v) =
      ∑ i, ∑ j, wedge (antihol j) (interior (antihol i) x) ⊗ₜ[ℂ] (comm (d i) (b j) v) := by
  rw [curvature_action]
  simp only [LinearMap.sum_apply,TensorProduct.mapBilinear_apply,TensorProduct.map_tmul,
    LinearMap.sub_apply,Module.End.mul_apply,top,map_zero,sub_zero,tens]

#print axioms normal_frame_laplacian
#print axioms curvature_top_tensor
end ADMath.KahlerConnection
