import ADMath.AffineJointCore
import ADMath.MatrixExteriorBochner

/-! The full exterior Dolbeault and formal Chern adjoint on a flat complex
base, in a common variable Hermitian metric on the coefficient fibers.
The principal symbols act only on the exterior slots. -/
noncomputable section
open Filter Set MeasureTheory Matrix
open scoped Topology ComplexConjugate
namespace ADMath.ChernJointCore
open ProjectiveCurvature ChartGreen KahlerChern MatrixBochner MatrixExteriorBochner
open ChartFormsGreen AffineMollifierCore AffineJointCore
variable {s q : ℕ}

def pack (u : Forms s q) : Section s (rank s q) :=
  fun a => u ((coding s q).symm a).1 ((coding s q).symm a).2

def unpack (u : Section s (rank s q)) : Forms s q := fun J m => u (coding s q (J,m))

theorem pack_unpack (u : Section s (rank s q)) : pack (unpack u) = u := by
  funext a; simp [pack,unpack]
theorem unpack_pack (u : Forms s q) : unpack (pack u) = u := by
  funext J m; simp [pack,unpack]

def lift (A : Fin s → Matrix (Faces s) (Faces s) ℂ) : Symbol s (rank s q) (rank s q) :=
  fun i j m =>
    let J := (coding s q).symm j
    let K := (coding s q).symm m
    if J.2=K.2 then A i J.1 K.1 else 0

def insertion (s : ℕ) := @ExteriorIncidence.wedge s
def contraction (s : ℕ) := fun i : Fin s => -((insertion s i).conjTranspose)

def connection (H : Metric s q) : Fin (rank s q) → Fin (rank s q) → Scalar s :=
  fun j m z =>
    let J := (coding s q).symm j
    let K := (coding s q).symm m
    ∑ i, contraction s i J.1 K.1 * christoffel H i J.2 K.2 z

theorem connection_regular {H : Metric s q} (hH : Regular H) (nd : Nonsingular H)
    (j k : Fin (rank s q)) : Smooth (connection H j k) :=
  ContDiff.sum (fun i _ => contDiff_const.mul (connection_smooth H hH nd i _ _))

private theorem lift_apply (A : Fin s → Matrix (Faces s) (Faces s) ℂ)
    (v : Forms s q) (i : Fin s) (J : Faces s) (m : Fin q) (z : Z s) :
    (∑ h, lift A i (coding s q (J,m)) h * pack v h z) = ∑ K, A i J K * v K m z := by
  rw [← (coding s q).sum_comp]
  simp [lift,pack,Fintype.sum_prod_type,ite_mul]

private theorem combine_apply (A : Fin s → Matrix (Faces s) (Faces s) ℂ)
    (v : Fields s q (Faces s)) (J : Faces s) (m : Fin q) (z : Z s) :
    combine A v J m z = ∑ i, ∑ K, A i J K * v i K m z := by
  simp [combine,Finset.sum_apply,Pi.smul_apply,Fintype.sum_prod_type]

theorem dbar_form (u : Forms s q) :
    differential true (lift (insertion s)) 0 (pack u) = pack (MatrixExteriorBochner.dbar u) := by
  funext j z
  obtain ⟨⟨J,m⟩,rfl⟩ := (coding s q).surjective j
  simp only [differential,zeroOrder,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  rw [show pack (MatrixExteriorBochner.dbar u) (coding s q (J,m)) z = MatrixExteriorBochner.dbar u J m z by simp [pack]]
  rw [MatrixExteriorBochner.dbar,combine_apply]
  exact Finset.sum_congr rfl (fun i _ => lift_apply _ (fun K m => wirtinger true i (u K m)) i J m z)

theorem star_form (H : Metric s q) (u : Forms s q) :
    differential false (lift (contraction s)) (connection H) (pack u) =
      pack (MatrixExteriorBochner.dbarStar H u) := by
  funext j z
  obtain ⟨⟨J,m⟩,rfl⟩ := (coding s q).surjective j
  have lead (i : Fin s) : (∑ h, lift (contraction s) i (coding s q (J,m)) h *
      wirtinger false i (pack u h) z) =
      ∑ K, contraction s i J K * wirtinger false i (u K m) z :=
    lift_apply _ (fun K m => wirtinger false i (u K m)) i J m z
  have conn : zeroOrder (connection H) (pack u) (coding s q (J,m)) z =
      ∑ i, ∑ K, contraction s i J K * ∑ l, christoffel H i m l z * u K l z := by
    unfold zeroOrder
    rw [← (coding s q).sum_comp]
    simp only [connection,pack,Equiv.symm_apply_apply,Fintype.sum_prod_type,
      Finset.sum_mul,Finset.mul_sum,mul_assoc]
    calc
      _ = ∑ K, ∑ i, ∑ l, contraction s i J K * (christoffel H i m l z * u K l z) :=
        Finset.sum_congr rfl (fun K _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  simp only [differential,lead,conn]
  simp only [pack,Equiv.symm_apply_apply,dbarStar,Pi.neg_apply]
  rw [combine_apply]
  simp [contraction,insertion,holDerivative,nabla,mul_add,Finset.sum_add_distrib,add_comm]

abbrev WeakDbar (u v : Forms s q) : Prop :=
  Weak true (lift (insertion s)) 0 (pack u) (pack v)
abbrev WeakStar (H : Metric s q) (u w : Forms s q) : Prop :=
  Weak false (lift (contraction s)) (connection H) (pack u) (pack w)

theorem compact_core {H : Metric s q} (hH : Regular H) (nd : Nonsingular H)
    {u v w : Forms s q} (hp : WeakDbar u v) (hm : WeakStar H u w)
    (hu : ∀ J m, MemLp (u J m) 2 volume) (cu : ∀ J m, HasCompactSupport (u J m))
    (hv : ∀ J m, MemLp (v J m) 2 volume) (hw : ∀ J m, MemLp (w J m) 2 volume) :
    ∃ f : ℕ → Forms s q, (∀ n J m, Smooth (f n J m) ∧ HasCompactSupport (f n J m)) ∧
      (∀ J m, Small (fun n z => f n J m z-u J m z)) ∧
      (∀ J m, Small (fun n z => MatrixExteriorBochner.dbar (f n) J m z-v J m z)) ∧
      (∀ J m, Small (fun n z => MatrixExteriorBochner.dbarStar H (f n) J m z-w J m z)) := by
  obtain ⟨f,smooth,lim,dlim,slim⟩ := joint_graph_core hp hm (fun _ _ => continuous_const)
    (fun j m => (connection_regular hH nd j m).continuous) (fun h => hu _ _) (fun h => cu _ _)
    (fun h => hv _ _) (fun h => hw _ _)
  refine ⟨fun n => unpack (f n),fun n J m => smooth n (coding s q (J,m)),?_,?_,?_⟩
  · intro J m; simpa [unpack,pack] using lim (coding s q (J,m))
  · intro J m
    have e (n) := dbar_form (unpack (f n))
    simp only [pack_unpack] at e
    simpa only [e,pack,Equiv.symm_apply_apply] using dlim (coding s q (J,m))
  · intro J m
    have e (n) := star_form H (unpack (f n))
    simp only [pack_unpack] at e
    simpa only [e,pack,Equiv.symm_apply_apply] using slim (coding s q (J,m))

#print axioms compact_core
end ADMath.ChernJointCore
