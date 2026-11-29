import ADMath.MovingFrame

/-! The successive linear syzygy spaces of the actual compact resolution,
embedded into full tensor powers by iterating their polynomial columns.
The DA orthonormal frames induce an isometric embedding at every stage. -/
noncomputable section
open MvPolynomial
open scoped InnerProductSpace ComplexConjugate ADMath.CompletedQuotient
namespace ADMath.ResolutionEmbedding
open TensorMetric ResolutionFamily ResolutionStep MovingTensorNorm
variable {d s D : ℕ} {H : ℕ → ℕ}
abbrev Matrices (d D : ℕ) (H : ℕ → ℕ) := ResolutionFrames.Matrices d D H

def linear (p : Poly d) (i : Fin d) := TensorDerivative.tensor 1 p (fun _ => i)

/-- Column of the j-th syzygy space in the full tensor basis. -/
def embed (B : Matrices d D H) : (j : ℕ) → Fin (sizes d D H (j+1)) → Tensor d (D+j)
  | 0,k => TensorDerivative.tensor D (B 0 k (0:Fin 1))
  | j+1,k => fun w => ∑ l, linear (B (j+1) k l) (w 0) * embed B j l (fun i => w i.succ)

def assemble {m : ℕ} (F : Fin m → Tensor d D) (c : Fin m → ℂ) : Tensor d D :=
  fun w => ∑ l, c l * F l w

theorem tensor_combination {m : ℕ} (f : Fin m → Poly d) (c : Fin m → ℂ) :
    TensorDerivative.tensor D (MovingFrame.combination f c) =
      assemble (fun i => TensorDerivative.tensor D (f i)) c := by
  funext w
  simp [MovingFrame.combination,ResolutionTensors.tensor_sum,ResolutionTensors.tensor_scalar,assemble]

theorem embed_cons (B : Matrices d D H) (j k i w) :
    embed B (j+1) k (Fin.cons i w) = ∑ l, linear (B (j+1) k l) i * embed B j l w := by
  simp only [embed,Fin.cons_zero,Fin.cons_succ]

theorem assemble_cons (B : Matrices d D H) (j) (c : Fin (sizes d D H (j+2)) → ℂ) (i w) :
    assemble (embed B (j+1)) c (Fin.cons i w) =
      assemble (embed B j) (fun l => linear (MovingFrame.combination (fun k => B (j+1) k l) c) i) w := by
  simp only [assemble,embed_cons,Finset.mul_sum,linear,tensor_combination]
  rw [Finset.sum_comm]
  simp only [assemble,Finset.sum_mul,mul_assoc]

theorem linear_energy (p : Poly d) :
    energy (linear p) = energy (TensorDerivative.tensor 1 p) := by
  unfold energy
  rw [sum_cons (D := 0)]
  simp only [Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro i _
  have eqn : Fin.cons i (default : Word d 0) = fun _ : Fin 1 => i := by
    funext j
    have h : j = 0 := Fin.ext (by omega)
    subst j
    rfl
  rw [eqn]
  rfl

theorem compact_isometry (p : ResolutionParameter.Param d D H) (j : ℕ)
    (c : Fin (sizes d D H (j+1)) → ℂ) :
    energy (assemble (embed (ResolutionParameter.matrices p) j) c) = energy c := by
  let B := ResolutionParameter.matrices p
  induction j with
  | zero =>
    change energy (assemble (fun i => TensorDerivative.tensor D (B 0 i (0 : Fin 1))) c) = _
    rw [←tensor_combination]
    have h := MovingFrame.rows_energy p 0 c
    change (∑ x : Fin 1, energy (TensorDerivative.tensor D (MovingFrame.combination (fun i => B 0 i x) c))) = _ at h
    simpa using h
  | succ j ih =>
    let q := fun l => MovingFrame.combination (fun k => B (j+1) k l) c
    calc
      _ = ∑ i : Fin d, energy (assemble (embed B j) (fun l => linear (q l) i)) := by
        unfold energy
        exact (sum_cons (fun w : Word d ((D+j)+1) => ‖assemble (embed B (j+1)) c w‖^2)).trans (by
          simp only [assemble_cons,B,q])
      _ = ∑ i : Fin d, ∑ l, ‖linear (q l) i‖^2 := by
        exact Finset.sum_congr rfl (fun i _ => ih _)
      _ = ∑ l, energy (TensorDerivative.tensor 1 (q l)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun l _ => linear_energy (q l))
      _ = _ := MovingFrame.rows_energy p (j+1) c

#print axioms compact_isometry
end ADMath.ResolutionEmbedding
