import ADMath.RayHilbertSection

/-! Pointwise physical contraction by a syzygy differential. Evaluating
the first slot at the current unit ray commutes with every remaining
transverse slot, and has norm at most one uniformly in the scale. -/
noncomputable section
open Set Matrix MvPolynomial
open scoped ComplexConjugate InnerProductSpace ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayHorizontal
open TensorMetric ResolutionEmbedding MovingTensorNorm ProjectiveMeasure SphereMoments
open RayResolution ProjectiveCochainSections ProjectiveInvariance UnitaryResolution
open ProjectiveGluingEstimate
variable {s d t : ℕ}

def head (ell : Vector d) (u : Tensor d (t+1)) : Tensor d t :=
  assemble (fun i w => u (Fin.cons i w)) ell

theorem head_power (ell : Vector d) (unit : energy ell=1) (r : ℝ) (u : Tensor d (t+1)) :
    power (TensorMetric.transverse ell r) (head ell u) =
      head ell (power (TensorMetric.transverse ell r) u) := by
  let T := Matrix.of (TensorMetric.transverse ell r)
  have eq (i : Fin d) (w : Word d t) : power T u (Fin.cons i w) =
      ∑ l, T i l * power T (fun b => u (Fin.cons l b)) w := ResolutionTensors.power_cons T u i w
  change power T (head ell u)=head ell (power T u)
  rw [head,SyzygyMetric.power_assemble]
  funext w
  unfold head assemble
  simp only [eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [←mul_assoc,←Finset.sum_mul]
  rw [show (∑ l, ell l*T l i)=ell i from by simpa only [mul_comm] using transverse_fixes ell unit r i]

theorem head_energy (ell : Vector d) (unit : energy ell=1) (u : Tensor d (t+1)) :
    energy (head ell u)≤energy u := by
  unfold energy
  rw [sum_cons,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w _
  have a := norm_sum_le Finset.univ (fun i => ell i*u (Fin.cons i w))
  simp only [norm_mul] at a
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Finset.univ
    (fun i => ‖ell i‖) (fun i => ‖u (Fin.cons i w)‖)
  change (∑ i, ‖ell i‖ * ‖u (Fin.cons i w)‖)^2 ≤ energy ell * _ at cs
  rw [unit,one_mul] at cs
  exact ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans a)).mpr a).trans cs

theorem eval_linear (ell : Vector d) {p : Poly d} (hp : p.IsHomogeneous 1) :
    MvPolynomial.eval ell p = ∑ i, ell i * linear p i := by
  rw [←TensorDerivative.evaluate_tensor ell hp,sum_cons (D:=0)]
  simp only [TensorDerivative.monomialValue,Fin.prod_univ_one,Fin.cons_zero,Fintype.sum_unique]
  apply Finset.sum_congr rfl
  intro i _
  have e : (Fin.cons i (default : Word d 0) : Word d 1) = fun _ => i := by
    funext a; have h : a=0 := Fin.ext (by omega); rw [h,Fin.cons_zero]
  simp only [e,linear,mul_comm]

theorem assembled_head (M : Model s) (j : ℕ) (ell : Vector (s+1)) (c : Fin (M.rank (j+2)) → ℂ) :
    assemble (embed M.B j) (IntrinsicResolution.mix (fun k l => eval ell (M.B (j+1) k l)) c) =
      head ell (assemble (embed M.B (j+1)) c) := by
  funext w
  have deg (k l) : (M.B (j+1) k l).IsHomogeneous 1 := by simpa using M.resolves.degrees (j+1) k l
  simp only [assemble,IntrinsicResolution.mix,eval_linear ell (deg _ _),Finset.sum_mul,head,embed_cons,Finset.mul_sum]
  change (∑ l, ∑ k, ∑ i, ((ell i*linear (M.B (j+1) k l) i)*c k)*embed M.B j l w) =
    ∑ i, ∑ k, ∑ l, ell i*(c k*(linear (M.B (j+1) k l) i*embed M.B j l w))
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by ring))

theorem pointwise (M : Model s) (j : ℕ) (y : Base s) (c : Fin (M.rank (j+2)) → ℂ) :
    ‖physicalMap M.B j M.r y (M.rawD (j+1) y c)‖^2 ≤ ‖physicalMap M.B (j+1) M.r y c‖^2 := by
  let x := unitRep y
  let ell := WeightedDivision.coord x
  have h := WeightedDivision.coord_unit x
  simp only [physicalMap_sq]
  change tensorEnergy M.r (assemble _ (IntrinsicResolution.mix (fun k l => eval ell (M.B (j+1) k l)) c)) y ≤ _
  rw [assembled_head]
  conv => lhs; arg 3; rw [←unitRep_hopf y]
  conv => rhs; arg 3; rw [←unitRep_hopf y]
  simp only [tensorEnergy_hopf,atUnit]
  change energy (power (TensorMetric.transverse ell M.r) (head ell _)) ≤ _
  rw [head_power ell h]
  exact head_energy ell h _

theorem weighted_frame (M : Model s) (U : Unitary s) (j : ℕ) (z : ProjectiveCurvature.Z s)
    (c : Fin (M.rank (j+1)) → ℂ) :
    ‖ProjectiveCurvature.lineMetric (RayHilbertSection.Order M j) z‖ *
      ‖physicalMap M.B j M.r (point U z) (frame (M.twist (j+1)) U z c)‖^2 =
      ‖physicalMap M.B j M.r (point U z) c‖^2 := by
  rw [M.frame_scalar,RayResolution.Model.line_rep U z]
  simp only [RayHilbertSection.Order,map_smul,norm_smul,norm_pow,norm_inv,mul_pow,inv_pow]
  field_simp [repScalar_ne U z]

theorem weighted_act (M : Model s) (U : Unitary s) (j : ℕ) (hj : j≤s) (z : ProjectiveCurvature.Z s)
    (c : Fin (M.rank (j+2)) → ℂ) :
    ‖ProjectiveCurvature.lineMetric (RayHilbertSection.Order M j) z‖ *
      ‖physicalMap M.B j M.r (point U z) (RayPrecorrection.polynomialMap M U (j+1) z c)‖^2 ≤
    ‖ProjectiveCurvature.lineMetric (RayHilbertSection.Order M (j+1)) z‖ *
      ‖physicalMap M.B (j+1) M.r (point U z) c‖^2 := by
  let raw := (frame (M.twist (j+2)) U z).symm c
  have he : frame (M.twist (j+1)) U z (M.rawD (j+1) (point U z) raw) =
      RayPrecorrection.polynomialMap M U (j+1) z c :=
    congrArg (fun A : (Fin (M.rank (j+2)) → ℂ) →ₗ[ℂ] (Fin (M.rank (j+1)) → ℂ) => A c)
     (RayPrecorrection.actual_matrix M U (j+1) (by omega) z)
  rw [←he,weighted_frame]
  calc
    _ ≤ ‖physicalMap M.B (j+1) M.r (point U z) raw‖^2 := pointwise M j _ raw
    _ = _ := by rw [←weighted_frame M U (j+1) z raw]; simp only [raw,LinearEquiv.apply_symm_apply]

#print axioms weighted_act
#print axioms pointwise
#print axioms head_energy
end ADMath.RayHorizontal
