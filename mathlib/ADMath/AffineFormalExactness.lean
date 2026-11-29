import ADMath.AffineFormalCompletion
import ADMath.AffineChart
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Flat base change from affine polynomial matrices to their actions on
actual tuples of formal power series. -/
noncomputable section
namespace ADMath.AffineJets
open ResolutionStep AffineChart ResolutionFamily
open scoped TensorProduct
variable {s r c e : ℕ}

private def matrix (M : Type*) [AddCommGroup M] [Module (Poly s) M]
    (B : Fin c → Rows s r) : (Fin c → M) →ₗ[Poly s] (Fin r → M) where
  toFun x i := ∑ j, B j i • x j
  map_add' x y := by
    funext i
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' p x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm _ _ _

/-- Formal action in the column convention of the projective resolution. -/
def seriesAct (B : Fin c → Rows s r) (x : Fin c → FormalInitial.Series s) :
    Fin r → FormalInitial.Series s := FormalInitial.action (fun i j => B j i) x

private theorem eval_matrix_poly (B : Fin c → Rows s r) (x : Rows s c) :
    matrix (Poly s) B x = act B x := rfl

private theorem eval_matrix_series (B : Fin c → Rows s r) (x : Fin c → FormalInitial.Series s) :
    matrix (FormalInitial.Series s) B x = seriesAct B x := by
  funext i
  change (∑ j, B j i • x j) = ∑ j, (B j i : FormalInitial.Series s) * x j
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply']
  rfl

private abbrev coord (s r : ℕ) := TensorProduct.piScalarRight (Poly s) (Poly s)
  (FormalInitial.Series s) (Fin r)

private theorem commute (B : Fin c → Rows s r) :
    (matrix (FormalInitial.Series s) B).comp (coord s c).toLinearMap =
      (coord s r).toLinearMap.comp ((matrix (Poly s) B).lTensor (FormalInitial.Series s)) := by
  apply TensorProduct.ext'
  intro f x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, LinearMap.lTensor_tmul]
  funext i
  change ∑ j, B j i • (x j • f) = (∑ j, B j i * x j) • f
  simp [Finset.sum_smul, mul_smul]

/-- Every syzygy between affine polynomial matrices remains exact on actual
formal series vectors, including rectangular and rank-zero cases. -/
theorem exact_series {B : Fin c → Rows s r} {C : Fin e → Rows s c}
    (h : Function.Exact (act C) (act B)) :
    Function.Exact (seriesAct C) (seriesAct B) := by
  letI := flat_series s
  have ht := Module.Flat.lTensor_exact (FormalInitial.Series s)
    (f := matrix (Poly s) C) (g := matrix (Poly s) B) h
  have h' := (LinearMap.exact_iff_of_surjective_of_bijective_of_injective
    _ _ (matrix (FormalInitial.Series s) C) (matrix (FormalInitial.Series s) B)
    (coord s e).toLinearMap (coord s c).toLinearMap (coord s r).toLinearMap
    (commute C) (commute B) (coord s e).surjective (coord s c).bijective
    (coord s r).injective).mp ht
  simpa only [Function.Exact, eval_matrix_series] using h'

theorem injective_series {B : Fin c → Rows s r} (h : Function.Injective (act B)) :
    Function.Injective (seriesAct B) := by
  letI := flat_series s
  have ht := Module.Flat.lTensor_preserves_injective_linearMap (M := FormalInitial.Series s)
    (matrix (Poly s) B) h
  intro x y eqn
  obtain ⟨a, rfl⟩ := (coord s c).surjective x
  obtain ⟨b, rfl⟩ := (coord s c).surjective y
  apply congrArg (coord s c)
  apply ht
  apply (coord s r).injective
  have commute' (u) := DFunLike.congr_fun (commute B) u
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, eval_matrix_series] using
    (commute' a).symm.trans ((show matrix (FormalInitial.Series s) B (coord s c a) =
        matrix (FormalInitial.Series s) B (coord s c b) by simpa only [eval_matrix_series] using eqn).trans (commute' b))

theorem exact_chart_polynomials {I : Ideal (Poly (s+1))} {D : ℕ} {n : ℕ → ℕ}
    {B : (j : ℕ) → Fin (n (j+1)) → Rows (s+1) (n j)} (h : Resolves I D n B)
    (j : ℕ) (hj : j < s+1) : Function.Exact (act (mat (B (j+1)))) (act (mat (B j))) := by
  intro x
  refine ⟨(resolution_chart h).1 j hj x, ?_⟩
  rintro ⟨y,rfl⟩
  let z := fun i => lift (y i)
  have hz : vec z = y := funext fun i => restrict_lift _
  rw [← hz, ← vec_act, ← vec_act, h.comp_zero]
  exact funext fun i => map_zero _

/-- The given homogeneous resolution is exact as a complex of formal power
series on the affine chart, and the top map remains injective. -/
theorem resolution_formal_chart {I : Ideal (Poly (s+1))} {D : ℕ} {n : ℕ → ℕ}
    {B : (j : ℕ) → Fin (n (j+1)) → Rows (s+1) (n j)} (h : Resolves I D n B) :
    (∀ j < s+1, Function.Exact (seriesAct (mat (B (j+1)))) (seriesAct (mat (B j)))) ∧
      Function.Injective (seriesAct (mat (B (s+1)))) :=
  ⟨fun j hj => exact_series (exact_chart_polynomials h j hj), injective_series (resolution_chart h).2⟩

/-- Substitute the local affine coordinates `X_i+z_i` at a chart point. -/
def translate (z : Fin s → ℂ) : Poly s →ₐ[ℂ] Poly s :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (z i))

private theorem translate_cancel (z : Fin s → ℂ) (p : Poly s) :
    translate (-z) (translate z p) = p := by
  have h : (translate (-z)).comp (translate z) = AlgHom.id ℂ (Poly s) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [translate, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  exact DFunLike.congr_fun h p

def translation (z : Fin s → ℂ) : Poly s ≃+* Poly s where
  toFun := translate z
  invFun := translate (-z)
  map_mul' := map_mul _
  map_add' := map_add _
  left_inv := translate_cancel z
  right_inv := by simpa only [neg_neg] using translate_cancel (-z)

def transform (τ : Poly s ≃+* Poly s) (B : Fin c → Rows s r) : Fin c → Rows s r :=
  fun j i => τ (B j i)

private def rowsEquiv (τ : Poly s ≃+* Poly s) (c : ℕ) : Rows s c ≃ Rows s c :=
  Equiv.piCongrRight fun _ => τ.toEquiv

private theorem rows_act (τ : Poly s ≃+* Poly s) (B : Fin c → Rows s r) (x : Rows s c) :
    rowsEquiv τ r (act B x) = act (transform τ B) (rowsEquiv τ c x) := by
  funext i
  change τ (∑ j, B j i * x j) = ∑ j, τ (B j i) * τ (x j)
  simp

private theorem transform_exact (τ : Poly s ≃+* Poly s) {B : Fin c → Rows s r} {C : Fin e → Rows s c}
    (h : Function.Exact (act C) (act B)) :
    Function.Exact (act (transform τ C)) (act (transform τ B)) := by
  intro x
  obtain ⟨x,rfl⟩ := (rowsEquiv τ c).surjective x
  have zeroEq : rowsEquiv τ r 0 = 0 := funext fun _ => map_zero τ
  rw [← rows_act, ← zeroEq, Equiv.apply_eq_iff_eq, h]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨rowsEquiv τ e y, (rows_act τ C y).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨y,rfl⟩ := (rowsEquiv τ e).surjective y
    exact ⟨y, (rowsEquiv τ c).injective ((rows_act τ C y).trans hy)⟩

private theorem transform_injective (τ : Poly s ≃+* Poly s) {B : Fin c → Rows s r}
    (h : Function.Injective (act B)) : Function.Injective (act (transform τ B)) := by
  intro x y eqn
  obtain ⟨x,rfl⟩ := (rowsEquiv τ c).surjective x
  obtain ⟨y,rfl⟩ := (rowsEquiv τ c).surjective y
  apply congrArg (rowsEquiv τ c)
  apply h
  apply (rowsEquiv τ r).injective
  simpa only [rows_act] using eqn

/-- The same resolution remains formally exact after expansion at any point
of the affine chart. -/
theorem resolution_formal_at (z : Fin s → ℂ) {I : Ideal (Poly (s+1))} {D : ℕ} {n : ℕ → ℕ}
    {B : (j : ℕ) → Fin (n (j+1)) → Rows (s+1) (n j)} (h : Resolves I D n B) :
    (∀ j < s+1, Function.Exact
      (seriesAct (transform (translation z) (mat (B (j+1)))))
      (seriesAct (transform (translation z) (mat (B j))))) ∧
      Function.Injective (seriesAct (transform (translation z) (mat (B (s+1))))) :=
  ⟨fun j hj => exact_series (transform_exact _ (exact_chart_polynomials h j hj)),
    injective_series (transform_injective _ (resolution_chart h).2)⟩

#print axioms resolution_formal_at
#print axioms resolution_formal_chart
#print axioms exact_series
#print axioms injective_series
end ADMath.AffineJets
