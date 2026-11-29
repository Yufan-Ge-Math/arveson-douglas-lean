import ADMath.ProjectiveAtlas

/-! Transition factors of O(k) in unitary affine charts, their cocycle,
and invariance of the line metric on the actual overlap. -/
noncomputable section
open Set
open scoped ADMath.ProjectiveMeasure
namespace ADMath.ProjectiveLineTransition
open SphereMoments ProjectiveMeasure ProjectiveInvariance HopfCoordinates ProjectiveAtlas
open MovingTensorNorm
variable {s k : ℕ}

def change (U : Unitary s) (z : Fin s → ℂ) := coords (MovingTensorNorm.chart U z)
def factor (k : ℕ) (U : Unitary s) (z : Fin s → ℂ) := (numerator U 0 z)^k

theorem vector_change (U : Unitary s) (z : Fin s → ℂ) (hz : numerator U 0 z ≠ 0) :
    U (affineVec z) = numerator U 0 z • affineVec (change U z) := by
  ext i
  change numerator U i z = numerator U 0 z * (Fin.cons 1 (change U z) : Fin (s+1) → ℂ) i
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    simp only [Fin.cons_succ,change,transition]
    field_simp

theorem cocycle (U V : Unitary s) (z : Fin s → ℂ) (hz : numerator U 0 z ≠ 0) :
    factor k (U.trans V) z = factor k U z * factor k V (change U z) := by
  have h := congrArg (fun v : SphereMoments.Space s => V v 0) (vector_change U z hz)
  change V (U (affineVec z)) 0 = V (numerator U 0 z • affineVec (change U z)) 0 at h
  rw [map_smul] at h
  change (V (U (affineVec z)) 0)^k = _
  rw [h]
  exact mul_pow _ _ _

theorem holomorphic_factor (k : ℕ) (U : Unitary s) :
    Differentiable ℂ (factor k U) := (differentiable_numerator U 0).pow _

theorem section_change (u : ConeSections.Section s k) (U : Unitary s) (z : Fin s → ℂ)
    (hz : numerator U 0 z ≠ 0) :
    u.value (fun i => U (affineVec z) i) = factor k U z * ConeSections.chart u (change U z) := by
  rw [vector_change U z hz]
  exact u.scale (ConeSections.point_ne _) hz

/-- The scalar coefficient transformed by the transition factor at a
change of affine frame has exactly the same squared norm in O(k). -/
theorem metric_change (U : Unitary s) (z : Fin s → ℂ) (hz : numerator U 0 z ≠ 0) (a : ℂ) :
    ‖factor k U z * a‖^2 / (‖affineVec z‖^2)^k =
      ‖a‖^2 / (‖affineVec (change U z)‖^2)^k := by
  have eq := congrArg norm (vector_change U z hz)
  rw [U.norm_map,norm_smul] at eq
  rw [eq,norm_mul,factor,norm_pow,mul_pow,mul_pow,mul_pow]
  have h : ‖numerator U 0 z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have h' : ‖affineVec (change U z)‖ ≠ 0 := norm_ne_zero_iff.mpr (affine_ne _)
  rw [← pow_mul,← pow_mul, Nat.mul_comm k 2]
  field_simp
  ring

#print axioms section_change
#print axioms cocycle
#print axioms metric_change
end ADMath.ProjectiveLineTransition
