import ADMath.ChartPhysicalTensor

/-! Differential of a centered-to-fixed projective change of coordinates.
Its row Gram is the actual inverse Fubini–Study antiholomorphic cotangent
metric in the fixed chart, with the conjugation convention explicit. -/
noncomputable section
open Matrix Set Filter
open scoped Topology InnerProductSpace ComplexConjugate ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.ProjectiveJacobianGram
open SphereMoments SphereLift ProjectiveInvariance ProjectiveAtlas ProjectiveLineTransition MovingTensorNorm
open ProjectiveCochainSections ProjectiveCurvature ProjectiveOneForms UnitaryResolution
variable {s : ℕ}

def mat (U : Unitary s) (i j : Fin (s+1)) : ℂ := U (EuclideanSpace.single j 1) i

theorem row_orth (U : Unitary s) (i j : Fin (s+1)) :
    ∑ k, mat U i k * conj (mat U j k) = if i=j then 1 else 0 := by
  let A : Matrix (Fin (s+1)) (Fin (s+1)) ℂ := mat U
  have cols : A.conjTranspose * A = 1 := by
    ext a b
    have e := U.inner_map_map (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
    change (∑ k, mat U k b * conj (mat U k a)) = _ at e
    simp [PiLp.inner_apply,RCLike.inner_apply,EuclideanSpace.single_apply,mul_ite,ite_mul] at e
    change (∑ k, conj (mat U k a)*mat U k b) = _
    simpa only [mul_comm,Matrix.one_apply,eq_comm] using e
  have rows : A*A.conjTranspose=1 := mul_eq_one_comm.mp cols
  exact congrFun (congrFun rows i) j

theorem affine_zero : affineVec (0 : Z s)=pole s := by
  ext i; cases i using Fin.cases <;> simp [affineVec,pole,EuclideanSpace.single_apply,TensorMetric.hilb]

theorem mat_zero (U : Unitary s) (i : Fin (s+1)) : numerator U i 0=mat U i 0 := by
  change U (affineVec 0) i = _; rw [affine_zero]; rfl

theorem affine_axis (i : Fin s) (c : ℂ) :
    affineVec (c • (Pi.single i 1 : Z s)) = pole s + c • EuclideanSpace.single i.succ 1 := by
  ext k
  cases k using Fin.cases with
  | zero => simp [affineVec,pole,TensorMetric.hilb,EuclideanSpace.single_apply,Ne.symm (Fin.succ_ne_zero i)]
  | succ k =>
    change c * (Pi.single i 1 : Z s) k = _+_
    simp [pole,Pi.single_apply,EuclideanSpace.single_apply,PiLp.smul_apply,mul_ite,eq_comm]

theorem mat_axis (U : Unitary s) (j : Fin (s+1)) (i : Fin s) (c : ℂ) :
    numerator U j (c • (Pi.single i 1 : Z s)) = mat U j 0 + c*mat U j i.succ := by
  change U (affineVec _) j=_
  rw [affine_axis,map_add,map_smul]; rfl

def jac (U : Unitary s) (i k : Fin s) :=
  (mat U i.succ k.succ - change U 0 i * mat U 0 k.succ) / mat U 0 0

theorem deriv_entry (U V : Unitary s) (hz : (0 : Z s) ∈ overlapSet U V) (k i : Fin s) :
    fderiv ℂ (transitionMap U V) 0 (Pi.single k 1) i = jac (U.trans V.symm) i k := by
  let T := U.trans V.symm
  have nz : mat T 0 0 ≠ 0 := by change numerator T 0 0≠0 at hz; rwa [mat_zero] at hz
  let v : Z s := Pi.single k 1
  have dh (j : Fin (s+1)) : HasDerivAt (fun c : ℂ => numerator T j (c • v)) (mat T j k.succ) 0 := by
    simp only [v,mat_axis]
    simpa using ((hasDerivAt_id (0:ℂ)).mul_const (mat T j k.succ)).const_add (mat T j 0)
  have rat := (dh i.succ).div (dh 0) (by simpa [mat_zero] using nz)
  have d0 : HasDerivAt (fun c : ℂ => c • v) v 0 := by simpa using (hasDerivAt_id' (0:ℂ)).smul_const v
  have diff := (transition_hol U V hz).hasFDerivAt.comp_hasDerivAt_of_eq 0 d0 (zero_smul _ _).symm

  have component := ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin s => ℂ) i).hasFDerivAt.comp_hasDerivAt 0 diff)
  have eqf : (fun c : ℂ => (transitionMap U V (c • v)) i) =
      (fun c : ℂ => numerator T i.succ (c • v) / numerator T 0 (c • v)) := by
    funext c; exact congrFun (transition T (c • v)) i
  change HasDerivAt (fun c : ℂ => (transitionMap U V (c • v)) i) _ _ at component
  rw [eqf] at component
  have e := component.unique rat
  change fderiv ℂ (transitionMap U V) 0 v i = _ at e
  rw [e]
  change _ = (mat T i.succ k.succ - change T 0 i * mat T 0 k.succ) / mat T 0 0
  simp only [zero_smul,mat_zero,change,transition]
  field_simp [nz] <;> ring_nf <;> simp

def projected (U : Unitary s) (i : Fin s) (k : Fin (s+1)) :=
  mat U i.succ k - change U 0 i * mat U 0 k

theorem row_metric (U : Unitary s) (i j : Fin s) :
    ∑ k, projected U i k * conj (projected U j k) =
      (if i=j then 1 else 0) + change U 0 i * conj (change U 0 j) := by
  let w := change U 0
  have term (k : Fin (s+1)) : projected U i k*conj (projected U j k) =
      mat U i.succ k * conj (mat U j.succ k) -
      conj (w j)*(mat U i.succ k * conj (mat U 0 k)) -
      w i*(mat U 0 k * conj (mat U j.succ k)) +
      (w i * conj (w j))*(mat U 0 k * conj (mat U 0 k)) := by
    simp only [projected,w,map_sub,map_mul]; ring
  simp only [term,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,row_orth,
    Fin.succ_inj,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero j),if_false,if_true,mul_zero,sub_zero,mul_one,w]

theorem denom (U : Unitary s) (nz : mat U 0 0≠0) :
    (mat U 0 0 * conj (mat U 0 0)) * fsDen (change U 0) = 1 := by
  have nz' : numerator U 0 0≠0 := by rwa [mat_zero]
  have e := congrArg (fun v : Space s => ‖v‖^2) (vector_change U 0 nz')
  simp only [U.norm_map,affine_zero,pole,EuclideanSpace.norm_single,norm_one,one_pow,norm_smul,mul_pow,mat_zero,
    ←ChartPhysicalTensor.den_norm] at e

  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,fsDen_eq]
  exact_mod_cast e.symm

theorem jac_gram (U : Unitary s) (nz : mat U 0 0 ≠ 0) (i j : Fin s) :
    ∑ k, jac U i k * conj (jac U j k) = cotangent (change U 0) i j := by
  have pzero (a : Fin s) : projected U a 0=0 := by
    simp only [projected,change,transition,mat_zero,div_mul_cancel₀ _ nz,sub_self]
  have row := row_metric U i j
  rw [Fin.sum_univ_succ,pzero,pzero,map_zero,mul_zero,zero_add] at row
  have term (k : Fin s) : jac U i k * conj (jac U j k) =
      (projected U i k.succ*conj (projected U j k.succ)) / (mat U 0 0*conj (mat U 0 0)) := by
    simp only [jac,projected,map_div₀,mul_div_mul_comm]
  simp only [term,←Finset.sum_div,row,cotangent_apply]
  have de := denom U nz
  have nn := mul_ne_zero nz ((map_ne_zero (starRingEnd ℂ)).mpr nz)
  apply (div_eq_iff nn).mpr
  rw [mul_comm] at de
  rw [mul_right_comm, de,one_mul]
  simp only [eq_comm,mul_comm]

/-- Pairing the genuine tangent Jacobian on a centered-to-fixed affine
overlap gives the exact antiholomorphic cotangent Gram. -/
theorem differential_gram (U V : Unitary s) (h : (0 : Z s) ∈ overlapSet U V) (i j : Fin s) :
    (∑ k, (fderiv ℂ (transitionMap U V) 0 (Pi.single k 1) i) *
      conj (fderiv ℂ (transitionMap U V) 0 (Pi.single k 1) j)) = cotangent (transitionMap U V 0) i j := by
  simp only [deriv_entry U V h]
  exact jac_gram _ (by change numerator _ 0 0 ≠ 0 at h; rwa [mat_zero] at h) i j

#print axioms differential_gram
#print axioms deriv_entry
#print axioms row_orth
end ADMath.ProjectiveJacobianGram
