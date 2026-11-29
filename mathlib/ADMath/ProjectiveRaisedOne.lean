import ADMath.MatrixExteriorBochner

/-! The raised-index realization of the actual Fubini–Study adjoint on
bundle-valued one-forms in every affine dimension. -/
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate ContDiff
namespace ADMath.ProjectiveRaisedOne
open ProjectiveCurvature ChartGreen KahlerChern MatrixBochner ChartMetricGreen
open MatrixOneBochner ChartFormsGreen ProjectiveOneForms FubiniStudyChart
variable {s q t : ℕ}

def weighted (H : Metric s q) : Metric s q := fun u v z => density z * H u v z

theorem weighted_smooth {H : Metric s q} (hH : Regular H) : Regular (weighted H) :=
  fun u v => (density_smooth s).mul (hH u v)

theorem weighted_nonsing {H : Metric s q} (nd : Nonsingular H) : Nonsingular (weighted H) := by
  intro z
  have eq : matrix (weighted H) z = density z • matrix H z := rfl
  rw [eq,Matrix.det_smul]
  exact ((isUnit_iff_ne_zero.mpr (density_ne z)).pow _).mul (nd z)

theorem weighted_hermitian {H : Metric s q} (hs : Hermitian H) : Hermitian (weighted H) := by
  intro u v z
  simp only [weighted,map_mul,hs,density,fsDen_eq,map_inv₀,map_pow,Complex.conj_ofReal]

theorem density_mass (H : Metric s q) (u : Section s q) (a : Fin q) (z : Z s) :
    ChartGreen.mass (weighted H) (fun _ => 1) u a z = ChartGreen.mass H density u a z := by
  simp only [ChartGreen.mass,one_mul,weighted,Finset.mul_sum,mul_assoc]

theorem cot_smooth (i j : Fin s) : Smooth (fun z : Z s => cotangent z i j) := by
  simp only [cotangent_apply]
  exact fsDen_smooth.mul (contDiff_const.add
    ((Complex.conjCLE.contDiff.comp (contDiff_apply ℝ ℂ j)).mul (contDiff_apply ℝ ℂ i)))

theorem cot_hermitian (i j : Fin s) (z : Z s) : conj (cotangent z i j) = cotangent z j i := by
  simp only [cotangent_apply,fsDen_eq,map_mul,map_add,Complex.conj_ofReal,Complex.conj_conj]
  by_cases h : i=j <;> simp [h,Ne.symm,eq_comm,mul_comm]

def raise (u : One s q) : One s q := fun i a z => ∑ j, cotangent z i j * u j a z

theorem raised_smooth {u : One s q} (hu : ∀ j, Test (u j)) (i : Fin s) : Test (raise u i) :=
  fun a => ContDiff.sum (fun j _ => (cot_smooth i j).mul (hu j a))

theorem raised_compact {u : One s q} (cu : ∀ j, Compact (u j)) (i : Fin s) : Compact (raise u i) := by
  classical
  intro a
  have h (S : Finset (Fin s)) : HasCompactSupport (fun z => ∑ j ∈ S, cotangent z i j * u j a z) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (HasCompactSupport.zero : HasCompactSupport (0 : Scalar s))
    | insert j S hj ih => simp only [Finset.sum_insert hj]; exact (cu j a).mul_left.add ih
  exact h Finset.univ

def flatten (u : One s q) (h : Fin (s*q)) : Scalar s := u ((encode s q).symm h).1 ((encode s q).symm h).2

theorem symbol_dual (H : Metric s q) (u : One s q) (i : Fin s) (a : Fin q) (z : Z s) :
    dualSymbol (ProjectiveOneForms.symbol s q) (metric H) density (flatten u) i a z =
      ChartGreen.mass (weighted H) (fun _ => 1) (raise u i) a z := by
  unfold dualSymbol
  rw [← (encode s q).sum_comp]
  simp only [ProjectiveOneForms.symbol,Equiv.symm_apply_apply,apply_ite,map_one,map_zero,ite_mul,one_mul,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [density_mass]
  simp only [ChartGreen.mass]
  congr 1
  rw [← (encode s q).sum_comp,Fintype.sum_prod_type]
  simp only [metric,flatten,Equiv.symm_apply_apply,raise,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  ring

def actualStar (H : Metric s q) (u : One s q) : Section s q :=
  formAdjoint (ProjectiveOneForms.symbol s q) H (metric H) density (flatten u)

private theorem adjoint_one (H : Metric s q) (hH : Regular H) (nd : Nonsingular H)
    {g : Section s q} (hg : Test g) (i : Fin s) (u : Fin q) (z : Z s) :
    adjoint H (fun _ => 1) i g u z = -nabla H i g u z := by
  rw [ChartChernAdjoint.adjoint_eq_chern hH (show Smooth (fun _ : Z s => (1:ℂ)) from contDiff_const) hg
    i u z (nd z) one_ne_zero]
  have zero : wirtinger false i (fun _ : Z s => (1:ℂ)) z = 0 := by
    change (2:ℂ)⁻¹ * (fderiv ℝ (fun _ : Z s => (1:ℂ)) z _ + _ * fderiv ℝ (fun _ : Z s => (1:ℂ)) z _) = 0
    simp
  rw [zero,mul_zero,zero_mul,add_zero]

/-- This equality identifies ProjectiveOneForms' actual coordinate formal
adjoint, including all density and inverse metric factors at every point. -/
theorem actualStar_eq (H : Metric s q) (hH : Regular H) (nd : Nonsingular H)
    (u : One s q) (hu : ∀ i, Test (u i)) :
    actualStar H u = divergence (weighted H) (raise u) := by
  let W := weighted H
  have dw : Nonsingular W := weighted_nonsing nd
  have mw : Regular W := weighted_smooth hH
  have tag (i a) : dualSymbol (ProjectiveOneForms.symbol s q) (metric H) density (flatten u) i a =
      ChartGreen.mass W (fun _ => 1) (raise u i) a := funext (symbol_dual H u i a)
  have ac (i a z) := adjoint_one W mw dw (raised_smooth hu i) i a z
  have deriv (i a z) : wirtinger false i (ChartGreen.mass W (fun _ => 1) (raise u i) a) z =
      ∑ v, W a v z * nabla W i (raise u i) v z := by
    have e := mass_adjoint (H := W) (ρ := fun _ => 1) i (raise u i) a z (dw z) one_ne_zero
    simp only [ChartGreen.mass,ac,one_mul,mul_neg,Finset.sum_neg_distrib,neg_inj] at e
    exact e.symm
  have data (a : Fin q) (z : Z s) :
      ChartGreen.mass W (fun _ => 1) (actualStar H u) a z =
      ChartGreen.mass W (fun _ => 1) (divergence W (raise u)) a z := by
    rw [density_mass,actualStar,mass_formAdjoint (ProjectiveOneForms.symbol s q) H (metric H) density (flatten u) z a
      (density_ne z) (nd z)]
    simp only [dualDivergence,tag,deriv,ChartGreen.mass,
      divergence,Pi.neg_apply,Finset.sum_apply,one_mul,mul_neg,Finset.sum_neg_distrib,neg_neg,Finset.mul_sum]
    rw [Finset.sum_comm]
  funext a z
  have e : (matrix W z).mulVec (fun v => actualStar H u v z) =
      (matrix W z).mulVec (fun v => divergence W (raise u) v z) := by
    funext v
    simpa only [ChartGreen.mass,one_mul,Matrix.mulVec,dotProduct,matrix] using data v z
  exact congrFun (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (dw z)) e) a

def mixed (H : Metric s q) (u : One s q) : ℂ :=
  ∑ i, ∑ j, pairing H (nablaBar j (u i)) (nablaBar i (u j))

/-- All off-diagonal mixed terms of the projective adjoint energy; the
anticanonical curvature is retained through W = det(g) H. -/
theorem adjoint_energy (H : Metric s q) (hH : Regular H) (nd : Nonsingular H) (hs : Hermitian H)
    (u : One s q) (hu : ∀ i, Test (u i)) (cu : ∀ i, Compact (u i)) :
    let W := weighted H
    pairing W (actualStar H u) (actualStar H u) = mixed W (raise u) + curvatureEnergy W (raise u) := by
  let W := weighted H
  have dw : Nonsingular W := weighted_nonsing nd
  have mw : Regular W := weighted_smooth hH
  have hw : Hermitian W := weighted_hermitian hs
  have tu := raised_smooth hu
  have tc := raised_compact cu
  dsimp only
  rw [actualStar_eq H hH nd u hu,divergence,paired_neg,pairing_sum W mw _ _
    (fun i => nabla_smooth W mw dw i (tu i)) (fun i => nabla_compact W i (tc i))
      (fun i => nabla_smooth W mw dw i (tu i))]
  simp only [polarized W mw dw hw _ _ (tu _) (tc _) (tu _) (tc _),Finset.sum_add_distrib,
    mixed,curvatureEnergy]
  rfl

theorem twisted_adjoint_energy (k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (u : One s q) (hu : ∀ i, Test (u i)) (cu : ∀ i, Compact (u i)) :
    let H := twistedGram k r F
    let W := weighted H
    pairing W (actualStar H u) (actualStar H u) = mixed W (raise u) + curvatureEnergy W (raise u) :=
  adjoint_energy _ (twistedGram_smooth k hr F) (twisted_det k hr hF) (twisted_hermitian k r F) u hu cu

#print axioms twisted_adjoint_energy
end ADMath.ProjectiveRaisedOne
