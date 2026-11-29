import ADMath.AffineChart
import ADMath.AffineFormalExactness
import ADMath.ResolutionParameter
import ADMath.EuclideanDivision

/-! The actual coefficient bounds and coefficient continuity of the affine
matrices in the compact resolution family. The degree bound also makes
restriction at z₀=1 a fixed finite sum of continuous coefficients. -/
noncomputable section
open MvPolynomial
open scoped ADMath.CompletedQuotient
namespace ADMath.AffineFamily
open IdealLimits ResolutionFamily ResolutionStep
variable {s r c e D : ℕ} {H : ℕ → ℕ}

theorem restrict_sum (p : Poly (s+1)) (hd : p.totalDegree ≤ D) :
    AffineChart.restrict s p = ∑ k ∈ Finset.range (D+1), (finSuccEquiv ℂ s p).coeff k := by
  change Polynomial.eval 1 _ = _
  have h : (finSuccEquiv ℂ s p).natDegree < D+1 := by
    rw [natDegree_finSuccEquiv]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree p 0).trans hd)
  simpa only [one_pow,mul_one] using Polynomial.eval_eq_sum_range' h (1 : Poly s)

theorem degree_restrict (p : Poly (s+1)) : (AffineChart.restrict s p).totalDegree ≤ p.totalDegree := by
  rw [restrict_sum p le_rfl]
  apply totalDegree_finsetSum_le
  intro k _
  by_cases z : (finSuccEquiv ℂ s p).coeff k = 0
  · simp [z]
  · have := totalDegree_coeff_finSuccEquiv_add_le p k z
    omega

def matrix (j : ℕ) (p : ResolutionParameter.Param (s+1) D H)
    (i : Fin (sizes (s+1) D H j)) (k : Fin (sizes (s+1) D H (j+1))) : Poly s :=
  AffineChart.restrict s (ResolutionParameter.matrices p j k i)

theorem degree_matrix (j) (p : ResolutionParameter.Param (s+1) D H) (i k)
    (hp : Resolves (ResolutionParameter.ideal p) D _ (ResolutionParameter.matrices p)) :
    (matrix j p i k).totalDegree ≤ if j=0 then D else 1 :=
  (degree_restrict _).trans (hp.degrees j k i).totalDegree_le

theorem coeff_continuous (hp : ∀ p : ResolutionParameter.Param (s+1) D H,
    Resolves (ResolutionParameter.ideal p) D _ (ResolutionParameter.matrices p)) (j i k a) :
    Continuous (fun p : ResolutionParameter.Param (s+1) D H => coeff a (matrix j p i k)) := by
  let L := if j=0 then D else 1
  have cf (p : ResolutionParameter.Param (s+1) D H) :
      coeff a (matrix j p i k) = ∑ b ∈ Finset.range (L+1), coeff (a.cons b) (ResolutionParameter.matrices p j k i) := by
    unfold matrix
    rw [restrict_sum _ ((hp p).degrees j k i).totalDegree_le]
    simp only [coeff_sum,finSuccEquiv_coeff_coeff,L]
  simp_rw [cf]
  exact continuous_finset_sum _ fun b _ => ResolutionParameter.continuous_coeff _ _ _ _

theorem comp_zero (p : ResolutionParameter.Param (s+1) D H)
    (hp : Resolves (ResolutionParameter.ideal p) D _ (ResolutionParameter.matrices p)) (j : ℕ)
    (x : Rows s (sizes (s+1) D H (j+2))) :
    act (AffineChart.mat (ResolutionParameter.matrices p j))
      (act (AffineChart.mat (ResolutionParameter.matrices p (j+1))) x) = 0 := by
  let z := fun i => AffineChart.lift (x i)
  have eq : AffineChart.vec z = x := funext fun i => AffineChart.restrict_lift _
  rw [←eq,←AffineChart.vec_act,←AffineChart.vec_act,hp.comp_zero]
  exact funext fun i => map_zero _

#print axioms coeff_continuous

/-- At a specified truncation degree, exactness of the compact parameter
family gives a common radius and lift constant. -/
theorem uniform_at_degree {D : ℕ} {H : ℕ → ℕ}
    (res : ∀ p : ResolutionParameter.Param (s+1) D H,
      Resolves (ResolutionParameter.ideal p) D _ (ResolutionParameter.matrices p))
    (b : ℝ) (hb : 0 < b) :
    ∃ a C : ℝ, 0 < a ∧ a < b ∧ 0 ≤ C ∧ ∀ p : ResolutionParameter.Param (s+1) D H,
      EuclideanDivision.Uniform (fun j => matrix j p) (s+1) b a C := by
  apply EuclideanDivision.compact_family_division (s+1) (sizes (s+1) D H) matrix
    (fun j => if j=0 then D else 1) (fun j _ p i k => degree_matrix j p i k (res p))
    (fun j _ => coeff_continuous res j) _ _ b hb
  · intro p j hj
    ext x
    exact ((AffineJets.resolution_formal_chart (res p)).1 j hj x).symm
  · intro p
    exact (AffineJets.resolution_formal_chart (res p)).2

/-- For this actual fixed-Hilbert-function family, the radius and lift
constant on a fixed affine ball are uniform in the ideal, frame and stage. -/
theorem uniform_affine_division (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ n, H n ≤ Module.finrank ℂ (degreeSpace (s+1) n)) :
    ∃ D : ℕ, 1 ≤ D ∧
      (∀ I : Ideal (Poly (s+1)), GradedIdeal I → (∀ n, hilbertValue I n = H n) →
        ∃ p : ResolutionParameter.Param (s+1) D H, ResolutionParameter.ideal p = I) ∧
      ∀ b : ℝ, 0 < b → ∃ a C : ℝ, 0 < a ∧ a < b ∧ 0 ≤ C ∧
        ∀ p : ResolutionParameter.Param (s+1) D H,
          EuclideanDivision.Uniform (fun j => matrix j p) (s+1) b a C := by
  obtain ⟨D,hD,allParams,onto⟩ := ResolutionParameter.compact_resolution_family m H bound
  have res (p : ResolutionParameter.Param (s+1) D H) := (allParams p).2.2
  exact ⟨D,hD,onto,uniform_at_degree res⟩

#print axioms uniform_affine_division
end ADMath.AffineFamily
