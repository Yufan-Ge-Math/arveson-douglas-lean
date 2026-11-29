import ADMath.LinearGeneration
import ADMath.CompletedQuotient

noncomputable section
open MvPolynomial
namespace ADMath.GradedPieces
open IdealLimits
variable {d : ℕ}

def piece (n : ℕ) (p : Poly d) : degreeSpace d n :=
  ⟨homogeneousComponent n p,homogeneousComponent_mem ..⟩

theorem component_mul (n D : ℕ) {f : Poly d} (hf : f.IsHomogeneous D) (g : Poly d) :
    homogeneousComponent n (f*g) = if D ≤ n then f * homogeneousComponent (n-D) g else 0 := by
  classical
  let T := Finset.range (max (g.totalDegree+1) (n+1))
  have dec : (∑ j ∈ T, homogeneousComponent j g) = g := by
    apply Eq.trans _ (sum_homogeneousComponent g)
    symm
    apply Finset.sum_subset (Finset.range_mono (le_max_left ..))
    intro j _ hx
    rw [Finset.mem_range] at hx
    exact homogeneousComponent_eq_zero j g (by omega)
  have hterm (j : ℕ) : homogeneousComponent n (f*homogeneousComponent j g) =
      if n=D+j then f*homogeneousComponent j g else 0 :=
    homogeneousComponent_of_mem (hf.mul (homogeneousComponent_isHomogeneous ..))
  calc
    _ = ∑ j ∈ T, homogeneousComponent n (f*homogeneousComponent j g) := by
      rw [← map_sum,← Finset.mul_sum,dec]
    _ = _ := by
      simp_rw [hterm]
      by_cases h : D ≤ n
      · rw [if_pos h,Finset.sum_eq_single (n-D)]
        · exact if_pos (by omega)
        · intro b _ ne; rw [if_neg (by omega)]
        · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
      · rw [if_neg h]
        exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

theorem component_decomposition (n D : ℕ) {f g h : Poly d} (hf : f.IsHomogeneous D)
    (hh : h.IsHomogeneous n) (eqn : f*g=h) :
    h = if D ≤ n then f * homogeneousComponent (n-D) g else 0 := by
  have H := component_mul n D hf g
  rw [eqn,homogeneousComponent_of_mem hh,if_pos rfl] at H
  exact H

theorem graded_principal {D : ℕ} {f : Poly d} (hf : f.IsHomogeneous D) :
    GradedIdeal (Ideal.span {f}) := by
  intro p hp n
  obtain ⟨g,rfl⟩ := (Ideal.mem_span_singleton.mp hp)
  rw [component_mul n D hf g]
  split_ifs
  · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · exact Ideal.zero_mem _

#print axioms component_mul
end ADMath.GradedPieces
