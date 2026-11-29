import ADMath.ResolutionRealization
import ADMath.HilbertFamily

/-! Compact framed parameter for all homogeneous ideals with a prescribed
realizable Hilbert function. Its coordinates are the actual resolution
matrices in orthonormal frames. -/
noncomputable section
open MvPolynomial
open scoped ADMath.CompletedQuotient InnerProductSpace
namespace ADMath.ResolutionParameter
open FilteredKoszul IdealLimits ResolutionStep ResolutionFamily ResolutionFrames ResolutionCompact

abbrev Param (d D : ℕ) (H : ℕ → ℕ) := ResolutionCompact.Param D H (@HilbertFamily.toIdeal d H)

def ideal {d D H} (p : Param d D H) := HilbertFamily.toIdeal p.val.1
def matrices {d D H} (p : Param d D H) := data p.val.2

instance (d D : ℕ) (H : ℕ → ℕ) : CompactSpace (Param d D H) :=
  compact_param (@HilbertFamily.toIdeal d H) (HilbertFamily.closed_incidence d H D)

theorem continuous_coeff {d D H} (j i l a) :
    Continuous (fun p : Param d D H => coeff a (matrices p j i l)) :=
  (continuous_data_coeff j i l a).comp (continuous_snd.comp continuous_subtype_val)

theorem orthonormal_columns {d D H} (p : Param d D H) (j : ℕ) :
    Orthonormal ℂ (CompactFrames.col p.val.2 j) := p.property.1 j

/-- For the single degree D and ranks computed from H, the compact
parameter maps onto the entire ideal family, and every one of its points
has an exact finite complex over the polynomial ring. -/
theorem compact_resolution_family {d : ℕ} (m : MonomialOrder (Fin d)) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (degreeSpace d k)) :
    ∃ D : ℕ, 1 ≤ D ∧
      (∀ p : Param d D H, GradedIdeal (ideal p) ∧ (∀ k, hilbertValue (ideal p) k = H k) ∧
        Resolves (ideal p) D (sizes d D H) (matrices p)) ∧
      (∀ I : Ideal (Poly d), GradedIdeal I → (∀ k, hilbertValue I k = H k) →
        ∃ p : Param d D H, ideal p = I) := by
  obtain ⟨D,hD,reg⟩ := uniform_koszul_exact m H
  refine ⟨D,hD,fun p => ⟨HilbertFamily.graded _,HilbertFamily.hilbert_toIdeal bound _,?_⟩,?_⟩
  · exact parameter_resolves m _ HilbertFamily.graded (HilbertFamily.hilbert_toIdeal bound)
      (fun F => reg _ (HilbertFamily.hilbert_toIdeal bound F)) p
  · intro I gr hilb
    obtain ⟨F,hF⟩ := HilbertFamily.realize gr hilb
    obtain ⟨p,hp⟩ := ResolutionRealization.realize m (@HilbertFamily.toIdeal d H) F
      (reg _ (HilbertFamily.hilbert_toIdeal bound F)) (HilbertFamily.hilbert_toIdeal bound F)
    exact ⟨p,(congrArg HilbertFamily.toIdeal hp).trans hF⟩

#print axioms continuous_coeff
#print axioms compact_resolution_family
end ADMath.ResolutionParameter
