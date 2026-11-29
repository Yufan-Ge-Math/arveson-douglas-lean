import SpectralEndpoint
import SingularExpansion
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Multiplicity-defined singular values agree with approximation numbers
whenever T†T has a complete orthonormal eigenfamily. No enumeration,
compact spectral theorem, or estimate on the multiplicities is assumed. -/
noncomputable section
open Set Finset Submodule
open scoped InnerProductSpace
namespace ADMath.SpectralMultiplicity
open CompletedQuotient SingularExpansion SpectralEndpoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Above any level strictly larger than the kth spectral number there are
at most k distinct members of any given orthonormal singular family. -/
theorem finite_above {ι : Type*} (T : E →L[ℂ] E) (v : ι → E) (on : Orthonormal ℂ v)
    (σ : ι → ℝ) (eig : ∀ i, T.adjoint (T (v i)) = ((σ i:ℂ)^2) • v i)
    {k : ℕ} {c : ℝ} (hc : spectralNumber T k < c) :
    ∃ F : Finset ι, F.card ≤ k ∧ ∀ i, i∈F ↔ c<σ i := by
  classical
  let J := {i : ι // c<σ i}
  have noInj (f : Fin (k+1) → J) (hf : Function.Injective f) : False := by
    let g := fun i => (f i).val
    have m : c ∈ thresholds T k := Or.inr ⟨(spectral_bounds T k).1.trans_lt hc,v ∘ g,σ ∘ g,
      on.comp g (Subtype.val_injective.comp hf),fun i => (f i).property.le,fun i => eig (g i)⟩
    exact (not_le_of_gt hc) (le_csSup (show BddAbove (thresholds T k) from
      ⟨approxNumber T k,fun _ h => threshold_le h⟩) m)
  letI : Finite J := by
    rcases _root_.finite_or_infinite J with f | f
    · exact f
    · exact False.elim (noInj (fun i => Infinite.natEmbedding J i.val) ((Infinite.natEmbedding J).injective.comp Fin.val_injective))
  letI := Fintype.ofFinite J
  have size : Fintype.card J ≤ k := by
    apply Nat.le_of_not_gt
    intro h
    let inc := Fin.castLE (show k+1≤Fintype.card J from h)
    exact noInj (fun i => (Fintype.equivFin J).symm (inc i))
      ((Fintype.equivFin J).symm.injective.comp (Fin.castLE_injective _))
  let embed : J ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨Finset.univ.map embed,by simpa using size,?_⟩
  intro i
  constructor
  · intro hi
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
    change j.val=i at hj
    exact hj ▸ j.property
  · intro hi
    exact Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩

/-- Parseval completeness of the quadratic form of T†T suffices. Zero
modes may be omitted if the expansion still represents this form. -/
theorem approx_eq_of_energy {ι : Type*} (T : E →L[ℂ] E) (v : ι → E) (on : Orthonormal ℂ v)
    (σ : ι → ℝ) (pos : ∀ i,0≤σ i)
    (eig : ∀ i, T.adjoint (T (v i)) = ((σ i:ℂ)^2) • v i)
    (energy : ∀ x:E, HasSum (fun i => (σ i)^2 * ‖inner (𝕜:=ℂ) (v i) x‖^2) (‖T x‖^2))
    (k : ℕ) : approxNumber T k = spectralNumber T k := by
  classical
  apply le_antisymm _ (spectral_bounds T k).2
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  have c0 := (spectral_bounds T k).1.trans hc.le
  obtain ⟨F,card,above⟩ := finite_above T v on σ eig hc
  let G := F.image v
  let W := span ℂ (G : Set E)
  have dimW : Module.rank ℂ W ≤ k := (rank_span_finset_le (R:=ℂ) G).trans (by
    exact_mod_cast (Finset.card_image_le.trans card : G.card ≤ k))
  letI : FiniteDimensional ℂ W := Module.rank_lt_aleph0_iff.mp (dimW.trans_lt (Cardinal.nat_lt_aleph0 k))
  let A := (T.comp W.subtypeL).comp W.orthogonalProjection
  apply approx_le T A
  · exact (LinearMap.rank_comp_le_left _ _).trans ((rank_range_le _).trans dimW)
  · apply (T-A).opNorm_le_bound c0
    intro x
    let y := x-(W.orthogonalProjection x:E)
    have normy : ‖y‖≤‖x‖ := by
      have hh := Wᗮ.orthogonalProjection.le_opNorm x
      have hle := Wᗮ.orthogonalProjection_norm_le
      change ‖x-(W.orthogonalProjection x:E)‖≤‖x‖
      rw [← Submodule.orthogonalProjection_orthogonal_val]
      exact hh.trans ((mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_eq (one_mul _))
    have term (i : ι) : (σ i)^2 * ‖inner (𝕜:=ℂ) (v i) y‖^2 ≤ c^2 * ‖inner (𝕜:=ℂ) (v i) y‖^2 := by
      by_cases hi : c<σ i
      · have memW : v i ∈ W := subset_span (Finset.mem_image_of_mem _ ((above i).mpr hi))
        have zero := (Submodule.sub_orthogonalProjection_mem_orthogonal (K:=W) x) (v i) memW
        change inner (𝕜:=ℂ) (v i) y=0 at zero
        simp [zero]
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pos i) (le_of_not_gt hi) 2) (sq_nonneg _)
    have le := hasSum_le term (energy y) (((on.inner_products_summable y).hasSum).mul_left (c^2))
    have bound : ‖T y‖^2 ≤ (c*‖x‖)^2 := by
      rw [mul_pow]
      exact le.trans (mul_le_mul_of_nonneg_left
        ((on.tsum_inner_products_le y).trans (pow_le_pow_left₀ (norm_nonneg _) normy 2)) (sq_nonneg _))
    change ‖T x - T (W.orthogonalProjection x : E)‖ ≤ _
    rw [← map_sub]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg c0 (norm_nonneg _))).mp bound

/-- An unordered orthonormal eigenfamily with dense linear span identifies
the two numerical sequences at every index. No summability or Parseval
hypothesis for the operator is needed. -/
theorem approx_eq_of_dense {ι : Type*} (T : E →L[ℂ] E) (v : ι → E) (on : Orthonormal ℂ v)
    (dense : ⊤ ≤ (span ℂ (Set.range v)).topologicalClosure)
    (σ : ι → ℝ) (pos : ∀ i,0≤σ i)
    (eig : ∀ i, T.adjoint (T (v i)) = ((σ i:ℂ)^2) • v i) (k:ℕ) :
    approxNumber T k = spectralNumber T k := by
  let b := HilbertBasis.mk on dense
  have hb : ⇑b=v := HilbertBasis.coe_mk on dense
  apply approx_eq_of_energy T v on σ pos eig _ k
  apply energy_of_expansion
  intro x
  have h := (b.hasSum_repr x).mapL (T.adjoint.comp T)
  simpa only [HilbertBasis.repr_apply_apply, hb, map_smul, ContinuousLinearMap.comp_apply, eig,
    smul_smul, mul_comm] using h

#print axioms finite_above
#print axioms approx_eq_of_energy
#print axioms approx_eq_of_dense
end ADMath.SpectralMultiplicity

