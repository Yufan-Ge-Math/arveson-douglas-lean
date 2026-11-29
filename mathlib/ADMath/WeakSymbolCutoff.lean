import ADMath.ChernAdjointDomain

/-! Distributional localization of a matrix differential operator. The
commutator with a scalar cutoff contains its constant principal symbol and
the derivative of the cutoff. No coefficient derivative of the weak input
is used. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ADMath.WeakSymbolCutoff
open ProjectiveCurvature ChartGreen ChartFormsGreen AffineMollifierCore
variable {s a c : ℕ}

def times (χ : Scalar s) (u : Section s a) : Section s a := fun m z => χ z * u m z

def comm (b : Bool) (L : Symbol s a c) (χ : Scalar s) (u : Section s a) : Section s c :=
  fun j z => ∑ i, ∑ m, L i j m * (wirtinger b i χ z * u m z)

theorem loc_mul {χ u : Scalar s} (hχ : Continuous χ) (hu : LocallyIntegrable u volume) :
    LocallyIntegrable (fun z => χ z * u z) volume :=
  locallyIntegrable_iff.mpr (fun _ hK => (hu.integrableOn_isCompact hK).continuousOn_mul hχ.continuousOn hK)

private theorem test_integrable {u φ : Scalar s} (hu : LocallyIntegrable u volume)
    (hφ : Smooth φ) (cφ : HasCompactSupport φ) : Integrable (fun z => u z * φ z) :=
  WeakExteriorDolbeault.integrable_pair (hu.locallyIntegrableOn univ) ⟨hφ,cφ,subset_univ _⟩

theorem weak_times {b : Bool} {L : Symbol s a c} {B : Fin c → Fin a → Scalar s}
    {u : Section s a} {v : Section s c} (h : Weak b L B u v) {χ : Scalar s} (hχ : Smooth χ) :
    Weak b L B (times χ u) (times χ v + comm b L χ u) := by
  have hcomm (j) : LocallyIntegrable (comm b L χ u j) volume := by
    apply locallyIntegrable_finset_sum _; intro i _
    apply locallyIntegrable_finset_sum _; intro m _
    exact loc_mul continuous_const (loc_mul (w_smooth hχ b i).continuous (h.1 m))
  refine ⟨fun m => loc_mul hχ.continuous (h.1 m),fun j => (loc_mul hχ.continuous (h.2.1 j)).add (hcomm j),?_⟩
  intro j φ hφ cφ
  have e := h.2.2 j (fun z => χ z * φ z) (hχ.mul hφ) cφ.mul_left
  let A (i : Fin s) (m : Fin a) := ∫ z, times χ u m z * wirtinger b i φ z
  let T (i : Fin s) (m : Fin a) := ∫ z, u m z * (wirtinger b i χ z * φ z)
  have hT (i m) := test_integrable (h.1 m) ((w_smooth hχ b i).mul hφ) cφ.mul_left
  have hA (i m) := test_integrable (loc_mul hχ.continuous (h.1 m)) (w_smooth hφ b i) (compact_w cφ b i)
  have splitd (i m) : (∫ z, u m z * wirtinger b i (fun y => χ y * φ y) z) = A i m + T i m := by
    dsimp only [A,T,times]
    rw [←integral_add (hA i m) (hT i m)]
    apply integral_congr_ae
    filter_upwards with z
    rw [w_prod (hχ.differentiable (by simp) z) (hφ.differentiable (by simp) z)]
    ring
  have e₁ : (∫ z, v j z * (χ z * φ z)) = ∫ z, times χ v j z * φ z := by
    apply integral_congr_ae; filter_upwards with z; unfold times; ring
  have e₂ : (∫ z, zeroOrder B u j z * (χ z*φ z)) = ∫ z, zeroOrder B (times χ u) j z * φ z := by
    apply integral_congr_ae; filter_upwards with z
    simp only [zeroOrder,times,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have e₃ : (∫ z, comm b L χ u j z * φ z) = ∑ i, ∑ m, L i j m * T i m := by
    have pt (z) : comm b L χ u j z * φ z = ∑ i, ∑ m, L i j m * (u m z * (wirtinger b i χ z * φ z)) := by
      simp only [comm,Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    simp only [pt]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun m _ => (hT i m).const_mul (L i j m)))]
    simp_rw [integral_finset_sum _ (fun m _ => (hT _ m).const_mul _),integral_const_mul]
    rfl
  have e₄ : (∫ z, (times χ v + comm b L χ u) j z * φ z) =
      (∫ z, times χ v j z * φ z) + ∑ i, ∑ m, L i j m * T i m := by
    simp only [Pi.add_apply,add_mul,times]
    rw [integral_add (test_integrable (loc_mul hχ.continuous (h.2.1 j)) hφ cφ)
      (test_integrable (hcomm j) hφ cφ),e₃]
  rw [e₄]
  simp only [splitd,mul_add,Finset.sum_add_distrib,e₁,e₂] at e
  change (∑ i, ∑ m, L i j m * A i m) = _
  linear_combination e

end ADMath.WeakSymbolCutoff
