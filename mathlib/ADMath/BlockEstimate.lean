import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-!
# Norm and rank of one homogeneous commutator block

Q, V, W, J represent the degree-k quotient, the full degree-k space,
the full preceding degree, and the degree-(k+1) ideal piece. All maps
are genuine complex Hilbert-space operators. The hypotheses at the
interface with the polynomial proof are the Fischer gradient estimate,
its adjoint normalization, and the compressed commutator identity.
-/

noncomputable section
open scoped BigOperators InnerProduct
namespace ADMath.BlockEstimate

variable {Q V W J : Type*}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  {d : ℕ}

/-- The projected gradient row bound implies the norm bound for an
individual adjacent-degree Hankel block. -/
theorem defect_norm {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (D : Fin d → Q →L[ℂ] J) (G : Fin d → J →L[ℂ] Q)
    (normalize : ∀ i x, G i x = ((Real.sqrt ((k:ℝ)+1):ℝ):ℂ) • ((D i)†) x)
    (gradient : ∀ x : J, ∑ i : Fin d, ‖G i x‖^2 ≤ C * ‖x‖^2) (i : Fin d) :
    ‖D i‖ ≤ Real.sqrt C / Real.sqrt ((k:ℝ)+1) := by
  have hs : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have hn : ‖(D i)†‖ = ‖D i‖ := ContinuousLinearMap.adjoint.norm_map _
  rw [← hn]
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (Real.sqrt_nonneg _) hs.le)
  intro x
  have part : ‖G i x‖^2 ≤ C * ‖x‖^2 :=
    (Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) =>
      sq_nonneg ‖G j x‖) (Finset.mem_univ i)).trans (gradient x)
  have gbound : ‖G i x‖ ≤ Real.sqrt C * ‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    simpa only [mul_pow, Real.sq_sqrt hC] using part
  rw [normalize, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.le] at gbound
  rw [div_mul_eq_mul_div₀, le_div_iff₀ hs, mul_comm ‖((D i)†) x‖]
  exact gbound

theorem mixed_defect_norm {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (D : Fin d → Q →L[ℂ] J) (G : Fin d → J →L[ℂ] Q)
    (normalize : ∀ i x, G i x = ((Real.sqrt ((k:ℝ)+1):ℝ):ℂ) • ((D i)†) x)
    (gradient : ∀ x : J, ∑ i : Fin d, ‖G i x‖^2 ≤ C * ‖x‖^2) (i j : Fin d) :
    ‖((D j)†).comp (D i)‖ ≤ C / ((k:ℝ)+1) := by
  have kj : 0 ≤ (k:ℝ)+1 := by positivity
  calc
    ‖((D j)†).comp (D i)‖ ≤ ‖(D j)†‖ * ‖D i‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖D j‖ * ‖D i‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ (Real.sqrt C / Real.sqrt ((k:ℝ)+1))^2 := by
      rw [sq]
      exact mul_le_mul (defect_norm hC k D G normalize gradient j)
        (defect_norm hC k D G normalize gradient i) (norm_nonneg _) (by positivity)
    _ = C / ((k:ℝ)+1) := by rw [div_pow, Real.sq_sqrt hC, Real.sq_sqrt kj]

def identityEntry (i j : Fin d) : V →L[ℂ] V :=
  if i = j then ContinuousLinearMap.id ℂ V else 0

/-- U includes the quotient slice isometrically in ambient degree k.
The free-shift commutator has the displayed normalized form. -/
def freeCompression (k : ℕ) (U : Q →ₗᵢ[ℂ] V) (M : Fin d → W →L[ℂ] V)
    (i j : Fin d) : Q →L[ℂ] Q :=
  ((1 / ((k:ℝ)+1) : ℝ) : ℂ) • (U.toContinuousLinearMap†).comp
    ((((M i).comp ((M j)†)) - identityEntry i j).comp U.toContinuousLinearMap)

theorem free_compression_norm (k : ℕ) (U : Q →ₗᵢ[ℂ] V) (M : Fin d → W →L[ℂ] V)
    (contractions : ∀ i, ‖M i‖ ≤ 1) (i j : Fin d) :
    ‖freeCompression k U M i j‖ ≤ 2 / ((k:ℝ)+1) := by
  let E := (M i).comp ((M j)†) - identityEntry i j
  have hI : ‖(identityEntry i j : V →L[ℂ] V)‖ ≤ 1 := by
    unfold identityEntry
    split
    · exact ContinuousLinearMap.norm_id_le
    · simp
  have hm : ‖(M i).comp ((M j)†)‖ ≤ 1 := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    simpa only [one_mul] using mul_le_mul (contractions i) (contractions j)
      (norm_nonneg _) zero_le_one
  have he : ‖E‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by linarith only [hm,hI])
  have heU : ‖E.comp U.toContinuousLinearMap‖ ≤ 2 := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    simpa only [mul_one] using mul_le_mul he U.norm_toContinuousLinearMap_le
      (norm_nonneg _) zero_le_two
  have hb : ‖(U.toContinuousLinearMap†).comp (E.comp U.toContinuousLinearMap)‖ ≤ 2 := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    simpa only [one_mul] using mul_le_mul U.norm_toContinuousLinearMap_le heU
      (norm_nonneg _) zero_le_one
  unfold freeCompression
  apply (ContinuousLinearMap.opNorm_smul_le _ _).trans
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (1/((k:ℝ)+1))*2 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- Combining the compression identity with the Fischer estimate gives
the paper's explicit numerator 2 + C, independent of k. -/
theorem commutator_norm {C : ℝ} (hC : 0 ≤ C) (k : ℕ) (U : Q →ₗᵢ[ℂ] V)
    (M : Fin d → W →L[ℂ] V) (D : Fin d → Q →L[ℂ] J) (G : Fin d → J →L[ℂ] Q)
    (contractions : ∀ i, ‖M i‖ ≤ 1)
    (normalize : ∀ i x, G i x = ((Real.sqrt ((k:ℝ)+1):ℝ):ℂ) • ((D i)†) x)
    (gradient : ∀ x : J, ∑ i : Fin d, ‖G i x‖^2 ≤ C * ‖x‖^2)
    (i j : Fin d) (K : Q →L[ℂ] Q)
    (factorization : K = freeCompression k U M i j + ((D j)†).comp (D i)) :
    ‖K‖ ≤ (2+C)/((k:ℝ)+1) := by
  rw [factorization, add_div]
  exact (norm_add_le _ _).trans <| add_le_add
    (free_compression_norm k U M contractions i j) (mixed_defect_norm hC k D G normalize gradient i j)

omit [CompleteSpace Q] in
theorem block_rank [FiniteDimensional ℂ Q] (K : Q →L[ℂ] Q) :
    Module.finrank ℂ (LinearMap.range K.toLinearMap) ≤ Module.finrank ℂ Q :=
  K.toLinearMap.finrank_range_le

section Compression
variable {X L P : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]

/-- If the ambient backward coordinates preserve the quotient core, the
product through the preceding quotient degree is the ambient product. -/
theorem preceding_product (R : L →ₗᵢ[ℂ] W) (A B : L →L[ℂ] Q) (F G : Q →L[ℂ] W)
    (hA : ∀ x, R (((A)†) x) = F x) (hB : ∀ x, R (((B)†) x) = G x) :
    A.comp (B†) = (F†).comp G := by
  ext x
  apply ext_inner_right ℂ
  intro y
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [← A.adjoint_inner_right, ← hA, ← hB, R.inner_map_map]

/-- Resolve the identity in the next ambient degree into quotient and
ideal projections. The two resulting products give the compressed and
defect contributions, respectively. -/
theorem next_product (E : P →L[ℂ] X) (H : J →L[ℂ] X)
    (resolution : ∀ z, E ((E†) z) + H ((H†) z) = z) (F G : Q →L[ℂ] X) :
    (F†).comp G = (((E†).comp F)†).comp ((E†).comp G)
      + (((H†).comp F)†).comp ((H†).comp G) := by
  ext x
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
  rw [← map_add, resolution]

/-- Restrict the ambient degree recurrence to the isometrically
embedded quotient. The forward ambient coordinates go from V to X. -/
theorem restrict_ambient_recurrence (k : ℕ) (U : Q →ₗᵢ[ℂ] V)
    (M : Fin d → W →L[ℂ] V) (N : Fin d → V →L[ℂ] X) (i j : Fin d)
    (recurrence : (M i).comp ((M j)†) - ((N j)†).comp (N i) =
      ((1 / ((k:ℝ)+1) : ℝ) : ℂ) • ((M i).comp ((M j)†) - identityEntry i j)) :
    ((((M i)†).comp U.toContinuousLinearMap)†).comp (((M j)†).comp U.toContinuousLinearMap)
      - (((N j).comp U.toContinuousLinearMap)†).comp ((N i).comp U.toContinuousLinearMap)
      = freeCompression k U M i j := by
  ext x
  have hx := congrArg (fun B : V →L[ℂ] V => (U.toContinuousLinearMap†) (B (U x))) recurrence
  simpa only [freeCompression, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_sub, map_smul] using hx

/-- The quotient commutator identity follows from backward invariance,
the next-degree orthogonal resolution, and the ambient shift identity. -/
theorem compression_factorization (k : ℕ) (U : Q →ₗᵢ[ℂ] V) (R : L →ₗᵢ[ℂ] W)
    (M : Fin d → W →L[ℂ] V) (A : Fin d → L →L[ℂ] Q) (T : Fin d → Q →L[ℂ] X)
    (E : P →L[ℂ] X) (H : J →L[ℂ] X)
    (invariance : ∀ i x, R (((A i)†) x) = ((M i)†) (U x))
    (resolution : ∀ z, E ((E†) z) + H ((H†) z) = z)
    (i j : Fin d)
    (ambient : ((((M i)†).comp U.toContinuousLinearMap)†).comp
      (((M j)†).comp U.toContinuousLinearMap) - ((T j)†).comp (T i)
      = freeCompression k U M i j) :
    (A i).comp ((A j)†) - (((E†).comp (T j))†).comp ((E†).comp (T i))
      = freeCompression k U M i j + (((H†).comp (T j))†).comp ((H†).comp (T i)) := by
  rw [preceding_product R (A i) (A j) (((M i)†).comp U.toContinuousLinearMap)
    (((M j)†).comp U.toContinuousLinearMap) (invariance i) (invariance j),
    ← ambient, next_product E H resolution (T j) (T i)]
  abel

/-- The block norm estimate for the commutator built from compressed
coordinates. Its hypotheses are all at the level of the ambient shifts,
the orthogonal splitting, and the projected gradient. -/
theorem quotient_commutator_norm {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (U : Q →ₗᵢ[ℂ] V) (R : L →ₗᵢ[ℂ] W)
    (M : Fin d → W →L[ℂ] V) (N : Fin d → V →L[ℂ] X) (A : Fin d → L →L[ℂ] Q)
    (E : P →L[ℂ] X) (H : J →L[ℂ] X) (G : Fin d → J →L[ℂ] Q)
    (contractions : ∀ i, ‖M i‖ ≤ 1)
    (invariance : ∀ i x, R (((A i)†) x) = ((M i)†) (U x))
    (resolution : ∀ z, E ((E†) z) + H ((H†) z) = z)
    (normalize : ∀ i x, G i x = ((Real.sqrt ((k:ℝ)+1) : ℝ) : ℂ) •
      ((((H†).comp ((N i).comp U.toContinuousLinearMap))†) x))
    (gradient : ∀ x : J, ∑ i : Fin d, ‖G i x‖^2 ≤ C * ‖x‖^2)
    (i j : Fin d)
    (recurrence : (M i).comp ((M j)†) - ((N j)†).comp (N i) =
      ((1 / ((k:ℝ)+1) : ℝ) : ℂ) • ((M i).comp ((M j)†) - identityEntry i j)) :
    ‖(A i).comp ((A j)†) -
      (((E†).comp ((N j).comp U.toContinuousLinearMap))†).comp
      ((E†).comp ((N i).comp U.toContinuousLinearMap))‖ ≤ (2+C)/((k:ℝ)+1) := by
  apply commutator_norm hC k U M (fun i => (H†).comp ((N i).comp U.toContinuousLinearMap))
    G contractions normalize gradient i j
  exact compression_factorization k U R M A (fun i => (N i).comp U.toContinuousLinearMap)
    E H invariance resolution i j (restrict_ambient_recurrence k U M N i j recurrence)

end Compression

end ADMath.BlockEstimate
