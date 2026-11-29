import ADMath.Adjoints
import ADMath.MonomialIdeals

/-! Concrete estimates on the homogeneous DA polynomial quotient. -/
noncomputable section
open scoped BigOperators
open MvPolynomial

namespace ADMath.PolynomialBlocks

variable {d n : ℕ} {I : Ideal (Poly d)}

private theorem total (a : Exponent d) : (∑ j : Fin d, a j) = a.degree := by
  classical
  exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.not_mem_support_iff.mp hi)).symm

private theorem weightOn {f : Poly d} (hf : f.IsHomogeneous n) {a : Exponent d}
    (ha : a ∈ f.support) : daWeight a = multiFactorial a / (n.factorial:ℝ) := by
  have h : a.degree = n := by simpa only [Finsupp.degree_eq_weight_one] using hf (mem_support_iff.mp ha)
  simp [daWeight, total, h]

theorem daNorm_nonneg (f : Poly d) : 0 ≤ daNorm f := Real.sqrt_nonneg _

theorem daNorm_sq (f : Poly d) :
    daNorm f ^ 2 = ∑ a ∈ f.support, Complex.normSq (coeff a f) * daWeight a :=
  Real.sq_sqrt (Finset.sum_nonneg fun a _ => mul_nonneg (Complex.normSq_nonneg _) (daWeight_pos a).le)

theorem fischerSq_eq {f : Poly d} (hf : f.IsHomogeneous n) :
    fischerSq f = daNorm f ^ 2 * n.factorial := by
  rw [daNorm_sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [weightOn hf ha]
  field_simp

theorem pair_self_norm (f : Poly d) : ‖daPair f f‖ = daNorm f ^ 2 := by
  rw [daPair_self, ← daNorm_sq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

theorem pair_bound (f g : Poly d) : ‖daPair f g‖ ≤ daNorm f * daNorm g := by
  letI : InnerProductSpace.Core ℂ (Poly d) := polyDAInner d
  letI : NormedAddCommGroup (Poly d) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ (Poly d) := InnerProductSpace.ofCore (polyDAInner d)
  have hn (p : Poly d) : ‖p‖ = daNorm p := by
    change Real.sqrt ((daPair p p).re) = _
    rw [daPair_self, Complex.ofReal_re]
    rfl
  rw [← hn f, ← hn g, mul_comm]
  exact norm_inner_le_norm g f

theorem coordinate_contract (i : Fin d) (f : Poly d) : daNorm (X i * f) ≤ daNorm f := by
  classical
  apply (sq_le_sq₀ (daNorm_nonneg _) (daNorm_nonneg _)).mp
  simp only [daNorm_sq, support_X_mul, Finset.sum_map, addLeftEmbedding_apply, coeff_X_mul]
  apply Finset.sum_le_sum
  intro a _
  rw [step_weight]
  apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
  apply mul_le_of_le_one_right (daWeight_pos a).le
  unfold stepRatio
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast Nat.add_le_add_right ((total a).symm ▸ Finsupp.le_degree i a) 1

theorem backward_contract (i : Fin d) (f : Poly d) : daNorm (backward i f) ≤ daNorm f := by
  have h : daNorm (backward i f)^2 ≤ daNorm (backward i f) * daNorm f := by
    calc
      _ = ‖daPair (X i * backward i f) f‖ := by rw [daPair_coordinate_backward, pair_self_norm]
      _ ≤ _ := (pair_bound _ _).trans
        (mul_le_mul_of_nonneg_right (coordinate_contract _ _) (daNorm_nonneg f))
  by_cases hz : daNorm (backward i f) = 0
  · simp [hz, daNorm_nonneg]
  · exact le_of_mul_le_mul_left (by simpa [sq] using h) (lt_of_le_of_ne (daNorm_nonneg _) (Ne.symm hz))

theorem derivative_eq_scaled_backward (i : Fin d) {f : Poly d} (hf : f.IsHomogeneous n) :
    pderiv i f = (n:ℂ) • backward i f := by
  classical
  ext a
  rw [MonomialIdeals.coeff_derivative, coeff_smul, backward_coeff, add_comm a (Finsupp.single i 1)]
  by_cases hz : coeff (Finsupp.single i 1 + a) f = 0
  · simp [hz]
  have hdeg : (Finsupp.single i 1 + a).degree = n := by
    simpa only [Finsupp.degree_eq_weight_one] using hf hz
  rw [Finsupp.degree_add, Finsupp.degree_single, add_comm 1, ← total] at hdeg
  unfold stepRatio
  push_cast
  rw [← hdeg, Nat.cast_add, Nat.cast_one]
  push_cast
  simp only [smul_eq_mul]
  have den : (∑ j : Fin d, (a j : ℂ)) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (∑ j, a j)
  field_simp [den]
  ring

theorem free_recurrence (i j : Fin d) {f : Poly d} (hf : f.IsHomogeneous n) :
    (((n+1:ℕ):ℂ)) • (X i * backward j f - backward j (X i * f)) =
      X i * backward j f - (if j = i then f else 0) := by
  have hxf : (X i * f).IsHomogeneous (n+1) :=
    Nat.add_comm 1 n ▸ (isHomogeneous_X (R := ℂ) i).mul hf
  rw [smul_sub, ← derivative_eq_scaled_backward j hxf, pderiv_mul,
    derivative_eq_scaled_backward j hf, mul_smul_comm, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  by_cases h : j = i
  · subst j
    simp only [pderiv_X_self, one_mul, if_true]
    abel
  · simp only [pderiv_X_of_ne (Ne.symm h), zero_mul, zero_add, if_neg h]
    abel

theorem pair_smul_right (f g : Poly d) (r : ℂ) :
    daPair f (r • g) = star r * daPair f g := by
  classical
  simp [daPair, coeff_smul, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem pair_smul_left (f g : Poly d) (r : ℂ) :
    daPair (r • f) g = r * daPair f g := by
  rw [← daPair_conj_swap, pair_smul_right, map_mul, daPair_conj_swap]
  simp

theorem pair_sub_right (f g h : Poly d) :
    daPair f (g-h) = daPair f g - daPair f h := by
  rw [← daPair_conj_swap, daPair_sub_left, map_sub, daPair_conj_swap, daPair_conj_swap]

theorem adjoint_reverse (i : Fin d) (f g : Poly d) :
    daPair (backward i f) g = daPair f (X i * g) := by
  rw [← daPair_conj_swap, ← daPair_coordinate_backward, daPair_conj_swap]

def defect (R : Fin d → Poly d → Poly d) (i : Fin d) (f : Poly d) : Poly d :=
  X i * f - R i f

private theorem defect_homogeneous {R : Fin d → Poly d → Poly d}
    (hI : GradedIdeal I) (hR : RepresentsCompression I R) {f : Poly d}
    (hf : InQuotientCore I f) (hdeg : f.IsHomogeneous n) (i : Fin d) :
    (defect R i f).IsHomogeneous (n+1) := by
  have hx : (X i * f).IsHomogeneous (n+1) :=
    Nat.add_comm 1 n ▸ (isHomogeneous_X (R := ℂ) i).mul hdeg
  obtain ⟨q, hq, hqc, hqI⟩ := homogeneous_core_representative hI hx
  have heq : R i f = q := quotient_rep_unique (hR i f hf).1 hqc (hR i f hf).2 hqI
  unfold defect
  rw [heq]
  exact hx.sub hq

private theorem single_energy {v : Fin d → Poly d} (i : Fin d) :
    fischerSq (v i) ≤ ∑ j : Fin d, fischerSq (v j) := by
  apply Finset.single_le_sum (f := fun j : Fin d => fischerSq (v j)) _ (Finset.mem_univ i)
  intro j _
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)

private theorem witness_bound {C : ℝ} (hC : 0 ≤ C) {h : Poly d} (hh : h.IsHomogeneous (n+1))
    {v : Fin d → Poly d} (hv : ∀ i, v i ∈ I ∧ (v i).IsHomogeneous n)
    (estimate : (∑ i, fischerSq (pderiv i h - v i)) ≤ C * fischerSq h)
    {f : Poly d} (hf : InQuotientCore I f) (i : Fin d) :
    ‖daPair f (backward i h)‖ ≤ Real.sqrt (C/((n:ℝ)+1)) * daNorm f * daNorm h := by
  have hnorm : daNorm (pderiv i h - v i)^2 ≤ C * ((n:ℝ)+1) * daNorm h^2 := by
    have p := (single_energy (v := fun j => pderiv j h - v j) i).trans estimate
    have hd : (pderiv i h - v i).IsHomogeneous n := by
      apply IsHomogeneous.sub _ (hv i).2
      simpa using hh.pderiv (i := i)
    rw [fischerSq_eq hd, fischerSq_eq hh, Nat.factorial_succ] at p
    push_cast at p
    have hfpos : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    apply le_of_mul_le_mul_right (a := (n.factorial:ℝ)) _ hfpos
    convert p using 1
    ring
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hbound : daNorm (pderiv i h - v i) ≤ ((n:ℝ)+1) * Real.sqrt (C/((n:ℝ)+1)) * daNorm h := by
    apply (sq_le_sq₀ (daNorm_nonneg _) (mul_nonneg (mul_nonneg hn.le (Real.sqrt_nonneg _)) (daNorm_nonneg _))).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hC hn.le)]
    convert hnorm using 1
    field_simp
    ring
  have pair : daPair f (pderiv i h - v i) = (((n:ℝ)+1:ℝ):ℂ) * daPair f (backward i h) := by
    rw [pair_sub_right, hf _ (hv i).1, sub_zero, derivative_eq_scaled_backward i hh, pair_smul_right]
    simp
  have hpair := pair_bound f (pderiv i h - v i)
  rw [pair, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn] at hpair
  apply le_of_mul_le_mul_left (a := (n:ℝ)+1) _ hn
  exact hpair.trans ((mul_le_mul_of_nonneg_left hbound (daNorm_nonneg f)).trans_eq (by ring))

/-- The polynomial defect Xᵢ f − Rᵢ f has norm O(1/√(n+1)).
The single analytic premise is the manuscript's explicit gradient estimate. -/
theorem defect_bound_of_gradient (hI : GradedIdeal I) {R : Fin d → Poly d → Poly d}
    (hR : RepresentsCompression I R) (grad : GradientEstimate I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (f : Poly d), f.IsHomogeneous n → InQuotientCore I f →
      ∀ i, daNorm (defect R i f) ≤ Real.sqrt (C/((n:ℝ)+1)) * daNorm f := by
  obtain ⟨C, hC, solve⟩ := grad
  refine ⟨C, hC, ?_⟩
  intro n f hdeg hf i
  let h := defect R i f
  have hmem : h ∈ I := (hR i f hf).2
  have hh : h.IsHomogeneous (n+1) := defect_homogeneous hI hR hf hdeg i
  obtain ⟨v,hv,he⟩ := solve n h hmem hh
  have self : daPair h h = daPair f (backward i h) := by
    change daPair (X i * f - R i f) h = _
    rw [daPair_sub_left, (hR i f hf).1 _ hmem, sub_zero, daPair_coordinate_backward]
  have bound := witness_bound hC hh hv he hf i
  rw [← self, pair_self_norm, sq] at bound
  by_cases hz : daNorm h = 0
  · change daNorm h ≤ _
    rw [hz]
    exact mul_nonneg (Real.sqrt_nonneg _) (daNorm_nonneg _)
  · exact le_of_mul_le_mul_right bound (lt_of_le_of_ne (daNorm_nonneg _) (Ne.symm hz))

/-- The uncompressed commutator form of the standard polynomial shift. -/
def freeForm (i j : Fin d) (f g : Poly d) : ℂ :=
  daPair (backward j f) (backward i g) - daPair (X i * f) (X j * g)

theorem free_form_bound (i j : Fin d) {f : Poly d} (hf : f.IsHomogeneous n) (g : Poly d) :
    ‖freeForm i j f g‖ ≤ (2/((n:ℝ)+1)) * daNorm f * daNorm g := by
  have hrec := congrArg (fun z : Poly d => daPair z g) (free_recurrence i j hf)
  dsimp only at hrec
  have hscalar : ((n:ℝ)+1:ℝ) * ‖freeForm i j f g‖ =
      ‖daPair (X i * backward j f) g - daPair (if j=i then f else 0) g‖ := by
    simp only [pair_smul_left, daPair_sub_left] at hrec
    have hform : daPair (X i * backward j f) g - daPair (backward j (X i * f)) g =
        freeForm i j f g := by
      rw [daPair_coordinate_backward i, adjoint_reverse j (X i * f) g]
      rfl
    rw [← hrec, hform, norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  have first : ‖daPair (X i * backward j f) g‖ ≤ daNorm f * daNorm g :=
    (pair_bound _ _).trans (mul_le_mul_of_nonneg_right
      ((coordinate_contract _ _).trans (backward_contract _ _)) (daNorm_nonneg _))
  have second : ‖daPair (if j=i then f else 0) g‖ ≤ daNorm f * daNorm g := by
    split
    · exact pair_bound _ _
    · simpa [daPair] using mul_nonneg (daNorm_nonneg f) (daNorm_nonneg g)
  have hn : 0 < (n:ℝ)+1 := by positivity
  apply le_of_mul_le_mul_left (a := (n:ℝ)+1) _ hn
  rw [hscalar]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ daNorm f * daNorm g + daNorm f * daNorm g := add_le_add first second
    _ = _ := by field_simp; ring

theorem form_splitting {R : Fin d → Poly d → Poly d} (hR : RepresentsCompression I R)
    {f g : Poly d} (hf : InQuotientCore I f) (hg : InQuotientCore I g) (i j : Fin d) :
    commutatorForm R i j f g = freeForm i j f g + daPair (defect R i f) (defect R j g) := by
  have hi : daPair (R i f) (defect R j g) = 0 := (hR i f hf).1 _ (hR j g hg).2
  have hj : daPair (defect R i f) (R j g) = 0 := by
    rw [← daPair_conj_swap, (hR j g hg).1 (defect R i f) (hR i f hf).2, map_zero]
  have decomp : daPair (defect R i f) (defect R j g) =
      daPair (X i * f) (X j * g) - daPair (R i f) (R j g) := by
    change daPair (defect R i f) (X j * g - R j g) = _
    rw [pair_sub_right, hj, sub_zero]
    change daPair (X i * f - R i f) (X j * g) = _
    rw [daPair_sub_left]
    change daPair (R i f) (X j * g - R j g) = 0 at hi
    rw [pair_sub_right, sub_eq_zero] at hi
    rw [hi]
  rw [decomp]
  unfold commutatorForm freeForm
  abel

/-- Degree-block bound for the **actual** polynomial quotient. The only
extra premise beyond gradedness and the defining property of a compression
is the projected Fischer gradient estimate of the manuscript. -/
theorem homogeneous_commutator_bound (hI : GradedIdeal I) {R : Fin d → Poly d → Poly d}
    (hR : RepresentsCompression I R) (grad : GradientEstimate I) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n (i j : Fin d) (f g : Poly d),
      f.IsHomogeneous n → g.IsHomogeneous n → InQuotientCore I f → InQuotientCore I g →
      ‖commutatorForm R i j f g‖ ≤ B/((n:ℝ)+1) * daNorm f * daNorm g := by
  obtain ⟨C,hC,hd⟩ := defect_bound_of_gradient hI hR grad
  refine ⟨2+C, by linarith, ?_⟩
  intro n i j f g hfn hgn hf hg
  have bound := (pair_bound (defect R i f) (defect R j g)).trans
    (mul_le_mul (hd n f hfn hf i) (hd n g hgn hg j) (daNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (daNorm_nonneg f)))
  rw [form_splitting hR hf hg i j]
  apply (norm_add_le _ _).trans
  apply (add_le_add (free_form_bound i j hfn g) bound).trans
  have he : Real.sqrt (C/((n:ℝ)+1))^2 = C/((n:ℝ)+1) := Real.sq_sqrt (div_nonneg hC (by positivity))
  rw [add_div]
  calc
    _ = (2/((n:ℝ)+1) + (Real.sqrt (C/((n:ℝ)+1)))^2) * daNorm f * daNorm g := by ring
    _ ≤ _ := by rw [he]

#print axioms coordinate_contract
#print axioms derivative_eq_scaled_backward
#print axioms free_recurrence
#print axioms defect_bound_of_gradient
#print axioms homogeneous_commutator_bound

end ADMath.PolynomialBlocks
