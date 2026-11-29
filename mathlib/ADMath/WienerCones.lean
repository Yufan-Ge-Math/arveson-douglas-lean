import ADMath.Remainder
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Coefficient estimates for the power-series splitting in Lemma 3.4. We
store a series as its coefficients multiplied by the positive polyradius
weights. In these coordinates the complete weighted Wiener space is ℓ¹. -/

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ADMath.WienerCones

abbrev One (ι : Type*) := lp (fun _ : ι => ℂ) 1
abbrev Exp (s : ℕ) := Fin s → ℕ
abbrev Index (s r : ℕ) := Exp s × Fin r

theorem norm_one {ι : Type*} (f : One ι) : ‖f‖ = ∑' i, ‖f i‖ := by
  simpa using lp.norm_eq_tsum_rpow (p := 1) (by simp) f

theorem summable_norm {ι : Type*} (f : One ι) : Summable (fun i => ‖f i‖) := by
  simpa using (lp.memℓp f).summable (by simp)

def weight {s r : ℕ} (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (i : Index s r) : ℝ :=
  (∏ l, ρ l ^ i.1 l) * κ i.2

theorem weight_pos {s r : ℕ} {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (i : Index s r) :
    0 < weight ρ κ i := mul_pos (Finset.prod_pos (fun l _ => pow_pos (hρ l) _)) (hκ i.2)

def shift {s r : ℕ} (δ : Exp s) (i : Index s r) : Index s r := (i.1 + δ, i.2)

theorem weight_shift {s r : ℕ} (ρ : Fin s → ℝ) (κ : Fin r → ℝ)
    (δ : Exp s) (i : Index s r) :
    weight ρ κ (shift δ i) = weight ρ κ i * ∏ l, ρ l ^ δ l := by
  simp only [weight, shift, Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ring

def coeff {s r : ℕ} (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (f : One (Index s r))
    (i : Index s r) : ℂ := f i / (weight ρ κ i : ℂ)

theorem norm_weighted {s r : ℕ} {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (f : One (Index s r)) :
    ‖f‖ = ∑' i, ‖coeff ρ κ f i‖ * weight ρ κ i := by
  rw [norm_one]
  apply tsum_congr
  intro i
  have hi := weight_pos hρ hκ i
  simp [coeff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hi, hi.ne']

def dividesIndex {s r : ℕ} (a i : Index s r) : Prop := a.2 = i.2 ∧ a.1 ≤ i.1

/-- The first cone in the chosen ordering. The value none marks the remainder. -/
def owner {s r n : ℕ} (m : Fin n → Index s r) (i : Index s r) : Option (Fin n) := by
  classical
  let c := Finset.univ.filter (fun j => dividesIndex (m j) i)
  exact if h : c.Nonempty then some (c.min' h) else none

theorem owner_divides {s r n : ℕ} {m : Fin n → Index s r} {i : Index s r} {j : Fin n}
    (h : owner m i = some j) : dividesIndex (m j) i := by
  classical
  unfold owner at h
  dsimp only at h
  split at h
  next hn =>
    injection h with hj
    subst j
    exact (Finset.mem_filter.mp ((Finset.univ.filter (fun k => dividesIndex (m k) i)).min'_mem hn)).2
  next => contradiction

theorem owner_none_iff {s r n : ℕ} (m : Fin n → Index s r) (i : Index s r) :
    owner m i = none ↔ ∀ j, ¬dividesIndex (m j) i := by
  classical
  simp [owner, Finset.filter_nonempty_iff]

def piece {ι τ : Type*} [DecidableEq τ] (b : ι → τ) (j : τ) (f : One ι) : One ι :=
  ⟨fun i => if b i = j then f i else 0, by
    apply (memℓp_gen_iff (p := 1) (by simp)).2
    simp only [ENNReal.toReal_one, Real.rpow_one]
    apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _ (summable_norm f)
    intro i
    split <;> simp⟩

theorem piece_norm_sum {ι τ : Type*} [Fintype τ] [DecidableEq τ] (b : ι → τ) (f : One ι) :
    ∑ j, ‖piece b j f‖ = ‖f‖ := by
  simp_rw [norm_one]
  rw [← Summable.tsum_finsetSum (f := fun j i => ‖piece b j f i‖)
    (fun j _ => summable_norm (piece b j f))]
  apply tsum_congr
  intro i
  change ∑ j, ‖if b i = j then f i else 0‖ = ‖f i‖
  simp [apply_ite]

section Matrix
variable {ι : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem columnSeries {C : ℝ} {v : ι → F} (hv : ∀ i, ‖v i‖ ≤ C) (f : One ι) :
    Summable (fun i => ‖f i • v i‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((summable_norm f).mul_right C)
  intro i
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)

omit [CompleteSpace F] in
private theorem columnBound {C : ℝ} {v : ι → F} (hv : ∀ i, ‖v i‖ ≤ C) (f : One ι) :
    ‖∑' i, f i • v i‖ ≤ C * ‖f‖ := by
  calc
    _ ≤ ∑' i, ‖f i • v i‖ := norm_tsum_le_tsum_norm (columnSeries hv f)
    _ ≤ ∑' i, ‖f i‖ * C := (columnSeries hv f).tsum_le_tsum (fun i => by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)) ((summable_norm f).mul_right C)
    _ = _ := by rw [tsum_mul_right, ← norm_one, mul_comm]

def columns {C : ℝ} (v : ι → F) (hv : ∀ i, ‖v i‖ ≤ C) : One ι →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun f => ∑' i, f i • v i
      map_add' := fun f g => by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact ((columnSeries hv f).of_norm).tsum_add (columnSeries hv g).of_norm
      map_smul' := fun a f => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (columnSeries hv f).of_norm.tsum_const_smul a } C (columnBound hv)

theorem columns_norm {C : ℝ} (hC : 0 ≤ C) (v : ι → F) (hv : ∀ i, ‖v i‖ ≤ C) :
    ‖columns v hv‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC _

theorem columns_single [DecidableEq ι] {C : ℝ} (v : ι → F) (hv : ∀ i, ‖v i‖ ≤ C)
    (i : ι) (a : ℂ) : columns v hv (lp.single 1 i a) = a • v i := by
  change (∑' j, (lp.single (E := fun _ : ι => ℂ) 1 i a) j • v j) = a • v i
  rw [tsum_eq_single i, lp.single_apply_self]
  intro j h
  rw [lp.single_apply_ne _ _ _ h, zero_smul]

end Matrix

section Tails
variable {s r n : ℕ}

def mass (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (p : Index s r →₀ ℂ) : ℝ :=
  ∑ b ∈ p.support, ‖p b‖ * weight ρ κ b

/-- Replace the leading monomial by its polynomial tail and multiply by
the residual monomial with exponent δ. The L¹ column acts on amplitudes
already scaled by the input weight. -/
def shiftedTail (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (m : Index s r)
    (p : Index s r →₀ ℂ) (δ : Exp s) : One (Index s r) :=
  ∑ b ∈ p.support, lp.single 1 (shift δ b)
    (p b * ((weight ρ κ b / weight ρ κ m : ℝ) : ℂ))

theorem shiftedTail_norm {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (m : Index s r)
    (p : Index s r →₀ ℂ) (δ : Exp s) :
    ‖shiftedTail ρ κ m p δ‖ ≤ mass ρ κ p / weight ρ κ m := by
  apply (norm_sum_le _ _).trans
  unfold mass
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro b _
  rw [lp.norm_single (by norm_num), norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (weight_pos hρ hκ b) (weight_pos hρ hκ m)), mul_div_assoc]

def tailColumn (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (m : Fin n → Index s r)
    (p : Fin n → Index s r →₀ ℂ) (i : Index s r) : One (Index s r) :=
  match owner m i with
  | none => 0
  | some j => shiftedTail ρ κ (m j) (p j) (i.1 - (m j).1)

theorem tailColumn_norm {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (m : Fin n → Index s r)
    (p : Fin n → Index s r →₀ ℂ) {C : ℝ} (hC : 0 ≤ C)
    (small : ∀ j, mass ρ κ (p j) ≤ C * weight ρ κ (m j)) (i : Index s r) :
    ‖tailColumn ρ κ m p i‖ ≤ C := by
  unfold tailColumn
  cases owner m i with
  | none => simpa using hC
  | some j =>
    exact (shiftedTail_norm hρ hκ _ _ _).trans ((div_le_iff₀ (weight_pos hρ hκ _)).2 (small j))

/-- The matrix of the genuine substitution acts boundedly on the complete
weighted Wiener space, including on infinite, absolutely summable series. -/
def errorOperator {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (m : Fin n → Index s r)
    (p : Fin n → Index s r →₀ ℂ) {C : ℝ} (hC : 0 ≤ C)
    (small : ∀ j, mass ρ κ (p j) ≤ C * weight ρ κ (m j)) :
    One (Index s r) →L[ℂ] One (Index s r) :=
  columns (tailColumn ρ κ m p) (tailColumn_norm hρ hκ m p hC small)

theorem errorOperator_norm {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (m : Fin n → Index s r)
    (p : Fin n → Index s r →₀ ℂ) {C : ℝ} (hC : 0 ≤ C)
    (small : ∀ j, mass ρ κ (p j) ≤ C * weight ρ κ (m j)) :
    ‖errorOperator hρ hκ m p hC small‖ ≤ C := columns_norm hC _ _

def monomial (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (i : Index s r) (c : ℂ) : One (Index s r) :=
  lp.single 1 i (c * (weight ρ κ i : ℂ))

def coeffCLM (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (i : Index s r) : One (Index s r) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => coeff ρ κ f i
      map_add' := fun f g => by simp [coeff, add_div]
      map_smul' := fun c f => by simp [coeff, mul_div_assoc] }
    (1 / ‖(weight ρ κ i : ℂ)‖) (fun f => by
      change ‖f i / (weight ρ κ i : ℂ)‖ ≤ 1 / ‖(weight ρ κ i : ℂ)‖ * ‖f‖
      rw [norm_div, div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) f i) (norm_nonneg _))

theorem coeff_monomial {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (i b : Index s r) (c : ℂ) :
    coeff ρ κ (monomial ρ κ i c) b = if b = i then c else 0 := by
  classical
  by_cases h : b=i
  · subst b
    have hn : (weight ρ κ i : ℂ) ≠ 0 := by exact_mod_cast (weight_pos hρ hκ i).ne'
    simp [coeff, monomial, hn]
  · simp [coeff, monomial, Pi.single_eq_of_ne h, h]

private theorem shift_eq_of_divides {a i : Index s r} (h : dividesIndex a i) :
    shift (i.1 - a.1) a = i := by
  apply Prod.ext
  swap
  · exact h.1
  funext l
  change a.1 l + (i.1 l - a.1 l) = i.1 l
  exact Nat.add_sub_of_le (h.2 l)

theorem errorOperator_monomial {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (m : Fin n → Index s r)
    (p : Fin n → Index s r →₀ ℂ) {C : ℝ} (hC : 0 ≤ C)
    (small : ∀ j, mass ρ κ (p j) ≤ C * weight ρ κ (m j))
    (i : Index s r) (j : Fin n) (assigned : owner m i = some j) :
    errorOperator hρ hκ m p hC small (monomial ρ κ i 1) =
      ∑ b ∈ (p j).support, monomial ρ κ (shift (i.1 - (m j).1) b) (p j b) := by
  classical
  unfold errorOperator monomial
  rw [columns_single, tailColumn, assigned, one_mul]
  dsimp only
  unfold shiftedTail
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← lp.single_smul, smul_eq_mul, weight_shift]
  congr 1
  have hin := congrArg (weight ρ κ) (shift_eq_of_divides (owner_divides assigned))
  rw [weight_shift] at hin
  rw [← hin]
  push_cast
  have hne : ((weight ρ κ (m j) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (weight_pos hρ hκ _).ne'
  field_simp
  ring

end Tails

section Division
variable {s r n : ℕ}

theorem maps_ext_single {ι F : Type*} [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B : One ι →L[ℂ] F}
    (h : ∀ i c, A (lp.single 1 i c) = B (lp.single 1 i c)) : A = B := by
  apply lp.ext_continuousLinearMap (by norm_num : (1:ℝ≥0∞) ≠ ⊤)
  intro i
  apply ContinuousLinearMap.ext
  exact h i

/-- The residual subspace has zero coefficient on every leading cone. -/
def offCones (m : Fin n → Index s r) : Submodule ℂ (One (Index s r)) where
  carrier := {f | ∀ i, owner m i ≠ none → f i = 0}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg i hi; simp [hf i hi, hg i hi]
  smul_mem' := by intro c f hf i hi; simp [hf i hi]

def remainderProjection (m : Fin n → Index s r) : One (Index s r) →L[ℂ] One (Index s r) :=
  LinearMap.mkContinuous
    { toFun := piece (owner m) none
      map_add' := fun f g => by
        apply lp.ext; funext i
        change (if owner m i = none then f i + g i else 0) =
          (if owner m i = none then f i else 0) + (if owner m i = none then g i else 0)
        split <;> simp_all
      map_smul' := fun c f => by
        apply lp.ext; funext i
        by_cases h : owner m i = none <;> simp [piece, h, lp.coeFn_smul, Pi.smul_apply] }
    1 (fun f => by
      rw [one_mul, ← piece_norm_sum (owner m) f]
      exact Finset.single_le_sum (fun j _ => norm_nonneg (piece (owner m) j f)) (Finset.mem_univ none))

theorem remainder_offCones (m : Fin n → Index s r) (f : One (Index s r)) :
    remainderProjection m f ∈ offCones m := by
  intro i hi
  change (if owner m i = none then f i else 0) = 0
  simp [hi]

theorem remainder_single (m : Fin n → Index s r) (i : Index s r) (c : ℂ) :
    remainderProjection m (lp.single 1 i c) =
      if owner m i = none then lp.single 1 i c else 0 := by
  classical
  apply lp.ext; funext k
  change (if owner m k = none then (lp.single (E := fun _ : Index s r => ℂ) 1 i c) k else 0) = _
  by_cases hk : k=i
  · subst k; split <;> simp_all
  · rw [lp.single_apply_ne _ _ _ hk]
    split <;> split <;> simp [Pi.single_eq_of_ne hk]

def quotientColumn (m : Fin n → Index s r) (i : Index s r) : One (Index s n) :=
  match owner m i with
  | none => 0
  | some j => lp.single 1 (i.1-(m j).1, j) 1

theorem quotientColumn_norm (m : Fin n → Index s r) (i : Index s r) :
    ‖quotientColumn m i‖ ≤ 1 := by
  unfold quotientColumn; cases owner m i <;> simp [lp.norm_single (by norm_num : 0 < (1:ℝ≥0∞))]

/-- Coefficients for the actual quotient A_j f, normalized by the weight
of the leading monomial m_j in the j-th component. -/
def quotientMap (m : Fin n → Index s r) : One (Index s r) →L[ℂ] One (Index s n) :=
  columns _ (quotientColumn_norm m)

theorem quotientMap_norm (m : Fin n → Index s r) : ‖quotientMap m‖ ≤ 1 :=
  columns_norm zero_le_one _ _

def generatorColumn (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (m : Fin n → Index s r)
    (p : Fin n → Index s r →₀ ℂ) (a : Index s n) : One (Index s r) :=
  lp.single 1 (shift a.1 (m a.2)) 1 + shiftedTail ρ κ (m a.2) (p a.2) a.1

theorem generatorColumn_norm {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (m : Fin n → Index s r)
    (p : Fin n → Index s r →₀ ℂ) {C : ℝ}
    (small : ∀ j, mass ρ κ (p j) ≤ C * weight ρ κ (m j)) (a : Index s n) :
    ‖generatorColumn ρ κ m p a‖ ≤ 1+C := by
  apply (norm_add_le _ _).trans
  apply add_le_add
  · simp [lp.norm_single (by norm_num : 0 < (1:ℝ≥0∞))]
  · exact (shiftedTail_norm hρ hκ _ _ _).trans ((div_le_iff₀ (weight_pos hρ hκ _)).2 (small _))

def generatorMap {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (m : Fin n → Index s r)
    (p : Fin n → Index s r →₀ ℂ) {C : ℝ}
    (small : ∀ j, mass ρ κ (p j) ≤ C * weight ρ κ (m j)) :
    One (Index s n) →L[ℂ] One (Index s r) := columns _ (generatorColumn_norm hρ hκ m p small)

theorem generatorMap_monomial {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (m : Fin n → Index s r)
    (p : Fin n → Index s r →₀ ℂ) {C : ℝ}
    (small : ∀ j, mass ρ κ (p j) ≤ C * weight ρ κ (m j))
    (δ : Exp s) (j : Fin n) (c : ℂ) :
    generatorMap hρ hκ m p small (monomial ρ (fun k => weight ρ κ (m k)) (δ,j) c) =
      monomial ρ κ (shift δ (m j)) c +
      ∑ b ∈ (p j).support, monomial ρ κ (shift δ b) (c * p j b) := by
  classical
  unfold generatorMap monomial
  rw [columns_single, generatorColumn, smul_add]
  dsimp only
  apply congrArg₂ (· + ·)
  · rw [← lp.single_smul, smul_eq_mul, mul_one, weight_shift]
    congr 2
    unfold weight
    ring
  · unfold shiftedTail
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [← lp.single_smul, smul_eq_mul, weight_shift]
    congr 1
    change (c * (((∏ l, ρ l ^ δ l) * weight ρ κ (m j) : ℝ) : ℂ)) *
      (p j b * ((weight ρ κ b / weight ρ κ (m j) : ℝ) : ℂ)) = _
    push_cast
    have hne : ((weight ρ κ (m j) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (weight_pos hρ hκ _).ne'
    field_simp
    ring

theorem split_identity {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (m : Fin n → Index s r)
    (p : Fin n → Index s r →₀ ℂ) {C : ℝ} (hC : 0 ≤ C)
    (small : ∀ j, mass ρ κ (p j) ≤ C * weight ρ κ (m j)) (x : One (Index s r)) :
    x + errorOperator hρ hκ m p hC small x =
      generatorMap hρ hκ m p small (quotientMap m x) + remainderProjection m x := by
  classical
  let G := generatorMap hρ hκ m p small
  let E := errorOperator hρ hκ m p hC small
  have maps : ContinuousLinearMap.id ℂ (One (Index s r)) + E =
      G.comp (quotientMap m) + remainderProjection m := by
    apply maps_ext_single
    intro i c
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      E, errorOperator, quotientMap, columns_single, remainder_single]
    cases hi : owner m i with
    | none => simp [tailColumn, quotientColumn, hi]
    | some j =>
      have hs := shift_eq_of_divides (owner_divides hi)
      simp [tailColumn, quotientColumn, hi, G, generatorMap, map_smul, columns_single,
        generatorColumn, hs, smul_add, ← lp.single_smul]
  exact congrArg (fun B : One (Index s r) →L[ℂ] One (Index s r) => B x) maps

/-- Completed weighted series division. For a formal image subspace M,
the algebraic inputs say that generator multiples lie in M, and no
nonzero element of M can be supported off its initial diagrams. -/
theorem bounded_generator_division {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (m : Fin n → Index s r)
    (p : Fin n → Index s r →₀ ℂ)
    (small : ∀ j, mass ρ κ (p j) ≤ (1/2:ℝ) * weight ρ κ (m j))
    (M : Submodule ℂ (One (Index s r)))
    (inM : ∀ u, generatorMap hρ hκ m p small u ∈ M)
    (initial : Disjoint M (offCones m)) :
    ∃ S : One (Index s r) →L[ℂ] One (Index s n),
      (∀ f ∈ M, generatorMap hρ hκ m p small (S f) = f) ∧
      (∀ f, ‖S f‖ ≤ 2 * ‖f‖) ∧ IsClosed (M : Set (One (Index s r))) := by
  obtain ⟨S, hS, bound, _, closed⟩ :=
    ADMath.split_remainder M (offCones m) (generatorMap hρ hκ m p small) (quotientMap m)
      (remainderProjection m) (errorOperator hρ hκ m p (by norm_num) small)
      (errorOperator_norm hρ hκ m p (by norm_num) small)
      (split_identity hρ hκ m p (by norm_num) small) inM (remainder_offCones m) initial
  refine ⟨S, hS, fun f => (bound f).trans ?_, closed⟩
  have h := mul_le_mul_of_nonneg_left (quotientMap_norm m) (by norm_num : 0 ≤ (2:ℝ))
  simpa using mul_le_mul_of_nonneg_right h (norm_nonneg f)

end Division

section PolynomialMatrix
variable {s r n : ℕ}

def polynomialColumn (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (τ : Fin n → ℝ)
    (P : Fin n → Index s r →₀ ℂ) (a : Index s n) : One (Index s r) :=
  ∑ b ∈ (P a.2).support, lp.single 1 (shift a.1 b) (P a.2 b * ((weight ρ κ b / τ a.2 : ℝ) : ℂ))

theorem mass_nonneg {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (p : Index s r →₀ ℂ) : 0 ≤ mass ρ κ p :=
  Finset.sum_nonneg (fun b _ => mul_nonneg (norm_nonneg _) (weight_pos hρ hκ b).le)

theorem polynomialColumn_norm {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin n → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (hτ : ∀ j, 0 < τ j)
    (P : Fin n → Index s r →₀ ℂ) (a : Index s n) :
    ‖polynomialColumn ρ κ τ P a‖ ≤ ∑ j, mass ρ κ (P j) / τ j := by
  calc
    _ ≤ ∑ b ∈ (P a.2).support, ‖lp.single (E := fun _ : Index s r => ℂ) 1 (shift a.1 b)
          (P a.2 b * ((weight ρ κ b / τ a.2 : ℝ) : ℂ))‖ := norm_sum_le _ _
    _ = mass ρ κ (P a.2) / τ a.2 := by
      unfold mass
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro b _
      rw [lp.norm_single (by norm_num), norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (weight_pos hρ hκ b) (hτ _)), mul_div_assoc]
    _ ≤ _ := Finset.single_le_sum (fun j _ => div_nonneg (mass_nonneg hρ hκ _) (hτ j).le)
      (Finset.mem_univ a.2)

/-- Multiplication by an arbitrary polynomial matrix P, specified by
its finitely supported columns. Source and target component weights
may differ; the polyradii are shared. -/
def polynomialMap {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin n → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (hτ : ∀ j, 0 < τ j)
    (P : Fin n → Index s r →₀ ℂ) : One (Index s n) →L[ℂ] One (Index s r) :=
  columns _ (polynomialColumn_norm hρ hκ hτ P)

theorem polynomialMap_monomial {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin n → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (hτ : ∀ j, 0 < τ j)
    (P : Fin n → Index s r →₀ ℂ) (δ : Exp s) (j : Fin n) (c : ℂ) :
    polynomialMap hρ hκ hτ P (monomial ρ τ (δ,j) c) =
      ∑ b ∈ (P j).support, monomial ρ κ (shift δ b) (c * P j b) := by
  classical
  unfold polynomialMap monomial
  rw [columns_single, polynomialColumn, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← lp.single_smul, smul_eq_mul, weight_shift]
  congr 1
  change (c * (((∏ l, ρ l ^ δ l) * τ j : ℝ) : ℂ)) *
    (P j b * ((weight ρ κ b / τ j : ℝ) : ℂ)) = _
  push_cast
  have hne : (τ j : ℂ) ≠ 0 := by exact_mod_cast (hτ j).ne'
  field_simp
  ring

end PolynomialMatrix

section Shrinking
variable {s r n : ℕ}

def orderWeight (slope : Fin s → ℝ) (θ : Fin r → ℝ) (i : Index s r) : ℝ :=
  (∑ l, slope l * (i.1 l : ℝ)) + θ i.2

theorem weight_of_scale (slope : Fin s → ℝ) (θ : Fin r → ℝ) {t : ℝ} (ht : 0 < t)
    (i : Index s r) :
    weight (fun l => t ^ slope l) (fun j => t ^ θ j) i = t ^ orderWeight slope θ i := by
  unfold weight orderWeight
  rw [Real.rpow_add ht, Real.rpow_sum_of_pos ht]
  simp only [Real.rpow_mul_natCast ht.le]

private theorem tendsto_small_power {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t ^ a) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow ha.ne'] using
    ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left nhdsWithin_le_nhds)

/-- For a finite family of actual polynomial tails with strictly higher
weights than the corresponding leading monomials, one polydisc gives
all desired tail ratios. Its coordinate radii can be prescribed from above. -/
theorem eventually_small_polyradius (slope : Fin s → ℝ) (θ : Fin r → ℝ)
    (hslope : ∀ l, 0 < slope l) (m : Fin n → Index s r) (p : Fin n → Index s r →₀ ℂ)
    (higher : ∀ j b, b ∈ (p j).support → orderWeight slope θ (m j) < orderWeight slope θ b)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 ∧ (∀ l, t ^ slope l < ε) ∧
      ∀ j, mass (fun l => t^slope l) (fun k => t^θ k) (p j) ≤
        η * weight (fun l => t^slope l) (fun k => t^θ k) (m j) := by
  let ratio (j : Fin n) (t : ℝ) :=
    ∑ b ∈ (p j).support, ‖p j b‖ * t ^ (orderWeight slope θ b - orderWeight slope θ (m j))
  have lim (j : Fin n) : Tendsto (ratio j) (𝓝[>] 0) (𝓝 0) := by
    have h (b : Index s r) (hb : b ∈ (p j).support) :
        Tendsto (fun t : ℝ => ‖p j b‖ * t ^ (orderWeight slope θ b - orderWeight slope θ (m j)))
          (𝓝[>] 0) (𝓝 (0:ℝ)) := by
      simpa using (tendsto_small_power (sub_pos.mpr (higher j b hb))).const_mul ‖p j b‖
    simpa [ratio] using tendsto_finset_sum (p j).support h
  have hrat : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, ratio j t < η :=
    eventually_all.mpr fun j => (lim j).eventually_lt_const hη
  have hradii : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ l, t^slope l < ε :=
    eventually_all.mpr fun l => (tendsto_small_power (hslope l)).eventually_lt_const hε
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 := nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
  filter_upwards [hpos, hlt, hradii, hrat] with t ht ht' hrad hratio
  refine ⟨ht, ht', hrad, fun j => ?_⟩
  have weq : ratio j t =
      mass (fun l => t^slope l) (fun k => t^θ k) (p j) /
        weight (fun l => t^slope l) (fun k => t^θ k) (m j) := by
    unfold ratio mass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    rw [weight_of_scale slope θ ht, weight_of_scale slope θ ht, Real.rpow_sub ht, mul_div_assoc]
  have hh := (hratio j).le
  rw [weq] at hh
  exact (div_le_iff₀ (weight_pos (fun _ => Real.rpow_pos_of_pos ht _) (fun _ => Real.rpow_pos_of_pos ht _) _)).1 hh

theorem exists_small_polyradius (slope : Fin s → ℝ) (θ : Fin r → ℝ)
    (hslope : ∀ l, 0 < slope l) (m : Fin n → Index s r) (p : Fin n → Index s r →₀ ℂ)
    (higher : ∀ j b, b ∈ (p j).support → orderWeight slope θ (m j) < orderWeight slope θ b)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (∀ l, t ^ slope l < ε) ∧
      ∀ j, mass (fun l => t^slope l) (fun k => t^θ k) (p j) ≤
        η * weight (fun l => t^slope l) (fun k => t^θ k) (m j) :=
  (eventually_small_polyradius slope θ hslope m p higher hε hη).exists

end Shrinking

#print axioms norm_weighted
#print axioms piece_norm_sum
#print axioms errorOperator_norm
#print axioms errorOperator_monomial
#print axioms exists_small_polyradius
#print axioms eventually_small_polyradius
#print axioms split_identity
#print axioms bounded_generator_division
#print axioms generatorMap_monomial
#print axioms polynomialMap_monomial

end ADMath.WienerCones
