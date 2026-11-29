import ADMath.Statement
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Order.WellFoundedSet
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Complex.FiniteDimensional

/-! Formal images of polynomial matrices, the initial diagram, and polynomial witnesses
for the weighted division argument. The component index precedes the exponent. -/

noncomputable section

namespace ADMath.FormalInitial

open Finset

abbrev Series (s : ℕ) := MvPowerSeries (Fin s) ℂ
abbrev Index (s r : ℕ) := Fin r × Exponent s

variable {s r c : ℕ}

def action (B : Fin r → Fin c → Poly s) (u : Fin c → Series s) (i : Fin r) : Series s :=
  ∑ j, (B i j : Series s) * u j

def polyAction (B : Fin r → Fin c → Poly s) (u : Fin c → Poly s) (i : Fin r) : Poly s :=
  ∑ j, B i j * u j

abbrev entry (f : Fin r → Series s) (a : Index s r) : ℂ :=
  MvPowerSeries.coeff ℂ a.2 (f a.1)

theorem action_coeff_trunc (B : Fin r → Fin c → Poly s) (u : Fin c → Series s)
    (N a : Exponent s) (ha : a ≤ N) (i : Fin r) :
    MvPowerSeries.coeff ℂ a (action B u i) =
      MvPolynomial.coeff a (polyAction B (fun j => MvPowerSeries.trunc' ℂ N (u j)) i) := by
  classical
  simp only [action, polyAction, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [MvPowerSeries.coeff_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨b, k⟩ hbk
  have hadd : b + k = a := Finset.mem_antidiagonal.mp hbk
  have hk : k ≤ N := (le_add_self : k ≤ b + k).trans (hadd ▸ ha)
  simp [MvPowerSeries.coeff_trunc', hk]

/-- A single polynomial input vector realizes all output coefficients in a finite window. -/
theorem finite_window (B : Fin r → Fin c → Poly s) (u : Fin c → Series s)
    (F : Finset (Index s r)) :
    ∃ p : Fin c → Poly s, ∀ a ∈ F,
      MvPolynomial.coeff a.2 (polyAction B p a.1) = entry (action B u) a := by
  classical
  let N := F.sup Prod.snd
  exact ⟨fun j => MvPowerSeries.trunc' ℂ N (u j), fun a ha =>
    (action_coeff_trunc B u N a.2 (Finset.le_sup (f := Prod.snd) ha) a.1).symm⟩

/-- Small weights come first. -/
def Leads (w : Index s r → ℝ) (f : Fin r → Series s) (a : Index s r) : Prop :=
  entry f a ≠ 0 ∧ ∀ b, w b < w a → entry f b = 0

def Diagram (B : Fin r → Fin c → Poly s) (w : Index s r → ℝ) (a : Index s r) : Prop :=
  ∃ u : Fin c → Series s, Leads w (action B u) a

theorem polynomial_witness (B : Fin r → Fin c → Poly s) (w : Index s r → ℝ)
    (finiteBelow : ∀ t, {a | w a ≤ t}.Finite) {a : Index s r} (ha : Diagram B w a) :
    ∃ p : Fin c → Poly s,
      Leads w (fun i => (polyAction B p i : Series s)) a := by
  classical
  obtain ⟨u, hne, hzero⟩ := ha
  let F := (finiteBelow (w a)).toFinset
  obtain ⟨p, hp⟩ := finite_window B u F
  have same (b : Index s r) (hb : w b ≤ w a) :
      entry (fun i => (polyAction B p i : Series s)) b = entry (action B u) b :=
    hp b ((finiteBelow (w a)).mem_toFinset.mpr hb)
  exact ⟨p, by rwa [same a le_rfl], fun b hb => (same b hb.le).trans (hzero b hb)⟩

theorem exists_leads (w : Index s r → ℝ) (finiteBelow : ∀ t, {a | w a ≤ t}.Finite)
    {f : Fin r → Series s} (hf : f ≠ 0) : ∃ a, Leads w f a := by
  classical
  have existsEntry : ∃ a, entry f a ≠ 0 := by
    by_contra! hz
    apply hf
    funext i
    ext a
    simpa using hz (i, a)
  obtain ⟨a, ha⟩ := existsEntry
  let S := {b | w b ≤ w a ∧ entry f b ≠ 0}
  have hS : S.Finite := (finiteBelow (w a)).subset (fun _ h => h.1)
  obtain ⟨b, hb, hmin⟩ := Set.exists_min_image S w hS ⟨a, le_rfl, ha⟩
  refine ⟨b, hb.2, fun x hx => ?_⟩
  by_contra hn
  exact (not_le_of_gt hx) (hmin x ⟨hx.le.trans hb.1, hn⟩)

theorem remainder_zero (B : Fin r → Fin c → Poly s) (w : Index s r → ℝ)
    (finiteBelow : ∀ t, {a | w a ≤ t}.Finite) (f : Fin r → Series s)
    (himage : ∃ u, action B u = f)
    (outside : ∀ a, Diagram B w a → entry f a = 0) : f = 0 := by
  obtain ⟨u, rfl⟩ := himage
  by_contra hn
  obtain ⟨a, ha⟩ := exists_leads w finiteBelow hn
  exact ha.1 (outside a ⟨u, ha⟩)

def weight (wgt : Fin s → ℝ) (θ : Fin r → ℝ) (a : Index s r) : ℝ :=
  (∑ j, (a.2 j : ℝ) * wgt j) + θ a.1

theorem finite_weight_sublevel (wgt : Fin s → ℝ) (θ : Fin r → ℝ)
    (pos : ∀ j, 0 < wgt j) (t : ℝ) : {a | weight wgt θ a ≤ t}.Finite := by
  classical
  let N (i : Fin r) : Exponent s :=
    Finsupp.equivFunOnFinite.symm (fun j => ⌈(t-θ i) / wgt j⌉₊)
  have box : (⋃ i : Fin r, (fun a : Exponent s => (i, a)) '' Set.Iic (N i)).Finite :=
    Set.finite_iUnion (fun i => (Set.finite_Iic (N i)).image _)
  apply box.subset
  rintro ⟨i, a⟩ ha
  apply Set.mem_iUnion.mpr
  refine ⟨i, a, ?_, rfl⟩
  intro j
  have leSum : (a j : ℝ) * wgt j ≤ ∑ k, (a k : ℝ) * wgt k :=
    Finset.single_le_sum (fun k _ => mul_nonneg (Nat.cast_nonneg _) (pos k).le) (Finset.mem_univ j)
  change (∑ k, (a k : ℝ) * wgt k) + θ i ≤ t at ha
  change a j ≤ ⌈(t-θ i) / wgt j⌉₊
  apply (Nat.cast_le (α := ℝ)).mp
  exact ((le_div_iff₀ (pos j)).mpr (by linarith)).trans (Nat.le_ceil _)

theorem weight_shift (wgt : Fin s → ℝ) (θ : Fin r → ℝ) (i : Fin r) (a b : Exponent s) :
    weight wgt θ (i, a+b) = weight wgt θ (i, a) + ∑ j, (b j : ℝ) * wgt j := by
  simp only [weight, Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  abel

theorem diagram_add (B : Fin r → Fin c → Poly s) (wgt : Fin s → ℝ) (θ : Fin r → ℝ)
    {i : Fin r} {a : Exponent s} (ha : Diagram B (weight wgt θ) (i, a)) (b : Exponent s) :
    Diagram B (weight wgt θ) (i, a+b) := by
  classical
  obtain ⟨u, hn, hz⟩ := ha
  let m := MvPowerSeries.monomial ℂ b (1 : ℂ)
  let v (j : Fin c) := m * u j
  have hact (j : Fin r) : action B v j = m * action B u j := by
    simp only [action, v, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ac_rfl
  refine ⟨v, ?_, ?_⟩
  · change MvPowerSeries.coeff ℂ (a+b) (action B v i) ≠ 0
    rw [hact, add_comm a b]
    simpa [m, MvPowerSeries.coeff_add_monomial_mul] using hn
  · rintro ⟨j, k⟩ hlt
    change MvPowerSeries.coeff ℂ k (action B v j) = 0
    rw [hact]
    simp only [m, MvPowerSeries.coeff_monomial_mul, one_mul]
    split_ifs with hb
    · apply hz (j, k-b)
      have keq : k-b+b = k := tsub_add_cancel_of_le hb
      rw [← keq, weight_shift, weight_shift] at hlt
      linarith
    · rfl

/-- Dickson's lemma for the componentwise exponent order. -/
theorem finite_basis (S : Set (Exponent s)) :
    ∃ F : Finset (Exponent s), (∀ b ∈ F, b ∈ S) ∧ ∀ a ∈ S, ∃ b ∈ F, b ≤ a := by
  classical
  let M := {a : Exponent s | Minimal (· ∈ S) a}
  have pwo : M.IsPWO := by
    apply Set.partiallyWellOrderedOn_iff_exists_lt.mpr
    intro f _
    obtain ⟨m,n,hmn,h⟩ := (Pi.isPWO (Set.univ : Set (Fin s → ℕ))).exists_lt
      (f := fun k j => f k j) (fun _ => Set.mem_univ _)
    exact ⟨m,n,hmn,h⟩
  have finiteM : M.Finite :=
    (setOf_minimal_antichain (· ∈ S)).finite_of_partiallyWellOrderedOn pwo
  refine ⟨finiteM.toFinset, fun b hb => (finiteM.mem_toFinset.mp hb).1, ?_⟩
  intro a ha
  let T := S ∩ Set.Iic a
  have finiteT : T.Finite := (Set.finite_Iic a).subset Set.inter_subset_right
  obtain ⟨b, hb, hmin⟩ := finiteT.exists_minimal_le (show a ∈ T from ⟨ha, Set.mem_Iic.mpr le_rfl⟩)
  refine ⟨b, finiteM.mem_toFinset.mpr ⟨hmin.1.1, ?_⟩, hb⟩
  intro c hc hcb
  exact hmin.2 ⟨hc, hcb.trans hb⟩ hcb

theorem finite_initial_cones (B : Fin r → Fin c → Poly s) (wgt : Fin s → ℝ) (θ : Fin r → ℝ)
    (i : Fin r) : ∃ F : Finset (Exponent s), ∀ a,
      Diagram B (weight wgt θ) (i,a) ↔ ∃ b ∈ F, b ≤ a := by
  obtain ⟨F, hin, cover⟩ := finite_basis {a | Diagram B (weight wgt θ) (i,a)}
  refine ⟨F, fun a => ⟨fun h => cover a h, ?_⟩⟩
  rintro ⟨b, hb, hle⟩
  simpa [add_tsub_cancel_of_le hle] using diagram_add B wgt θ (hin b hb) (a-b)

theorem normalized_witness (B : Fin r → Fin c → Poly s) (w : Index s r → ℝ)
    (finiteBelow : ∀ t, {a | w a ≤ t}.Finite) {a : Index s r} (ha : Diagram B w a) :
    ∃ p : Fin c → Poly s, MvPolynomial.coeff a.2 (polyAction B p a.1) = 1 ∧
      ∀ b, w b < w a → MvPolynomial.coeff b.2 (polyAction B p b.1) = 0 := by
  classical
  obtain ⟨p, hn, hz⟩ := polynomial_witness B w finiteBelow ha
  let c₀ := MvPolynomial.coeff a.2 (polyAction B p a.1)
  let q (j : Fin c) := MvPolynomial.C c₀⁻¹ * p j
  have form (i : Fin r) : polyAction B q i = MvPolynomial.C c₀⁻¹ * polyAction B p i := by
    simp only [polyAction, q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl
  have hn' : c₀ ≠ 0 := hn
  refine ⟨q, ?_, ?_⟩
  · rw [form, MvPolynomial.coeff_C_mul]
    exact inv_mul_cancel₀ hn'
  · intro b hb
    rw [form, MvPolynomial.coeff_C_mul, show MvPolynomial.coeff b.2 (polyAction B p b.1) = 0
      from hz b hb, mul_zero]

/-- A finite list of normalized, genuine polynomial images cuts out the complete
formal initial diagram. All other coefficients have larger weight for an injective weight. -/
theorem polynomial_standard_basis (B : Fin r → Fin c → Poly s)
    (wgt : Fin s → ℝ) (θ : Fin r → ℝ) (positive : ∀ l, 0 < wgt l)
    (distinct : Function.Injective (weight wgt θ)) :
    ∃ (n : ℕ) (m : Fin n → Index s r) (p : Fin n → Fin c → Poly s),
      (∀ a, Diagram B (weight wgt θ) a ↔ ∃ j, (m j).1 = a.1 ∧ (m j).2 ≤ a.2) ∧
      (∀ j, MvPolynomial.coeff (m j).2 (polyAction B (p j) (m j).1) = 1) ∧
      (∀ j a, a ≠ m j → MvPolynomial.coeff a.2 (polyAction B (p j) a.1) ≠ 0 →
        weight wgt θ (m j) < weight wgt θ a) := by
  classical
  choose F cover using finite_initial_cones B wgt θ
  let J := (i : Fin r) × ↥(F i)
  let e := (Fintype.equivFin J).symm
  let m (j : Fin (Fintype.card J)) : Index s r := ((e j).1, (e j).2.val)
  have diag (j) : Diagram B (weight wgt θ) (m j) :=
    (cover _ _).2 ⟨_, (e j).2.property, le_rfl⟩
  choose p hp hl using fun j =>
    normalized_witness B (weight wgt θ) (finite_weight_sublevel wgt θ positive) (diag j)
  refine ⟨_,m,p,?_,hp,?_⟩
  · rintro ⟨i,a⟩
    constructor
    · intro h
      obtain ⟨b, hb, hle⟩ := (cover i a).mp h
      let j : J := ⟨i,b,hb⟩
      refine ⟨e.symm j, by simp [m,j], ?_⟩
      change (e (e.symm j)).2.val ≤ a
      rw [e.apply_symm_apply]
      exact hle
    · rintro ⟨j, hji, hle⟩
      change (e j).1 = i at hji
      subst i
      exact (cover _ _).2 ⟨_,(e j).2.property,hle⟩
  · intro j a hne hcoef
    exact lt_of_le_of_ne (le_of_not_gt fun h => hcoef (hl j a h))
      (fun heq => hne (distinct heq.symm))

private theorem positive_independent : ∃ v : ℕ → ℝ, LinearIndependent ℚ v ∧ ∀ n, 0 < v n := by
  classical
  let b := Module.Free.chooseBasis ℚ ℝ
  have size : Cardinal.mk ℕ ≤ Cardinal.mk (Module.Free.ChooseBasisIndex ℚ ℝ) := by
    rw [b.mk_eq_rank'', Real.rank_rat_real, Cardinal.mk_nat]
    exact Cardinal.aleph0_le_continuum
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 size
  let u (n : ℕ) := b (e n)
  have independent : LinearIndependent ℚ u := b.linearIndependent.comp _ e.injective
  let signs (n : ℕ) : ℚˣ := if 0 < u n then 1 else -1
  refine ⟨signs • u, independent.units_smul signs, ?_⟩
  intro n
  change 0 < (signs n) • u n
  by_cases hn : 0 < u n
  · simp [signs, hn]
  · have hneg := lt_of_le_of_ne (le_of_not_gt hn) (independent.ne_zero n)
    simp [signs, hn, hneg]

private def slot (s r : ℕ) : Fin s ⊕ Fin r → ℕ :=
  Sum.elim (fun j => j.val) (fun i => s+i.val)

private theorem slot_injective (s r : ℕ) : Function.Injective (slot s r) := by
  rintro (j|i) (k|l) h <;> simp only [slot, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private def labels (a : Index s r) : Fin s ⊕ Fin r → ℚ :=
  Sum.elim (fun j => (a.2 j : ℚ)) (fun k => if k = a.1 then 1 else 0)

private theorem labelWeight (v : Fin s ⊕ Fin r → ℝ) (a : Index s r) :
    (∑ k, labels a k • v k) = weight (fun j => v (.inl j)) (fun i => v (.inr i)) a := by
  classical
  simp [Fintype.sum_sum_type, labels, weight, Algebra.smul_def, apply_ite]

/-- The same positive slopes work for all finite output ranks (and thus for all
matrices of a complex). The offsets distinguish every component and exponent. -/
theorem admissible_weights (s : ℕ) :
    ∃ wgt : Fin s → ℝ, (∀ j, 0 < wgt j) ∧
      ∀ r : ℕ, ∃ θ : Fin r → ℝ, Function.Injective (weight wgt θ) := by
  classical
  obtain ⟨v, hv, hpos⟩ := positive_independent
  refine ⟨fun j => v j.val, fun j => hpos _, fun r => ⟨fun i => v (s+i.val), ?_⟩⟩
  let b : Fin s ⊕ Fin r → ℝ := v ∘ slot s r
  have independent : LinearIndependent ℚ b := hv.comp _ (slot_injective s r)
  intro x y h
  have he : (∑ k, labels x k • b k) = ∑ k, labels y k • b k := by
    rw [labelWeight, labelWeight]
    exact h
  have hc := (Fintype.linearIndependent_iffₛ.mp independent) _ _ he
  apply Prod.ext
  · have hmark := hc (.inr x.1)
    by_contra hdiff
    simp [labels, hdiff] at hmark
  · ext j
    have hcast : (x.2 j : ℚ) = (y.2 j : ℚ) := hc (.inl j)
    exact_mod_cast hcast

#print axioms finite_window
#print axioms polynomial_witness
#print axioms remainder_zero
#print axioms finite_weight_sublevel
#print axioms finite_initial_cones
#print axioms polynomial_standard_basis
#print axioms admissible_weights

end ADMath.FormalInitial
