import ADMath.FormalInitial
import ADMath.WienerCones

/-! Compatibility between the absolutely summable Wiener model and formal
matrix images in the ring of multivariate power series. -/

noncomputable section
namespace ADMath.WienerFormal

open WienerCones
local notation "FI" => FormalInitial.Index

variable {s r c n : ℕ}

def expEquiv (s : ℕ) : Exponent s ≃ Exp s := Finsupp.equivFunOnFinite

def idxEquiv (s r : ℕ) : FormalInitial.Index s r ≃ Index s r :=
  (Equiv.prodComm _ _).trans ((expEquiv s).prodCongr (Equiv.refl _))

def encode (P : Fin r → Poly s) : Index s r →₀ ℂ := by
  classical
  let F := Finset.univ.biUnion fun i : Fin r =>
    (P i).support.image (fun a => (expEquiv s a, i))
  refine Finsupp.onFinset F (fun b => MvPolynomial.coeff ((expEquiv s).symm b.1) (P b.2)) ?_
  rintro ⟨a,i⟩ ha
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr
    ⟨(expEquiv s).symm a, MvPolynomial.mem_support_iff.mpr ha, by simp⟩⟩

@[simp] theorem encode_apply (P : Fin r → Poly s) (b : Index s r) :
    encode P b = MvPolynomial.coeff ((expEquiv s).symm b.1) (P b.2) := rfl

def embed (ρ : Fin s → ℝ) (κ : Fin r → ℝ) : WienerCones.One (Index s r) →ₗ[ℂ] (Fin r → FormalInitial.Series s) where
  toFun f i a := coeff ρ κ f (expEquiv s a, i)
  map_add' f g := by
    funext i a
    change (f _ + g _) / _ = f _ / _ + g _ / _
    apply add_div
  map_smul' z f := by
    funext i a
    change z * f _ / _ = z * (f _ / _)
    ring

@[simp] theorem entry_embed (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (f : WienerCones.One (Index s r))
    (a : FormalInitial.Index s r) : FormalInitial.entry (embed ρ κ f) a = coeff ρ κ f (idxEquiv s r a) := rfl

theorem embed_injective {ρ : Fin s → ℝ} {κ : Fin r → ℝ} (hρ : ∀ l, 0 < ρ l) (hκ : ∀ i, 0 < κ i) :
    Function.Injective (embed ρ κ) := by
  intro f g h
  apply lp.ext
  funext b
  have eq := congrArg (fun v => FormalInitial.entry v ((idxEquiv s r).symm b)) h
  simp only [entry_embed, Equiv.apply_symm_apply, coeff] at eq
  have hn : (weight ρ κ b : ℂ) ≠ 0 := by exact_mod_cast (weight_pos hρ hκ b).ne'
  exact (div_left_inj' hn).1 eq

def formalAction (B : Fin r → Fin c → Poly s) :
    (Fin c → FormalInitial.Series s) →ₗ[ℂ] (Fin r → FormalInitial.Series s) where
  toFun := FormalInitial.action B
  map_add' x y := by
    funext i
    simp [FormalInitial.action, mul_add, Finset.sum_add_distrib]
  map_smul' z x := by
    funext i
    simp [FormalInitial.action, Finset.smul_sum]

/-- The input condition for the final use of formal exactness. -/
def formalMembership (ρ : Fin s → ℝ) (κ : Fin r → ℝ) (B : Fin r → Fin c → Poly s) :
    Submodule ℂ (WienerCones.One (Index s r)) := (formalAction B).range.comap (embed ρ κ)

theorem disjoint_offCones {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ i, 0 < κ i)
    (B : Fin r → Fin c → Poly s) (w : FormalInitial.Index s r → ℝ)
    (finiteBelow : ∀ a, {b | w b ≤ a}.Finite)
    (m : Fin n → Index s r)
    (cover : ∀ a, FormalInitial.Diagram B w a →
      ∃ j, dividesIndex (m j) (idxEquiv s r a)) :
    Disjoint (formalMembership ρ κ B) (offCones m) := by
  rw [Submodule.disjoint_def]
  intro f hf hoff
  apply embed_injective hρ hκ
  rw [map_zero]
  apply FormalInitial.remainder_zero B w finiteBelow _ hf
  intro a ha
  obtain ⟨j, hd⟩ := cover a ha
  have ho : owner m (idxEquiv s r a) ≠ none := by
    intro he
    exact ((owner_none_iff m _).mp he j) hd
  rw [entry_embed]
  unfold coeff
  rw [hoff _ ho, zero_div]

def decode : (Index s r →₀ ℂ) →ₗ[ℂ] (Fin r → FormalInitial.Series s) where
  toFun p i a := p (expEquiv s a, i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem decode_encode (P : Fin r → Poly s) :
    decode (encode P) = fun i => (P i : FormalInitial.Series s) := by
  funext i a
  change MvPolynomial.coeff ((expEquiv s).symm ((expEquiv s) a)) (P i) = _
  rw [Equiv.symm_apply_apply]
  rfl

private def term (b : Index s r) (z : ℂ) (i : Fin r) : FormalInitial.Series s :=
  if i = b.2 then MvPowerSeries.monomial ℂ ((expEquiv s).symm b.1) z else 0

private theorem decode_single (b : Index s r) (z : ℂ) :
    decode (Finsupp.single b z) = term b z := by
  classical
  funext i
  apply MvPowerSeries.ext
  intro a
  change Finsupp.single b z (expEquiv s a, i) = MvPowerSeries.coeff ℂ a (term b z i)
  by_cases hi : i = b.2
  · rw [term, if_pos hi, MvPowerSeries.coeff_monomial, Finsupp.single_apply]
    simp [Prod.ext_iff, hi, Equiv.eq_symm_apply, eq_comm]
  · rw [term, if_neg hi, map_zero, Finsupp.single_apply]
    simp [Prod.ext_iff, Ne.symm hi]

private theorem term_shift (b : Index s r) (δ : Exp s) (z v : ℂ) (i : Fin r) :
    term (shift δ b) (z*v) i =
      MvPowerSeries.monomial ℂ ((expEquiv s).symm δ) z * term b v i := by
  classical
  by_cases h : i=b.2
  · simp only [term, shift, if_pos h, MvPowerSeries.monomial_mul_monomial]
    have he : (expEquiv s).symm (b.1+δ) = (expEquiv s).symm δ + (expEquiv s).symm b.1 := by
      ext k
      exact Nat.add_comm _ _
    rw [he]
  · simp [term, shift, h]

private theorem embed_monomial {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ i, 0 < κ i) (b : Index s r) (z : ℂ) :
    embed ρ κ (monomial ρ κ b z) = term b z := by
  rw [← decode_single]
  funext i a
  change coeff ρ κ (monomial ρ κ b z) (expEquiv s a, i) = Finsupp.single b z _
  rw [coeff_monomial hρ hκ, Finsupp.single_apply]
  simp only [eq_comm]

private theorem sum_terms (p : Index s r →₀ ℂ) :
    (∑ b ∈ p.support, term b (p b)) = decode p := by
  simp_rw [← decode_single]
  rw [← map_sum]
  exact congrArg decode p.sum_single

private theorem embed_polynomial_monomial {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin c → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (hτ : ∀ j, 0 < τ j)
    (B : Fin r → Fin c → Poly s) (δ : Exp s) (j : Fin c) (z : ℂ) :
    embed ρ κ (polynomialMap hρ hκ hτ (fun j => encode (B · j)) (monomial ρ τ (δ,j) z)) =
      formalAction B (embed ρ τ (monomial ρ τ (δ,j) z)) := by
  classical
  rw [polynomialMap_monomial, map_sum, embed_monomial hρ hτ]
  simp_rw [embed_monomial hρ hκ]
  funext i
  rw [Finset.sum_apply]
  simp_rw [term_shift]
  rw [← Finset.mul_sum, ← Finset.sum_apply, sum_terms, decode_encode]
  change _ = ∑ k, (B i k : FormalInitial.Series s) * term (δ,j) z k
  simp [term, mul_comm]

private def actionEntry (ρ : Fin s → ℝ) (τ : Fin c → ℝ) (B : Fin r → Fin c → Poly s)
    (a : FormalInitial.Index s r) : WienerCones.One (Index s c) →L[ℂ] ℂ :=
  ∑ j, ∑ t ∈ Finset.antidiagonal a.2, MvPolynomial.coeff t.1 (B a.1 j) •
    coeffCLM ρ τ (expEquiv s t.2, j)

private theorem actionEntry_apply (ρ : Fin s → ℝ) (τ : Fin c → ℝ) (B : Fin r → Fin c → Poly s)
    (a : FormalInitial.Index s r) (f : WienerCones.One (Index s c)) :
    actionEntry ρ τ B a f = FormalInitial.entry (formalAction B (embed ρ τ f)) a := by
  classical
  change _ = MvPowerSeries.coeff ℂ a.2 (∑ j, (B a.1 j : FormalInitial.Series s) * embed ρ τ f j)
  simp only [actionEntry, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    map_sum, MvPowerSeries.coeff_mul, MvPolynomial.coeff_coe, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  rfl

theorem polynomialMap_formal {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin c → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (hτ : ∀ j, 0 < τ j)
    (B : Fin r → Fin c → Poly s) (f : WienerCones.One (Index s c)) :
    embed ρ κ (polynomialMap hρ hκ hτ (fun j => encode (B · j)) f) =
      formalAction B (embed ρ τ f) := by
  classical
  funext i
  apply MvPowerSeries.ext
  intro a
  let A := polynomialMap hρ hκ hτ (fun j => encode (B · j))
  let L := (coeffCLM ρ κ (idxEquiv s r (i,a))).comp A
  have H : L = actionEntry ρ τ B (i,a) := by
    apply maps_ext_single
    rintro ⟨δ,j⟩ z
    have hn : (weight ρ τ (δ,j) : ℂ) ≠ 0 := by exact_mod_cast (weight_pos hρ hτ _).ne'
    let v := z / (weight ρ τ (δ,j) : ℂ)
    have sing : monomial ρ τ (δ,j) v = lp.single 1 (δ,j) z := by
      simp [monomial, v, hn]
    rw [← sing, actionEntry_apply]
    exact congrArg (fun h => FormalInitial.entry h (i,a))
      (embed_polynomial_monomial hρ hκ hτ B δ j v)
  exact (congrArg (fun T : WienerCones.One (Index s c) →L[ℂ] ℂ => T f) H).trans (actionEntry_apply ..)

def matrixMap {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin c → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (hτ : ∀ j, 0 < τ j)
    (B : Fin r → Fin c → Poly s) := polynomialMap hρ hκ hτ (fun j => encode (B · j))

private theorem compose_formal (B : Fin r → Fin c → Poly s) (p : Fin n → Fin c → Poly s)
    (x : Fin n → FormalInitial.Series s) :
    formalAction (fun i j => FormalInitial.polyAction B (p j) i) x =
      formalAction B (formalAction (fun k j => p j k) x) := by
  funext i
  change (∑ j, ((∑ k, B i k * p j k : Poly s) : FormalInitial.Series s) * x j) =
    ∑ k, (B i k : FormalInitial.Series s) * ∑ j, (p j k : FormalInitial.Series s) * x j
  let castP : Poly s →+* FormalInitial.Series s := MvPolynomial.coeToMvPowerSeries.ringHom
  change (∑ j, castP (∑ k, B i k * p j k) * x j) = _
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem generatorMap_eq_polynomialMap {ρ : Fin s → ℝ} {κ : Fin r → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (m : Fin n → Index s r)
    (P : Fin n → Index s r →₀ ℂ) (head : ∀ j, P j (m j) = 1)
    {C : ℝ} (small : ∀ j, mass ρ κ ((P j).erase (m j)) ≤ C * weight ρ κ (m j)) :
    generatorMap hρ hκ m (fun j => (P j).erase (m j)) small =
      polynomialMap hρ hκ (fun j => weight_pos hρ hκ (m j)) P := by
  classical
  apply maps_ext_single
  rintro ⟨δ,j⟩ z
  let τ (k : Fin n) := weight ρ κ (m k)
  have hτ (k) : 0 < τ k := weight_pos hρ hκ _
  let v := z / (weight ρ τ (δ,j) : ℂ)
  have sing : monomial ρ τ (δ,j) v = lp.single 1 (δ,j) z := by
    have hn : (weight ρ τ (δ,j) : ℂ) ≠ 0 := by exact_mod_cast (weight_pos hρ hτ _).ne'
    simp [monomial, v, hn]
  rw [← sing, generatorMap_monomial, polynomialMap_monomial]
  have hm : m j ∈ (P j).support := Finsupp.mem_support_iff.mpr (by simp [head])
  rw [Finsupp.support_erase]
  calc
    _ = monomial ρ κ (shift δ (m j)) (v*P j (m j)) +
          ∑ b ∈ (P j).support.erase (m j), monomial ρ κ (shift δ b) (v*P j b) := by
      rw [head, mul_one]
      apply congrArg₂ (·+·) rfl
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finsupp.erase_ne (Finset.mem_erase.mp hb).1]
    _ = _ := Finset.add_sum_erase _ (fun b => monomial ρ κ (shift δ b) (v*P j b)) hm

def SplitOn {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin c → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (hτ : ∀ j, 0 < τ j)
    (B : Fin r → Fin c → Poly s) : Prop :=
  ∃ S : WienerCones.One (Index s r) →L[ℂ] WienerCones.One (Index s c),
    (∀ f ∈ formalMembership ρ κ B, matrixMap hρ hκ hτ B (S f) = f) ∧
    IsClosed ((formalMembership ρ κ B : Submodule ℂ _) : Set (WienerCones.One (Index s r)))

private theorem split_of_small {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin c → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (hτ : ∀ j, 0 < τ j)
    (B : Fin r → Fin c → Poly s) (p : Fin n → Fin c → Poly s)
    (w : FormalInitial.Index s r → ℝ) (finiteBelow : ∀ a, {b | w b ≤ a}.Finite)
    (m : Fin n → Index s r) (cover : ∀ a, FormalInitial.Diagram B w a →
      ∃ j, dividesIndex (m j) (idxEquiv s r a))
    (head : ∀ j, encode (FormalInitial.polyAction B (p j)) (m j) = 1)
    (small : ∀ j, mass ρ κ ((encode (FormalInitial.polyAction B (p j))).erase (m j)) ≤
      (1/2:ℝ) * weight ρ κ (m j)) : SplitOn hρ hκ hτ B := by
  let P := fun j => encode (FormalInitial.polyAction B (p j))
  let D := generatorMap hρ hκ m (fun j => (P j).erase (m j)) small
  let pre := matrixMap hρ hτ (fun j => weight_pos hρ hκ (m j)) (fun k j => p j k)
  have lifted (x) : D x = matrixMap hρ hκ hτ B (pre x) := by
    apply embed_injective hρ hκ
    dsimp only [D, pre, matrixMap]
    rw [generatorMap_eq_polynomialMap hρ hκ m P head small]
    change embed ρ κ (matrixMap hρ hκ _ (fun i j => FormalInitial.polyAction B (p j) i) x) = _
    unfold matrixMap
    rw [polynomialMap_formal, polynomialMap_formal, polynomialMap_formal, compose_formal]
  have hm (x) : D x ∈ formalMembership ρ κ B := by
    refine ⟨embed ρ τ (pre x), ?_⟩
    rw [lifted]
    exact (polynomialMap_formal hρ hκ hτ B (pre x)).symm
  obtain ⟨S, Sright, _, closed⟩ := bounded_generator_division hρ hκ m _ small
    (formalMembership ρ κ B) hm (disjoint_offCones hρ hκ B w finiteBelow m cover)
  refine ⟨pre.comp S, ?_, closed⟩
  intro f hf
  exact (lifted (S f)).symm.trans (Sright f hf)

private theorem orderWeight_eq (slope : Fin s → ℝ) (θ : Fin r → ℝ)
    (a : FormalInitial.Index s r) :
    orderWeight slope θ (idxEquiv s r a) = FormalInitial.weight slope θ a := by
  simp only [orderWeight, FormalInitial.weight, idxEquiv, expEquiv]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

open Filter Topology

/-- For every polynomial matrix the formal image has a bounded linear lift on each
sufficiently small common-slope polydisc. Source component weights are arbitrary. -/
theorem eventually_split (B : Fin r → Fin c → Poly s) (slope : Fin s → ℝ) (θ : Fin r → ℝ)
    (positive : ∀ j, 0 < slope j) (injective : Function.Injective (FormalInitial.weight slope θ)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (ht : 0 < t) (τ : Fin c → ℝ) (hτ : ∀ j, 0 < τ j),
      SplitOn (fun j => Real.rpow_pos_of_pos ht (slope j))
        (fun i => Real.rpow_pos_of_pos ht (θ i)) hτ B := by
  classical
  obtain ⟨n,M,p,cover,head,higher⟩ := FormalInitial.polynomial_standard_basis B slope θ positive injective
  let m := fun j => idxEquiv s r (M j)
  let P := fun j => encode (FormalInitial.polyAction B (p j))
  have conv (j) (a : FormalInitial.Index s r) : P j (idxEquiv s r a) =
      MvPolynomial.coeff a.2 (FormalInitial.polyAction B (p j) a.1) := by
    change MvPolynomial.coeff ((expEquiv s).symm (expEquiv s a.2)) _ = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hc a (ha : FormalInitial.Diagram B (FormalInitial.weight slope θ) a) :
      ∃ j, dividesIndex (m j) (idxEquiv s r a) := by
    obtain ⟨j, he, hl⟩ := (cover _).mp ha
    exact ⟨j, he, hl⟩
  have high (j) (b : Index s r) (hb : b ∈ ((P j).erase (m j)).support) :
      orderWeight slope θ (m j) < orderWeight slope θ b := by
    rw [Finsupp.support_erase, Finset.mem_erase] at hb
    obtain ⟨a, rfl⟩ := (idxEquiv s r).surjective b
    rw [show m j = idxEquiv s r (M j) from rfl, orderWeight_eq, orderWeight_eq]
    apply higher j a (fun h => hb.1 (congrArg (idxEquiv s r) h))
    rw [← conv]
    exact Finsupp.mem_support_iff.mp hb.2
  have event := eventually_small_polyradius slope θ positive m (fun j => (P j).erase (m j))
    high (ε := 1) zero_lt_one (η := 1/2) (by norm_num)
  filter_upwards [event] with t h
  intro ht τ hτ
  apply split_of_small _ _ hτ B p _ (FormalInitial.finite_weight_sublevel _ _ positive)
    m hc (fun j => (conv j (M j)).trans (head j))
  exact h.2.2.2

/-- A finite list of polynomial matrices of different sizes splits on a *single*
polydisc of coordinate radii below ε. The same rank-dependent component metric is
used each time a coefficient space occurs. -/
theorem simultaneous_split {N : ℕ} (rows cols : Fin N → ℕ)
    (B : (j : Fin N) → Fin (rows j) → Fin (cols j) → Poly s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : Fin s → ℝ) (κ : (k : ℕ) → Fin k → ℝ)
      (hρ : ∀ j, 0 < ρ j) (hκ : ∀ k j, 0 < κ k j),
      (∀ j, ρ j < ε) ∧ ∀ j, SplitOn hρ (hκ (rows j)) (hκ (cols j)) (B j) := by
  classical
  obtain ⟨slope, pos, offsets⟩ := FormalInitial.admissible_weights s
  choose θ injective using offsets
  have small (l : Fin s) : ∀ᶠ t in 𝓝[>] (0:ℝ), t ^ slope l < ε := by
    have lim : Tendsto (fun t : ℝ => t ^ slope l) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (pos l).ne'] using
        ((Real.continuousAt_rpow_const 0 (slope l) (Or.inr (pos l).le)).tendsto.mono_left nhdsWithin_le_nhds)
    exact lim.eventually_lt_const hε
  have radii := Filter.eventually_all.mpr small
  have allMatrices := Filter.eventually_all.mpr (fun j =>
    eventually_split (B j) slope (θ _) pos (injective _))
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hradii, hall⟩ := (hpos.and (radii.and allMatrices)).exists
  exact ⟨_, fun k i => t ^ θ k i, fun l => Real.rpow_pos_of_pos ht (slope l),
    fun k i => Real.rpow_pos_of_pos ht (θ k i), hradii, fun j => hall j ht _ _⟩

theorem range_eq_formal {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin c → ℝ}
    {hρ : ∀ l, 0 < ρ l} {hκ : ∀ j, 0 < κ j} {hτ : ∀ j, 0 < τ j}
    {B : Fin r → Fin c → Poly s} (split : SplitOn hρ hκ hτ B) :
    (LinearMap.range (matrixMap hρ hκ hτ B).toLinearMap) = formalMembership ρ κ B := by
  obtain ⟨S, right, _⟩ := split
  ext f
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨embed ρ τ u, (polynomialMap_formal hρ hκ hτ B u).symm⟩
  · intro hf
    exact ⟨S f, right f hf⟩

theorem complemented_kernel_range {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin c → ℝ}
    {hρ : ∀ l, 0 < ρ l} {hκ : ∀ j, 0 < κ j} {hτ : ∀ j, 0 < τ j}
    {B : Fin r → Fin c → Poly s} (split : SplitOn hρ hκ hτ B) :
    let A := matrixMap hρ hκ hτ B
    IsClosed (((LinearMap.range A.toLinearMap) : Submodule ℂ _) : Set (WienerCones.One (Index s r))) ∧
    ∃ (P : WienerCones.One (Index s c) →L[ℂ] WienerCones.One (Index s c))
      (Q : WienerCones.One (Index s r) →L[ℂ] WienerCones.One (Index s r)),
      (∀ x, A (P x) = 0) ∧ (∀ x, A x = 0 → P x = x) ∧
      (∀ y, Q y ∈ (LinearMap.range A.toLinearMap)) ∧ (∀ y ∈ (LinearMap.range A.toLinearMap), Q y = y) := by
  let A := matrixMap hρ hκ hτ B
  have ranges := range_eq_formal split
  obtain ⟨S, right, closed⟩ := split
  have undo (x) : A (S (A x)) = A x := right _ (ranges ▸ ⟨x,rfl⟩)
  refine ⟨by rwa [ranges], ContinuousLinearMap.id ℂ _ - S.comp A, A.comp S, ?_, ?_,
    fun y => ⟨S y,rfl⟩, fun y hy => right y (ranges ▸ hy)⟩
  · intro x
    change A (x-S (A x)) = 0
    rw [map_sub, undo, sub_self]
  · intro x hx
    change x-S (A x) = x
    change A x = 0 at hx
    rw [hx, map_zero, sub_zero]

theorem complex_exact_on {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin c → ℝ} {υ : Fin n → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (hτ : ∀ j, 0 < τ j) (hυ : ∀ j, 0 < υ j)
    (B : Fin r → Fin c → Poly s) (A : Fin c → Fin n → Poly s)
    (split : SplitOn hρ hτ hυ A) (exactFormal : (LinearMap.range (formalAction A)) = (LinearMap.ker (formalAction B))) :
    (LinearMap.range (matrixMap hρ hτ hυ A).toLinearMap) = (LinearMap.ker (matrixMap hρ hκ hτ B).toLinearMap) := by
  rw [range_eq_formal split]
  ext f
  change embed ρ τ f ∈ (LinearMap.range (formalAction A)) ↔ matrixMap hρ hκ hτ B f = 0
  rw [exactFormal]
  change formalAction B (embed ρ τ f) = 0 ↔ _
  rw [← polynomialMap_formal hρ hκ hτ B, ← (embed ρ κ).map_zero, (embed_injective hρ hκ).eq_iff]
  rfl

theorem injective_on {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin c → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ j, 0 < κ j) (hτ : ∀ j, 0 < τ j)
    (B : Fin r → Fin c → Poly s) (injective : Function.Injective (formalAction B)) :
    Function.Injective (matrixMap hρ hκ hτ B) := by
  intro x y h
  apply embed_injective hρ hτ
  apply injective
  rw [← polynomialMap_formal hρ hκ hτ B, ← polynomialMap_formal hρ hκ hτ B]
  exact congrArg (embed ρ κ) h

/-- Lemma 3.4 on actual complete weighted coefficient spaces, including all the
matrix lifts, exactness at the intermediate terms and injectivity at the top. -/
theorem split_exact_complex (N : ℕ) (dims : ℕ → ℕ)
    (B : (j : ℕ) → Fin (dims j) → Fin (dims (j+1)) → Poly s)
    (exactFormal : ∀ j < N, (LinearMap.range (formalAction (B (j+1)))) = (LinearMap.ker (formalAction (B j))))
    (top : Function.Injective (formalAction (B N))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : Fin s → ℝ) (κ : (k : ℕ) → Fin k → ℝ)
      (hρ : ∀ j, 0 < ρ j) (hκ : ∀ k j, 0 < κ k j),
      (∀ j, ρ j < ε) ∧
      (∀ j ≤ N, SplitOn hρ (hκ (dims j)) (hκ (dims (j+1))) (B j)) ∧
      let A := fun j => matrixMap hρ (hκ (dims j)) (hκ (dims (j+1))) (B j)
      (∀ j < N, (LinearMap.range (A (j+1)).toLinearMap) = (LinearMap.ker (A j).toLinearMap)) ∧
        Function.Injective (A N) := by
  obtain ⟨ρ, κ, hρ, hκ, small, hs⟩ := simultaneous_split (N := N+1)
    (fun j => dims j.val) (fun j => dims (j.val+1)) (fun j => B j.val) hε
  have allSplits (j) (hj : j ≤ N) := hs ⟨j, Nat.lt_succ_of_le hj⟩
  refine ⟨ρ,κ,hρ,hκ,small,allSplits,fun j hj => ?_,injective_on _ _ _ _ top⟩
  exact complex_exact_on _ _ _ _ _ _ (allSplits _ (Nat.succ_le_of_lt hj)) (exactFormal j hj)

#print axioms disjoint_offCones
#print axioms polynomialMap_formal
#print axioms simultaneous_split
#print axioms complemented_kernel_range
#print axioms split_exact_complex
end ADMath.WienerFormal
