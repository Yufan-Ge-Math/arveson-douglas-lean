import ADMath.IdealLimits
import ADMath.FormalInitial
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Homogeneous initial ideals and their finite-dimensional pivot spaces. -/
noncomputable section
open MvPolynomial
open scoped MonomialOrder
namespace ADMath.InitialIdeals
open IdealLimits

variable {d : ℕ}

def Head (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) (a : Exponent d) : Prop :=
  ∃ f ∈ I, f.IsHomogeneous a.degree ∧ f ≠ 0 ∧ m.degree f = a

def initialIdeal (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) : Ideal (Poly d) :=
  Ideal.span (term '' {a | Head m I a})

theorem head_of_homogeneous (m : MonomialOrder (Fin d)) {I : Ideal (Poly d)}
    {n} {f : Poly d} (hf : f ∈ I) (hn : f.IsHomogeneous n) (h : f ≠ 0) :
    (m.degree f).degree = n ∧ Head m I (m.degree f) := by
  have hd : (m.degree f).degree = n := by
    simpa [Finsupp.degree_eq_weight_one] using hn ((m.coeff_degree_ne_zero_iff).mpr h)
  exact ⟨hd,f,hf,hd.symm ▸ hn,h,rfl⟩

theorem head_add (m : MonomialOrder (Fin d)) {I : Ideal (Poly d)} {a b : Exponent d}
    (ha : Head m I a) : Head m I (b+a) := by
  obtain ⟨f,hI,hf,hn,hd⟩ := ha
  let p : Poly d := monomial b 1
  have hp : p ≠ 0 := by simp [p]
  refine ⟨p*f,I.mul_mem_left _ hI,?_,mul_ne_zero hp hn,?_⟩
  · rw [Finsupp.degree_add]
    exact (isHomogeneous_monomial _ rfl).mul hf
  · rw [m.degree_mul hp hn,hd]
    simp [p,m.degree_monomial]

theorem head_iff_term_mem (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) (a : Exponent d) :
    Head m I a ↔ term a ∈ initialIdeal m I := by
  classical
  constructor
  · intro h
    exact Ideal.subset_span ⟨a,h,rfl⟩
  · intro h
    have H : ∃ b, Head m I b ∧ b ≤ a := by
      simpa [initialIdeal,term,mem_ideal_span_monomial_image,support_monomial] using h
    obtain ⟨b,hb,hle⟩ := H
    simpa [tsub_add_cancel_of_le hle] using head_add (b := a-b) m hb

theorem head_normalized (m : MonomialOrder (Fin d)) {I : Ideal (Poly d)} {a : Exponent d}
    (h : Head m I a) (c : ℂ) :
    ∃ f ∈ I, f.IsHomogeneous a.degree ∧ coeff a f = c ∧
      ∀ b : Exponent d, (a ≺[m] b) → coeff b f = 0 := by
  obtain ⟨f,hi,hf,hn,hdeg⟩ := h
  have hlead : coeff a f ≠ 0 := hdeg ▸ ((m.coeff_degree_ne_zero_iff).mpr hn)
  let k := c / coeff a f
  refine ⟨C k * f,I.mul_mem_left _ hi,hf.C_mul _,?_,?_⟩
  · simp [k,coeff_C_mul,hlead]
  · intro b hb
    rw [coeff_C_mul,m.coeff_eq_zero_of_lt (hdeg.symm ▸ hb),mul_zero]

theorem finite_heads (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) :
    ∃ G : Finset (Exponent d), ∀ a, Head m I a ↔ ∃ b ∈ G, b ≤ a := by
  obtain ⟨G,hin,hcover⟩ := FormalInitial.finite_basis {a | Head m I a}
  refine ⟨G,fun a => ⟨hcover a,?_⟩⟩
  rintro ⟨b,hb,hle⟩
  simpa [tsub_add_cancel_of_le hle] using head_add (b := a-b) m (hin b hb)

def headLayer (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) (n : ℕ) : Finset (Exponent d) := by
  classical
  exact (Finsupp.finite_of_degree_le (σ := Fin d) n).toFinset.filter
    (fun a => a.degree = n ∧ Head m I a)

@[simp] theorem mem_headLayer {m : MonomialOrder (Fin d)} {I : Ideal (Poly d)} {n a} :
    a ∈ headLayer m I n ↔ a.degree = n ∧ Head m I a := by
  classical
  simp [headLayer]
  omega

def headProjection (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) (n : ℕ) :
    idealSlice I n →ₗ[ℂ] (↥(headLayer m I n) → ℂ) where
  toFun f a := coeff a.val f.val.val
  map_add' _ _ := by funext a; simp
  map_smul' _ _ := by funext a; simp

theorem headProjection_injective (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) (n : ℕ) :
    Function.Injective (headProjection m I n) := by
  intro x y h
  by_contra hn
  let f := x-y
  have h0 : f.val.val ≠ 0 := fun he => hn (sub_eq_zero.mp (Subtype.ext (Subtype.ext he) : x-y=0))
  have H := head_of_homogeneous m f.property f.val.property h0
  let a : ↥(headLayer m I n) := ⟨_,mem_headLayer.mpr H⟩
  apply ((m.coeff_degree_ne_zero_iff).mpr h0)
  change coeff a.val (x.val.val-y.val.val) = 0
  rw [coeff_sub,sub_eq_zero]
  exact congrFun h a

instance degreeSpace_finite (d n : ℕ) : FiniteDimensional ℂ (degreeSpace d n) := by
  classical
  let E := {a : Exponent d | a.degree ≤ n}
  letI : Fintype E := (Finsupp.finite_of_degree_le (σ := Fin d) n).fintype
  let P : degreeSpace d n →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun f a => coeff a.val f.val
      map_add' := by intro f g; funext a; simp
      map_smul' := by intro c f; funext a; simp }
  apply FiniteDimensional.of_injective P
  intro f g h
  apply Subtype.ext
  ext a
  by_cases ha : a ∈ E
  · exact congrFun h ⟨a,ha⟩
  · have hn : a.degree ≠ n := fun he => ha he.le
    rw [f.property.coeff_eq_zero hn,g.property.coeff_eq_zero hn]

set_option maxHeartbeats 800000 in
theorem finrank_idealSlice (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) (n : ℕ) :
    Module.finrank ℂ (idealSlice I n) = (headLayer m I n).card := by
  classical
  let A := ↥(headLayer m I n)
  have rows (a : A) : ∃ v : idealSlice I n, coeff a.val v.val.val = 1 ∧
      ∀ b : Exponent d, (a.val ≺[m] b) → coeff b v.val.val = 0 := by
    obtain ⟨ha,hhead⟩ := mem_headLayer.mp a.property
    obtain ⟨f,hi,hdeg,hc,hupper⟩ := head_normalized m hhead 1
    exact ⟨⟨⟨f,ha ▸ hdeg⟩,hi⟩,hc,hupper⟩
  choose v hc hupper using rows
  have independent : LinearIndependent ℂ v := by
    refine (Fintype.linearIndependent_iff (R := ℂ) (v := v)).mpr fun g hg i => ?_
    by_contra hn
    let F := Finset.univ.filter (fun a => g a ≠ 0)
    have hi : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
    obtain ⟨b,hb,hmax⟩ := F.exists_max_image (fun a => m.toSyn a.val) ⟨i,hi⟩
    have eq : (∑ a : A, g a * coeff b.val (v a).val.val) = 0 := by
      let l := (MvPolynomial.lcoeff ℂ b.val).comp
        ((IdealLimits.degreeSpace d n).subtype.comp (idealSlice I n).subtype)
      have he := congrArg l hg
      simpa [l,map_sum,map_smul] using he
    rw [Finset.sum_eq_single b] at eq
    · rw [hc, mul_one] at eq
      exact (Finset.mem_filter.mp hb).2 eq
    · intro a _ hne
      by_cases hz : g a = 0
      · simp [hz]
      · have hlt : m.toSyn a.val < m.toSyn b.val := lt_of_le_of_ne
            (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩))
            (fun he => hne (Subtype.ext (m.toSyn.injective he)))
        simp [hupper a b.val hlt]
    · simp
  letI : FiniteDimensional ℂ (idealSlice I n) := FiniteDimensional.of_injective
    (headProjection m I n) (headProjection_injective m I n)
  apply Nat.le_antisymm
  · have h := (headProjection m I n).finrank_le_finrank_of_injective (headProjection_injective m I n)
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using h
  · rw [← Fintype.card_coe]
    exact LinearIndependent.fintype_card_le_finrank (R := ℂ) (M := ↥(idealSlice I n))
      (ι := A) independent

theorem head_initial_iff (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) (a : Exponent d) :
    Head m (initialIdeal m I) a ↔ Head m I a := by
  classical
  constructor
  · rintro ⟨f,hi,_,hn,hd⟩
    have ha : a ∈ f.support := mem_support_iff.mpr (hd ▸ (m.coeff_degree_ne_zero_iff).mpr hn)
    obtain ⟨b,hb,hle⟩ := mem_ideal_span_monomial_image.mp hi a ha
    simpa [tsub_add_cancel_of_le hle] using head_add (b := a-b) m hb
  · intro h
    refine ⟨term a,(head_iff_term_mem m I a).mp h,
      isHomogeneous_monomial _ rfl,by simp [term],?_⟩
    simp [term,m.degree_monomial]

/-- Row pivots preserve the ordinary graded Hilbert function. -/
theorem hilbertValue_initial (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) (n : ℕ) :
    hilbertValue (initialIdeal m I) n = hilbertValue I n := by
  have E : headLayer m (initialIdeal m I) n = headLayer m I n := by
    ext a
    simp [head_initial_iff]
  have H := Submodule.finrank_quotient_add_finrank (idealSlice I n)
  have K := Submodule.finrank_quotient_add_finrank (idealSlice (initialIdeal m I) n)
  rw [finrank_idealSlice m I] at H
  rw [finrank_idealSlice m (initialIdeal m I), E] at K
  exact Nat.add_right_cancel (K.trans H.symm)

def generators (I : Ideal (Poly d)) : Finset (Exponent d) :=
  (FormalInitial.finite_basis {a | term a ∈ I}).choose

theorem generators_iff (I : Ideal (Poly d)) (a : Exponent d) :
    term a ∈ I ↔ ∃ b ∈ generators I, b ≤ a := by
  obtain ⟨inside,cover⟩ := (FormalInitial.finite_basis {b | term b ∈ I}).choose_spec
  constructor
  · exact cover a
  · rintro ⟨b,hb,hle⟩
    have h := I.mul_mem_left (term (a-b)) (inside b hb)
    simpa [term,monomial_mul,tsub_add_cancel_of_le hle] using h

def boxBound (G : Finset (Exponent d)) : ℕ := ∑ i : Fin d, G.sup (fun g => g i)

theorem uniform_head_bound (m : MonomialOrder (Fin d)) (H : ℕ → ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ I : Ideal (Poly d), (∀ n, hilbertValue I n = H n) →
      ∃ G : Finset (Exponent d), boxBound G ≤ D ∧
        ∀ a, Head m I a ↔ ∃ g ∈ G, g ≤ a := by
  classical
  let fin := finite_monomial_ideals_of_hilbert_function d H
  let D := fin.toFinset.sup (fun J => boxBound (generators J))
  refine ⟨D+1,by omega,?_⟩
  intro I hI
  let J := initialIdeal m I
  have hJ : J ∈ fin.toFinset := fin.mem_toFinset.mpr
    ⟨⟨_,rfl⟩,fun n => (hilbertValue_initial m I n).trans (hI n)⟩
  exact ⟨generators J,(Finset.le_sup (f := fun J => boxBound (generators J)) hJ).trans
    (Nat.le_succ _),fun a => (head_iff_term_mem m I a).trans (generators_iff J a)⟩

#print axioms uniform_head_bound
#print axioms finite_heads
#print axioms hilbertValue_initial
end ADMath.InitialIdeals
