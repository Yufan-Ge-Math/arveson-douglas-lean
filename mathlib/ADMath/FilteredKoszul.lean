import ADMath.KoszulStrands
import ADMath.InitialIdeals

/-! The monomial filtration of a homogeneous polynomial Koszul strand. -/
noncomputable section
open MvPolynomial
open scoped MonomialOrder
namespace ADMath.FilteredKoszul
open KoszulStrands InitialIdeals

variable {d : ℕ}

private def faceFintype : (k : ℕ) → Fintype (Face k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => @instFintypeProd Bool (Face k) inferInstance (faceFintype k)

local instance {k : ℕ} : Fintype (Face k) := faceFintype k

def idxSum {d : ℕ} : {k : ℕ} → (Fin k → Exponent d) → Face k → Exponent d
  | 0, _, _ => 0
  | _+1, idx, (false,e) => idxSum (fun j => idx j.succ) e
  | _+1, idx, (true,e) => idx 0 + idxSum (fun j => idx j.succ) e

theorem idxSum_off {k : ℕ} (idx : Fin k → Exponent d) (e : Face k) (i : Fin d)
    (h : ∀ j, idx j i = 0) : idxSum idx e i = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases e with ⟨b,e⟩
    cases b <;> simp [idxSum,ih _ e (fun l => h l.succ),h]

theorem idxSum_on {k : ℕ} (v : Fin k → Fin d) (hv : Function.Injective v)
    (e : Face k) (i : Fin k) :
    idxSum (fun j => Finsupp.single (v j) 1) e (v i) = (bit e i).toNat := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rcases e with ⟨b,e⟩
    have ht := ih (fun l => v l.succ) (hv.comp (Fin.succ_injective _)) e
    have ho := idxSum_off (fun l : Fin k => Finsupp.single (v l.succ) 1) e (v 0)
      (fun l => Finsupp.single_eq_of_ne (fun he => Fin.succ_ne_zero l (hv he)))
    cases b <;> refine Fin.cases ?_ (fun l => ?_) i <;> simp [idxSum,bit,ho,ht,
      Finsupp.single_eq_of_ne (fun he => Fin.succ_ne_zero _ (hv he))]
    exact Finsupp.single_eq_of_ne (fun he => Fin.succ_ne_zero l (hv he).symm)

def faceIndex (e : Face d) : Exponent d := idxSum (fun i => Finsupp.single i 1) e

@[simp] theorem faceIndex_apply (e : Face d) (j : Fin d) : faceIndex e j = (bit e j).toNat :=
  idxSum_on id Function.injective_id e j

theorem idxSum_degree {k : ℕ} (v : Fin k → Fin d) (e : Face k) :
    (idxSum (fun j => Finsupp.single (v j) 1) e).degree = size e := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases e with ⟨b,e⟩
    cases b <;> simp [idxSum,size,Finsupp.degree_add,Finsupp.degree_single,ih (fun j => v j.succ) e]

@[simp] theorem faceIndex_degree (e : Face d) : (faceIndex e).degree = size e := idxSum_degree id e

theorem exterior_monomial {k : ℕ} (v : Fin k → Fin d) (e : Face k) :
    exteriorWeight (fun j => (X (v j) : Poly d)) e = IdealLimits.term
      (idxSum (fun j => Finsupp.single (v j) 1) e) := by
  induction k with
  | zero => simp [exteriorWeight,idxSum,IdealLimits.term]
  | succ k ih =>
    rcases e with ⟨b,e⟩
    cases b
    · exact ih (fun j => v j.succ) e
    · simp only [exteriorWeight,idxSum,ih (fun j => v j.succ) e]
      simp [IdealLimits.term,X,monomial_mul]

def twist (f : Face d → Poly d) (e : Face d) := IdealLimits.term (faceIndex e) * f e

theorem twist_differential (f : Face d → Poly d) :
    differential (fun _ => 1) (twist f) = twist (differential X f) := by
  have he (e : Face d) : exteriorWeight (fun j => (X j : Poly d)) e = IdealLimits.term (faceIndex e) :=
    exterior_monomial id e
  funext e
  change differential (fun _ => 1) (fun v => IdealLimits.term (faceIndex v) * f v) e = _
  simpa [twist,← he] using differential_twist (fun j => (X j : Poly d)) f e

theorem twist_injective : Function.Injective (@twist d) := by
  intro f g h
  funext e
  exact mul_left_cancel₀ (by simp [IdealLimits.term] : IdealLimits.term (faceIndex e) ≠ 0) (congrFun h e)

theorem scalar_coeff {k : ℕ} (a : Exponent d) (f : Face k → Poly d) (e) :
    coeff a (differential (fun _ => 1) f e) = differential (fun _ => 1) (fun v => coeff a (f v)) e := by
  induction k with
  | zero => simp [differential]
  | succ k ih =>
    rcases e with ⟨b,e⟩
    cases b <;> simp [differential,coeff_add,coeff_neg,ih]

def Strand (I : Ideal (Poly d)) (q p : ℕ) (f : Face d → Poly d) : Prop :=
  ∀ e, f e ∈ I ∧ (f e).IsHomogeneous q ∧ (f e ≠ 0 → size e = p)

theorem Strand.sub {I : Ideal (Poly d)} {q p : ℕ} {f g : Face d → Poly d}
    (hf : Strand I q p f) (hg : Strand I q p g) : Strand I q p (f-g) := by
  intro e
  obtain ⟨hI,hh,hp⟩ := hf e
  obtain ⟨kI,kh,kp⟩ := hg e
  refine ⟨I.sub_mem hI kI,(IdealLimits.degreeSpace d q).sub_mem hh kh,?_⟩
  intro hn
  by_contra he
  apply hn
  have h1 : f e = 0 := by_contra fun h => he (hp h)
  have h2 : g e = 0 := by_contra fun h => he (kp h)
  simp [Pi.sub_apply,h1,h2]

private theorem construction_mem {k : ℕ} (v : Fin k → Fin d) {I : Ideal (Poly d)} {q : ℕ}
    (f : Face k → Poly d) (hf : ∀ e, f e ∈ I ∧ (f e).IsHomogeneous q) (e) :
    differential (fun j => X (v j)) f e ∈ I ∧
      (differential (fun j => X (v j)) f e).IsHomogeneous (q+1) := by
  induction k with
  | zero => exact ⟨I.zero_mem,isHomogeneous_zero _ _ _⟩
  | succ k ih =>
    rcases e with ⟨b,e⟩
    cases b
    · have H := ih (fun l => v l.succ) (fun e => f (false,e)) (fun e => hf (false,e)) e
      exact ⟨I.add_mem H.1 (I.mul_mem_left _ (hf _).1),
        H.2.add (by simpa [add_comm] using (isHomogeneous_X ℂ (v 0)).mul (hf (true,e)).2)⟩
    · have H := ih (fun l => v l.succ) (fun e => f (true,e)) (fun e => hf (true,e)) e
      exact ⟨I.neg_mem H.1,(IdealLimits.degreeSpace d (q+1)).neg_mem H.2⟩

theorem differential_support {k : ℕ} (x : Fin k → Poly d) (f : Face k → Poly d)
    (e) (hn : differential x f e ≠ 0) : ∃ v, f v ≠ 0 ∧ size v = size e + 1 := by
  induction k with
  | zero => exact False.elim (hn rfl)
  | succ k ih =>
    rcases e with ⟨b,e⟩
    cases b
    · by_cases h : differential (fun j => x j.succ) (fun v => f (false,v)) e = 0
      · refine ⟨(true,e),?_,by simp [size,add_comm]⟩
        exact fun hh => hn (by simp [differential,h,hh])
      · obtain ⟨v,hv,hs⟩ := ih _ _ e h
        exact ⟨(false,v),hv,by simp [size,hs]⟩
    · obtain ⟨v,hv,hs⟩ := ih (fun j => x j.succ) (fun v => f (true,v)) e
        (by simpa [differential] using hn)
      exact ⟨(true,v),hv,by simp [size,hs]; omega⟩

theorem Strand.boundary {I : Ideal (Poly d)} {q p : ℕ} {f : Face d → Poly d}
    (hf : Strand I q (p+1) f) : Strand I (q+1) p (differential X f) := by
  intro e
  obtain ⟨hi,hh⟩ := construction_mem id f (fun e => ⟨(hf e).1,(hf e).2.1⟩) e
  refine ⟨hi,hh,fun hn => ?_⟩
  obtain ⟨v,hv,hs⟩ := differential_support X f e hn
  exact Nat.add_right_cancel (hs.symm.trans ((hf v).2.2 hv))

def AtMost (m : MonomialOrder (Fin d)) (a : Exponent d) (f : Face d → Poly d) : Prop :=
  ∀ e t, coeff t (twist f e) ≠ 0 → (t ≼[m] a)

def slice (a : Exponent d) (f : Face d → Poly d) (e : Face d) : ℂ := coeff a (twist f e)

theorem slice_boundary (a : Exponent d) (f : Face d → Poly d) :
    slice a (differential X f) = differential (fun _ => 1) (slice a f) := by
  funext e
  rw [slice,←twist_differential,scalar_coeff]
  rfl

theorem slice_entry (a : Exponent d) (f : Face d → Poly d) (e) :
    slice a f e = if faceIndex e ≤ a then coeff (a - faceIndex e) (f e) else 0 := by
  simp [slice,twist,IdealLimits.term,coeff_monomial_mul']

theorem leading_slice {m : MonomialOrder (Fin d)} {I : Ideal (Poly d)}
    {a : Exponent d} {q p : ℕ} {f : Face d → Poly d} (hf : Strand I q p f)
    (top : AtMost m a f) {e : Face d} (hn : slice a f e ≠ 0) :
    faceIndex e ≤ a ∧ size e = p ∧ (a - faceIndex e).degree = q ∧
      Head m I (a-faceIndex e) ∧ a.degree = q+p := by
  rw [slice_entry] at hn
  split at hn
  next hle =>
    have nz : f e ≠ 0 := fun hz => hn (by rw [hz,coeff_zero])
    have H := head_of_homogeneous m (hf e).1 (hf e).2.1 nz
    have pos : m.toSyn (faceIndex e + m.degree (f e)) ≤ m.toSyn a := by
      apply top e
      simpa [twist,IdealLimits.term,coeff_monomial_mul] using (m.coeff_degree_ne_zero_iff).mpr nz
    have key : m.degree (f e) = a - faceIndex e := by
      apply m.toSyn.injective
      apply le_antisymm _ (m.le_degree (mem_support_iff.mpr hn))
      rw [← add_tsub_cancel_of_le hle, map_add, map_add,add_le_add_iff_left] at pos
      exact pos
    rw [key] at H
    refine ⟨hle,(hf e).2.2 nz,H.1,H.2,?_⟩
    have sum := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
    rw [Finsupp.degree_add,faceIndex_degree,H.1,(hf e).2.2 nz] at sum
    omega
  next => exact False.elim (hn rfl)

theorem slice_strand {m : MonomialOrder (Fin d)} {I : Ideal (Poly d)} {G : Finset (Exponent d)}
    (heads : ∀ a, Head m I a ↔ ∃ g ∈ G, g ≤ a) {a : Exponent d} {q p : ℕ}
    {f : Face d → Poly d} (hf : Strand I q p f) (top : AtMost m a f) :
    InStrand G a p (slice a f) := by
  intro e he
  obtain ⟨hs,hp,_,hJ,_⟩ := leading_slice hf top he
  obtain ⟨g,hg,hlt⟩ := (heads _).mp hJ
  refine ⟨hp,g,hg,fun j => ?_⟩
  have hj := hlt j
  have hj' := hs j
  simp only [Finsupp.tsub_apply,faceIndex_apply] at hj hj'
  omega

private theorem lift_entry {m : MonomialOrder (Fin d)} {I : Ideal (Poly d)}
    {G : Finset (Exponent d)} (heads : ∀ a, Head m I a ↔ ∃ g ∈ G, g ≤ a)
    {a : Exponent d} {q p : ℕ} (ht : a.degree = q+p) {h : Face d → ℂ}
    (inH : InStrand G a p h) (e : Face d) :
    ∃ f : Poly d, f ∈ I ∧ f.IsHomogeneous q ∧ (f ≠ 0 → size e = p) ∧
      coeff a (IdealLimits.term (faceIndex e) * f) = h e ∧
      ∀ t, coeff t (IdealLimits.term (faceIndex e) * f) ≠ 0 → (t ≼[m] a) := by
  by_cases he : h e = 0
  · exact ⟨0,I.zero_mem,isHomogeneous_zero _ _ _, by simp,by simp [he],by simp⟩
  obtain ⟨hp,g,hg,H⟩ := inH e he
  have hs : faceIndex e ≤ a := fun j => by
    have := H j
    simp only [faceIndex_apply]
    omega
  have hd : (a-faceIndex e).degree = q := by
    have eq := congrArg Finsupp.degree (add_tsub_cancel_of_le hs)
    rw [Finsupp.degree_add,faceIndex_degree,hp,ht] at eq
    omega
  have hJ := (heads (a-faceIndex e)).mpr ⟨g,hg,fun j => by
    have := H j
    simp only [Finsupp.tsub_apply,faceIndex_apply]
    omega⟩
  obtain ⟨f,hi,hh,hc,hu⟩ := head_normalized m hJ (h e)
  refine ⟨f,hi,hd ▸ hh,fun _ => hp,?_,?_⟩
  · simp [IdealLimits.term,coeff_monomial_mul',hs,hc]
  · intro t hn
    simp [IdealLimits.term,coeff_monomial_mul'] at hn
    have hb : m.toSyn (t-faceIndex e) ≤ m.toSyn (a-faceIndex e) :=
      le_of_not_gt (fun lt => hn.2 (hu _ lt))
    have hsum := add_le_add_left hb (m.toSyn (faceIndex e))
    simpa only [←map_add,add_tsub_cancel_of_le hn.1,add_tsub_cancel_of_le hs] using hsum

theorem lift_slice {m : MonomialOrder (Fin d)} {I : Ideal (Poly d)}
    {G : Finset (Exponent d)} (heads : ∀ a, Head m I a ↔ ∃ g ∈ G, g ≤ a)
    {a : Exponent d} {q p : ℕ} (ht : a.degree = q+p) {h : Face d → ℂ}
    (inH : InStrand G a p h) :
    ∃ f, Strand I q p f ∧ slice a f = h ∧ AtMost m a f := by
  choose f hi hh hp hc hu using lift_entry heads ht inH
  exact ⟨f,fun e => ⟨hi e,hh e,hp e⟩,funext hc,hu⟩

@[simp] theorem slice_zero (a : Exponent d) : slice a (0 : Face d → Poly d) = 0 := by
  funext e
  simp [slice,twist]

theorem slice_sub (a : Exponent d) (f g : Face d → Poly d) :
    slice a (f-g) = slice a f - slice a g := by
  funext e
  simp [slice,twist,mul_sub,coeff_sub]

theorem AtMost.boundary {m : MonomialOrder (Fin d)} {a : Exponent d} {f : Face d → Poly d}
    (hf : AtMost m a f) : AtMost m a (differential X f) := by
  intro e t hn
  by_contra ht
  have h0 : slice t f = 0 := by
    funext v
    by_contra hz
    exact ht (hf v t hz)
  apply hn
  change slice t (differential X f) e = 0
  rw [slice_boundary,h0]
  exact differential_zero _ _

theorem AtMost.sub {m : MonomialOrder (Fin d)} {a : Exponent d} {f g : Face d → Poly d}
    (hf : AtMost m a f) (hg : AtMost m a g) : AtMost m a (f-g) := by
  intro e t hn
  by_contra ht
  have hf0 : slice t f e = 0 := by_contra fun hh => ht (hf e t hh)
  have hg0 : slice t g e = 0 := by_contra fun hh => ht (hg e t hh)
  apply hn
  change slice t (f-g) e = 0
  rw [slice_sub,Pi.sub_apply,hf0,hg0,sub_zero]

theorem maximal_term (m : MonomialOrder (Fin d)) (f : Face d → Poly d) (hn : f ≠ 0) :
    ∃ a, (∃ e, slice a f e ≠ 0) ∧ AtMost m a f := by
  classical
  let S := Finset.univ.biUnion (fun e => (twist f e).support)
  have hS : S.Nonempty := by
    by_contra h
    apply hn
    apply twist_injective
    funext e
    ext a
    have ha : coeff a (twist f e) = 0 := by
      by_contra hz
      exact h ⟨a,Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,mem_support_iff.mpr hz⟩⟩
    rw [ha]
    simp [twist]
  obtain ⟨a,ha,hmax⟩ := S.exists_max_image m.toSyn hS
  obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp ha
  exact ⟨a,⟨e,mem_support_iff.mp he⟩,fun e t h =>
    hmax t (Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,mem_support_iff.mpr h⟩)⟩

theorem zero_strand (I : Ideal (Poly d)) (q p : ℕ) : Strand I q p 0 := fun _ =>
  ⟨I.zero_mem,isHomogeneous_zero _ _ _,by simp⟩

theorem Strand.add {I : Ideal (Poly d)} {q p : ℕ} {f g : Face d → Poly d}
    (hf : Strand I q p f) (hg : Strand I q p g) : Strand I q p (f+g) := by
  intro e
  refine ⟨I.add_mem (hf e).1 (hg e).1,(hf e).2.1.add (hg e).2.1,fun h => ?_⟩
  by_cases hz : f e = 0
  · exact (hg e).2.2 (fun hh => h (by simp [hz,hh]))
  · exact (hf e).2.2 hz

theorem boundary_add (f g : Face d → Poly d) :
    differential X (f+g) = differential X f + differential X g := funext (differential_add X f g)

theorem boundary_sub (f g : Face d → Poly d) :
    differential X (f-g) = differential X f - differential X g := by
  funext e
  change differential X (fun v => f v - g v) e = _
  simp [sub_eq_add_neg,differential_add,differential_neg]

set_option maxHeartbeats 650000 in
/-- Exactness transfers from the monomial strands to the polynomial strands
by successively reducing the largest multidegree in the chosen term order. -/
theorem filtered_koszul_exact (m : MonomialOrder (Fin d)) (I : Ideal (Poly d))
    (G : Finset (Exponent d)) (heads : ∀ a, Head m I a ↔ ∃ g ∈ G, g ≤ a)
    {p q : ℕ} (high : boxBound G < (q+1)+p) (f : Face d → Poly d)
    (hf : Strand I (q+1) p f) (cycle : differential X f = 0) :
    ∃ u, Strand I q (p+1) u ∧ differential X u = f := by
  classical
  have zeroCase : ∃ u, Strand I q (p+1) u ∧ differential X u = 0 :=
    ⟨0,zero_strand I q (p+1),funext (differential_zero X)⟩
  have solve (k : m.syn) : ∀ (g : Face d → Poly d), Strand I (q+1) p g →
      differential X g = 0 → ∀ a : Exponent d, m.toSyn a = k →
      (∃ e, slice a g e ≠ 0) → AtMost m a g →
      ∃ u, Strand I q (p+1) u ∧ differential X u = g := by
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      intro g hg hcycle a ha nonempty upper
      obtain ⟨e,he⟩ := nonempty
      obtain ⟨_,_,_,_,ht⟩ := leading_slice hg upper he
      have hdeg : a.degree = ∑ j, a j := by
        exact Finsupp.sum_fintype a (fun _ n => n) (fun _ => rfl)
      have large : boxBound G < ∑ j, a j := by omega
      have scycle : differential (fun _ => 1) (slice a g) = 0 := by
        rw [← slice_boundary,hcycle,slice_zero]
      obtain ⟨u,hu,du⟩ := monomial_strand_exact G a large p (slice a g)
        (slice_strand heads hg upper) scycle
      obtain ⟨v,hv,hvSlice,hvTop⟩ := lift_slice heads (show a.degree=q+(p+1) by omega) hu
      let r := g - differential X v
      have hr : Strand I (q+1) p r := hg.sub hv.boundary
      have rCycle : differential X r = 0 := by
        rw [show r=g-differential X v from rfl,boundary_sub,hcycle,show differential X (differential X v)=0
          from funext (differential_sq X v),sub_zero]
      have rHit : slice a r = 0 := by
        rw [show r=g-differential X v from rfl,slice_sub,slice_boundary,hvSlice,du,sub_self]
      have rTop : AtMost m a r := upper.sub hvTop.boundary
      have ex : ∃ w, Strand I q (p+1) w ∧ differential X w = r := by
        by_cases rz : r = 0
        · exact rz ▸ zeroCase
        obtain ⟨b,⟨ee,hh⟩,ub⟩ := maximal_term m r rz
        have lt : m.toSyn b < k := by
          rw [← ha]
          apply lt_of_le_of_ne (rTop ee b hh)
          intro hba
          exact hh (m.toSyn.injective hba ▸ congrFun rHit ee)
        exact ih (m.toSyn b) lt r hr rCycle b rfl ⟨ee,hh⟩ ub
      obtain ⟨w,hw,eqw⟩ := ex
      exact ⟨w+v,hw.add hv,by rw [boundary_add,eqw,show r=g-differential X v from rfl,sub_add_cancel]⟩
  by_cases hz : f=0
  · exact hz ▸ zeroCase
  obtain ⟨a,ha,top⟩ := maximal_term m f hz
  exact solve _ f hf cycle a rfl ha top

/-- Uniform high-degree acyclicity of the Koszul strands throughout one
actual Hilbert-function family of homogeneous polynomial ideals. -/
theorem uniform_koszul_exact (m : MonomialOrder (Fin d)) (H : ℕ → ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ I : Ideal (Poly d), (∀ n, IdealLimits.hilbertValue I n = H n) →
      ∀ p q, D < (q+1)+p → ∀ f : Face d → Poly d,
      Strand I (q+1) p f → differential X f = 0 →
      ∃ u, Strand I q (p+1) u ∧ differential X u = f := by
  obtain ⟨D,hD,h⟩ := uniform_head_bound m H
  refine ⟨D,hD,fun I hi p q large f hf hc => ?_⟩
  obtain ⟨G,hG,heads⟩ := h I hi
  exact filtered_koszul_exact m I G heads (hG.trans_lt large) f hf hc

#print axioms filtered_koszul_exact
#print axioms uniform_koszul_exact
#print axioms lift_slice
#print axioms twist_differential
end ADMath.FilteredKoszul
