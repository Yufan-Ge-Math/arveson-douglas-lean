import ADMath.ScalarChernTwist

/-! Uniformly normalized moving projective slot matrices about an arbitrary
affine center. All parameters of the scaled germ stay bounded as r tends
to zero or the center tends to infinity. -/
noncomputable section
open Matrix Filter Set
open scoped ComplexConjugate ContDiff Topology
namespace ADMath.TranslatedSlotScale
open ProjectiveCurvature ChartGreen
variable {s : ℕ}

abbrev U (s : ℕ) := Slot s → ℂ
abbrev M (s : ℕ) := Matrix (Slot s) (Slot s) ℂ
abbrev Param (s : ℕ) := ℝ × ℝ × U s × (Slot s → Slot s → ℂ)

def safeInv (x : ℝ) := Real.smoothTransition (4*x-1) * x⁻¹

theorem safe_smooth : ContDiff ℝ ∞ safeInv := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x=0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)] with y hy
    simp [safeInv,Real.smoothTransition.zero_of_nonpos (by linarith : 4*y-1≤0)]
  · exact (Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const)).mul (contDiffAt_id.inv h)

theorem safe_eq {x : ℝ} (hx : 1/2 ≤ x) : safeInv x = x⁻¹ := by
  rw [safeInv,Real.smoothTransition.one_of_one_le (by linarith),one_mul]

def direction (w : Z s) : U s
  | none => 0
  | some i => conj (w i)

def ell (b : U s) (w : Z s) : ℂ :=
  ∑ i, (conj (b i)*direction w i + conj (direction w i)*b i)

def square (w : Z s) : ℂ := ∑ i, conj (direction w i)*direction w i

def tau (p : Param s) (w : Z s) : ℂ := ell p.2.2.1 w + (p.1:ℂ)*(p.2.1:ℂ)*square w

def denom (p : Param s) (w : Z s) : ℂ := 1 + (p.1:ℂ)*tau p w

def numerator (p : Param s) (w : Z s) (i j : Slot s) : ℂ :=
  direction w i * conj (p.2.2.1 j) + p.2.2.1 i * conj (direction w j) +
    (p.1:ℂ)*(p.2.1:ℂ)*direction w i*conj (direction w j)

def quotient (p : Param s) (w : Z s) : M s := fun i j =>
  (safeInv (denom p w).re : ℂ) * (numerator p w i j - tau p w * p.2.2.2 i j)

def scaled (p : Param s) (w : Z s) : M s :=
  1 + (1-(p.1:ℂ)) • (quotient p w * ((1-Matrix.of p.2.2.2)+(p.1:ℂ) • Matrix.of p.2.2.2))

def param (r : ℝ) (z : Z s) : Param s :=
  (r,(den 1 z)⁻¹,(fun i => aff z i / (den 1 z : ℂ)),Matrix.of (projector z))

theorem direction_zero (i : Slot s) : direction (0 : Z s) i = 0 := by cases i <;> simp [direction]
theorem denom_zero (p : Param s) : denom p 0 = 1 := by simp [denom,tau,ell,square,direction_zero]
theorem scaled_zero (p : Param s) : scaled p 0 = 1 := by
  have q : quotient p 0 = 0 := by ext i j; simp [quotient,numerator,tau,ell,square,direction_zero]
  simp [scaled,q]

theorem aff_translate (r : ℝ) (z w : Z s) (i : Slot s) :
    aff (z+r•w) i = aff z i + (r:ℂ)*direction w i := by
  cases i <;> simp [aff,direction,Complex.real_smul]

private theorem squared_translate (r : ℝ) (a : U s) (w : Z s) :
    (∑ i, conj (a i+(r:ℂ)*direction w i)*(a i+(r:ℂ)*direction w i)) =
      (∑ i, conj (a i)*a i) + (r:ℂ)*ell a w+(r:ℂ)^2*square w := by
  simp only [ell,square,map_add,map_mul,Complex.conj_ofReal,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem scaled_ell (r : ℝ) (z w : Z s) :
    ell (param r z).2.2.1 w = (den 1 z:ℂ)⁻¹ * ell (aff z) w := by
  simp only [ell,param,map_div₀,Complex.conj_ofReal,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem denom_formula (r : ℝ) (z w : Z s) :
    denom (param r z) w = (den 1 (z+r•w):ℂ)/(den 1 z:ℂ) := by
  have h := aff_sqnorm (z+r•w)
  simp only [aff_translate,squared_translate,aff_sqnorm] at h
  have nz : (den 1 z : ℂ) ≠ 0 := by exact_mod_cast (den_pos 1 z).ne'
  rw [←h,denom,tau,scaled_ell]
  change 1+(r:ℂ)*(_+(r:ℂ)*((den 1 z)⁻¹:ℝ)*_) = _
  push_cast
  field_simp [nz]
  ring

private theorem q_formula (r : ℝ) (z w : Z s) (h : 1/2 ≤ (denom (param r z) w).re) (i j : Slot s) :
    projector z i j + (r:ℂ)*quotient (param r z) w i j = projector (z+r•w) i j := by
  have a : (den 1 z:ℂ) ≠ 0 := by exact_mod_cast (den_pos 1 z).ne'
  have b : (den 1 (z+r•w):ℂ) ≠ 0 := by exact_mod_cast (den_pos 1 (z+r•w)).ne'
  have e := denom_formula r z w
  have re : (denom (param r z) w).re = den 1 (z+r•w)/den 1 z := by
    rw [e,←Complex.ofReal_div,Complex.ofReal_re]
  have dr : (den 1 (z+r•w):ℂ) = (den 1 z:ℂ)*(1+(r:ℂ)*tau (param r z) w) := by
    change (den 1 (z+r•w):ℂ) = (den 1 z:ℂ)*denom (param r z) w
    rw [e]; field_simp
  change projector z i j + (r:ℂ)*((safeInv (denom (param r z) w).re : ℂ) *
      (numerator (param r z) w i j - tau (param r z) w * projector z i j)) = _
  have num : numerator (param r z) w i j = (direction w i*conj (aff z j) + aff z i*conj (direction w j) +
      (r:ℂ)*direction w i*conj (direction w j))/(den 1 z : ℂ) := by
    simp only [numerator,param,map_div₀,Complex.conj_ofReal,Complex.ofReal_inv]
    field_simp [a]
  rw [safe_eq h,re,Complex.ofReal_inv,Complex.ofReal_div,num]
  simp only [projector,aff_translate,map_add,map_mul,Complex.conj_ofReal]
  have nz : 1+(r:ℂ)*tau (param r z) w ≠ 0 := (mul_ne_zero_iff.mp (dr ▸ b)).2
  rw [dr]
  field_simp [a,nz]
  ring

def slot (r : ℝ) (z : Z s) : M s := Matrix.of (transverse r z)
private theorem slot_expr (r : ℝ) (z : Z s) : slot r z =
    (r:ℂ) • (1:M s) + (1-(r:ℂ)) • Matrix.of (projector z) := by
  ext i j
  simp only [slot,transverse,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]

private theorem base_product (r : ℝ) (z : Z s) :
    ((1-Matrix.of (projector z))+(r:ℂ) • Matrix.of (projector z))*slot r z = (r:ℂ) • (1:M s) := by
  let P := Matrix.of (projector z)
  have sq : P*P=P := by ext i j; exact projector_idempotent z i j
  rw [slot_expr]
  change ((1-P)+(r:ℂ) • P)*((r:ℂ) • 1+(1-(r:ℂ)) • P) = _
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,sub_mul,one_mul,mul_one,sq,smul_sub,
    smul_smul,sub_self,smul_zero,add_zero]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.zero_apply,smul_eq_mul]
  ring

theorem scaled_translate (r : ℝ) (z w : Z s) (h : 1/2 ≤ (denom (param r z) w).re) :
    scaled (param r z) w * slot r z = slot r (z+r•w) := by
  let P := Matrix.of (projector z)
  have q : P+(r:ℂ) • quotient (param r z) w = Matrix.of (projector (z+r•w)) := by
    ext i j; exact q_formula r z w h i j
  change (1+(1-(r:ℂ)) • (quotient (param r z) w*((1-P)+(r:ℂ) • P)))*slot r z = _
  rw [add_mul,one_mul,smul_mul_assoc,Matrix.mul_assoc,base_product,mul_smul_comm,mul_one,slot_expr,slot_expr,←q]
  simp only [smul_add,smul_smul]
  abel

#print axioms scaled_translate
end ADMath.TranslatedSlotScale
