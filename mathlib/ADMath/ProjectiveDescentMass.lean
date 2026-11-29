import ADMath.ProjectiveGluingEstimate

/-! The global L² descent estimate for finite local cochains on actual
projective balls. The hypotheses on the local cochains are precisely their
pointwise weighted bounds on the active tuples. -/
noncomputable section
open Metric Set MeasureTheory MvPolynomial
open scoped ADMath.ProjectiveMeasure ADMath.ProjectiveChordal NNReal
namespace ADMath.ProjectiveDescentMass
open ProjectiveChordal ProjectiveMeasure ProjectiveInvariance ProjectiveCutoffs MovingTensorNorm
open ProjectiveGluingEstimate ProjectiveLocalIntegral ResolutionFamily ResolutionEmbedding
open UnitaryResolution GluedDolbeault ProjectiveCurvature WienerBallDivision
variable {s n D : ℕ} {H : ℕ → ℕ}

private theorem image_bounded {f : Base s → ℝ} (hf : Continuous f) (S : Set (Base s)) : BddAbove (f '' S) := by
  obtain ⟨A,hA⟩ := (isCompact_univ : IsCompact (univ : Set (Base s))).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨A,by rintro _ ⟨x,_,rfl⟩; exact (le_abs_self _).trans (hA x (mem_univ _))⟩

theorem localSup_nonneg {f : Base s → ℝ} (hf : Continuous f) (h0 : ∀ x, 0≤f x) {t : ℝ}
    (ht : 0<t) (x : Base s) : 0≤localSup f t x :=
  (h0 x).trans (le_csSup (image_bounded hf _) ⟨x,mem_ball_self ht,rfl⟩)

theorem nearby_max {ι : Type*} (p : ι → Base s) {f : Base s → ℝ} (hf : Continuous f)
    {r b η : ℝ} (hr : 0<r) (hb : 0<b) (l : List ι) (x : Base s)
    (near : ∀ i∈l, dist x (p i)<2*(η*r)) :
    ShrinkingCochains.maximum (fun i => Real.sqrt (localSup f (b*r) (p i))) l ≤
      Real.sqrt (localSup f ((b+2*η)*r) x) := by
  induction l with
  | nil => exact Real.sqrt_nonneg _
  | cons i l ih =>
    apply max_le _ (ih (fun i hi => near i (List.mem_cons_of_mem _ hi)))
    apply Real.sqrt_le_sqrt
    apply csSup_le_csSup (image_bounded hf _) ((nonempty_ball.mpr (mul_pos hb hr)).image f)
    apply Set.image_mono
    intro y hy
    have hxi := near i (List.mem_cons_self)
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle_right y x (p i)]

def gradientConstant (s N : ℕ) (L η : ℝ) := 2*((s:ℝ)+1)*(1+2*(N:ℝ))*L/η

def cochainConstant (s N j : ℕ) (L η A : ℝ) :=
  (Fintype.card (KahlerForm.Face s):ℝ)*((N:ℝ)*(((N:ℝ)*s*gradientConstant s N L η)^j*A))^2

def meanConstant (s : ℕ) (b R : ℝ) := Real.exp ((s:ℝ)*R^2) * ProjectiveChartVolume.normalization s *
  (b+2*((s:ℝ)+1))^(2*s) / ProjectiveNeighborhoodVolume.lowerWeight s

/-- Identification of a global squared mass at one point with the finite
Dolbeault sum in a centered unitary frame, and the local size input only
on the tuples contributing at that point. -/
def PresentedAt (F : Finset (Base s)) (B : Matrices (s+1) D H) (j n : ℕ)
    (r b η A : ℝ) (f mass : Base s → ℝ) (x : Base s) : Prop :=
  ∃ U : Unitary s, center U=x ∧ ∃ v : List F → Z s → Vec (sizes (s+1) D H (j+1)),
    mass x = formSq B j r x (glued (fun p:F => chartCut F (η*r) U p.val) j v 0) ∧
    ∀ l, l.length=j+1 → (∀ i∈l, dist x i.val < 2*(η*r)) →
      valueSq U B r n (j+1) (v l 0) 0 ≤
        (A*ShrinkingCochains.maximum (fun i:F => Real.sqrt (localSup f (b*r) i.val)) l)^2

theorem local_bound {f mass : Base s → ℝ} (hf : Continuous f) (h0 : ∀ x, 0≤f x)
    {F : Finset (Base s)} {N : ℕ} {η r b A : ℝ} (hr : 0<r) (hη : 0<η) (hb : 0<b) (hA : 0≤A)
    {L : ℝ≥0} (hL : LipschitzWith L (model s)) (cov : ∀ x : Base s, ∃ p∈F, dist x p<η*r)
    (ov : ∀ x, (active F (η*r) x).card ≤ N) (B : Matrices (s+1) D H) (j n : ℕ) (x : Base s)
    (data : PresentedAt F B j n r b η A f mass x) :
    mass x ≤ (cochainConstant s N j L η A / r^(2*j))*localSup f ((b+2*η)*r) x := by
  obtain ⟨U,eq,v,hev,hv⟩ := data
  subst x
  let M := localSup f ((b+2*η)*r) (center U)
  have mp : 0≤M := localSup_nonneg hf h0 (by positivity) _
  have bounds (l) (hl : l.length=j+1) (hn : ∀ i∈l, dist (center U) i.val < 2*(η*r)) :
      valueSq U B r n (j+1) (v l 0) 0 ≤ (A*Real.sqrt M)^2 := by
    refine (hv l hl hn).trans ?_
    have mono := nearby_max (fun p:F => p.val) hf hr hb l (center U) hn
    have nonneg (l : List F) : 0 ≤ ShrinkingCochains.maximum
        (fun i:F => Real.sqrt (localSup f (b*r) i.val)) l := by
      cases l with
      | nil => exact le_rfl
      | cons i l => exact (Real.sqrt_nonneg _).trans (le_max_left ..)
    exact (sq_le_sq₀ (mul_nonneg hA (nonneg l)) (mul_nonneg hA (Real.sqrt_nonneg _))).mpr
      (mul_le_mul_of_nonneg_left mono hA)
  have e := pointwise_glued_energy hL F (mul_pos hη hr) cov ov B j n r U v
    (mul_nonneg hA (Real.sqrt_nonneg M)) bounds
  rw [hev]
  refine e.trans_eq ?_
  dsimp only
  change _ = (cochainConstant s N j L η A / r^(2*j))*M
  unfold cochainConstant gradientConstant
  have sc : 2*((s:ℝ)+1)*(1+2*(N:ℝ))*(L:ℝ)/(η*r) =
      (2*((s:ℝ)+1)*(1+2*(N:ℝ))*(L:ℝ)/η)/r := by ring
  rw [sc]
  simp only [mul_pow,div_pow,pow_mul,Real.sq_sqrt mp]
  ring

/-- Uniform L² control of the finite Dolbeault gluing expression, with the
expected factor r^(-2j) for its squared norm. -/
theorem global_bound {h : Poly (s+1)} (hom : h.IsHomogeneous n)
    {mass : Base s → ℝ} (hm : AEStronglyMeasurable mass (projectiveVolume s))
    {F : Finset (Base s)} {N : ℕ} {η r b A R : ℝ} (hr : 0<r) (hr1 : r≤1) (hη : 0<η)
    (hb : 0<b) (hA : 0≤A) (scale : (n:ℝ)*r^2≤R^2) (small : (b+2*η+2*((s:ℝ)+1))*r≤1)
    {L : ℝ≥0} (hL : LipschitzWith L (model s)) (cov : ∀ x : Base s, ∃ p∈F, dist x p<η*r)
    (ov : ∀ x, (active F (η*r) x).card ≤ N) (B : Matrices (s+1) D H) (j : ℕ)
    (data : ∀ x, PresentedAt F B j n r b η A (descend (SphereLift.valueSq h)) mass x) :
    Integrable mass (projectiveVolume s) ∧
    (∫ x, mass x ∂projectiveVolume s) ≤ (cochainConstant s N j L η A /r^(2*j) * meanConstant s (b+2*η) R)*
      ∫ x, descend (SphereLift.valueSq h) x ∂projectiveVolume s := by
  let f := descend (SphereLift.valueSq h)
  let K := cochainConstant s N j L η A/r^(2*j)
  have k0 : 0≤K := by dsimp [K,cochainConstant]; positivity
  have fc : Continuous f := continuous_descend (phase_valueSq hom) (continuous_valueSq h)
  have f0 := ProjectiveLocalIntegral.polynomial_nonneg h
  have bound (x) := local_bound fc f0 hr hη hb hA hL cov ov B j n x (data x)
  have nonneg (x) : 0≤mass x := by
    obtain ⟨U,_,v,eq,_⟩ := data x
    rw [eq,formSq]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have upper := (integrable_localSup fc f0 (t:=(b+2*η)*r) (by positivity)).const_mul K
  have mi : Integrable mass (projectiveVolume s) := upper.mono' hm
    (Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg (nonneg x)).trans_le (bound x))
  refine ⟨mi,?_⟩
  calc
    _ ≤ ∫ x, K*localSup f ((b+2*η)*r) x ∂projectiveVolume s := integral_mono mi upper bound
    _ = _ := integral_const_mul _ _
    _ ≤ K*(meanConstant s (b+2*η) R * ∫ x, f x ∂projectiveVolume s) :=
      mul_le_mul_of_nonneg_left (integrated_local_sup hom hr hr1 (by positivity) scale small) k0
    _ = _ := (mul_assoc ..).symm

#print axioms global_bound
end ADMath.ProjectiveDescentMass
