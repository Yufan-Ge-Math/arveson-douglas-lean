import ADMath.ProjectiveInvariance
import ADMath.ConeSections
import ADMath.AffineGaussian

/-! Actual affine coordinates of the Hopf probability measure. Division at
zero gives the total coordinate map the value zero on the hyperplane at
infinity. The hyperplane has measure zero, as proved separately below. -/
noncomputable section
open MeasureTheory Set Metric Projectivization
open scoped ADMath.ProjectiveMeasure ENNReal
namespace ADMath.HopfCoordinates
open SphereMoments SphereLift ProjectiveMeasure FischerIdentity GaussianFischer
variable {s : ℕ}
local instance (s : ℕ) : MeasurableSpace (Space s) := borel (Space s)
local instance (s : ℕ) : BorelSpace (Space s) := ⟨rfl⟩

def ratio (x : Fin (s+1) → ℂ) : Fin s → ℂ := fun i => x i.succ / x 0

theorem ratio_scale (x : Fin (s+1) → ℂ) {c : ℂ} (hc : c ≠ 0) :
    ratio (c • x) = ratio x := by
  funext i; exact mul_div_mul_left _ _ hc

def coords (p : Base s) := ratio (fun i => p.rep i)
def domain (s : ℕ) : Set (Base s) := {p | p.rep 0 ≠ 0}

theorem rep_scale (x : Surface s) :
    ∃ c : ℂ, c ≠ 0 ∧ (hopf x).rep = c • (x:Space s) := by
  obtain ⟨c,h⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp (hopf x).mk_rep
  refine ⟨c,?_,h.symm⟩
  rintro rfl
  exact (hopf x).rep_nonzero (h.symm.trans (zero_smul ℂ _))

theorem coords_hopf (x : Surface s) :
    coords (hopf x) = ratio (fun i => (x:Space s) i) := by
  obtain ⟨c,hc,eq⟩ := rep_scale x
  unfold coords
  rw [eq]
  exact ratio_scale _ hc

theorem domain_hopf (x : Surface s) : hopf x ∈ domain s ↔ (x:Space s) 0 ≠ 0 := by
  obtain ⟨c,hc,eq⟩ := rep_scale x
  change (hopf x).rep 0 ≠ 0 ↔ _
  rw [eq]
  change c*(x:Space s) 0 ≠ 0 ↔ _
  simp [hc]

theorem open_domain (s : ℕ) : IsOpen (domain s) := by
  change IsOpen (hopf ⁻¹' domain s)
  have e : hopf ⁻¹' domain s = {x : Surface s | (x:Space s) 0 ≠ 0} := Set.ext domain_hopf
  rw [e]; exact isOpen_ne_fun (continuous_coord 0) continuous_const

theorem open_chart_preimage {U : Set (Fin s → ℂ)} (hU : IsOpen U) :
    IsOpen (domain s ∩ coords ⁻¹' U) := by
  change IsOpen (hopf ⁻¹' (domain s ∩ coords ⁻¹' U))
  let A : Set (Surface s) := {x | (x:Space s) 0 ≠ 0}
  have cont : ContinuousOn (fun x : Surface s => ratio (fun i => (x:Space s) i)) A :=
    continuousOn_pi.mpr (fun i => (continuous_coord i.succ).continuousOn.div
       (continuous_coord 0).continuousOn fun _ hx => hx)
  have h := cont.isOpen_inter_preimage (isOpen_ne_fun (continuous_coord 0) continuous_const) hU
  convert h using 1
  exact Set.ext fun x => and_congr (domain_hopf x) (by simp only [mem_preimage,coords_hopf])

theorem measurable_coords (s : ℕ) : Measurable (@coords s) := by
  classical
  apply measurable_of_isOpen
  intro U hU
  have e : coords ⁻¹' U = (domain s ∩ coords ⁻¹' U) ∪ (if (0:Fin s → ℂ) ∈ U then (domain s)ᶜ else ∅) := by
    classical
    ext p
    by_cases d : p ∈ domain s
    · by_cases h : (0:Fin s → ℂ) ∈ U <;> simp [d,h]
    · have z : p.rep 0 = 0 := not_ne_iff.mp d
      have ez : coords p = 0 := by funext i; simp [coords,ratio,z]
      by_cases h : (0:Fin s → ℂ) ∈ U <;> simp [d,h,ez]
  rw [e]
  exact (open_chart_preimage hU).measurableSet.union (by split <;> simp [(open_domain s).measurableSet])

theorem angular_gaussian (q : (Fin (s+1) → ℂ) → ℝ)
    (invar : ∀ (r : ℝ), 0 < r → ∀ x, q (r • x) = q x) :
    (∫ x : Surface s, q (fun i => (x:Space s) i) ∂probability s)*discArea^(s+1) =
      ∫ z, q z*density z := by
  let S := (surface s).real univ
  let G := (s.factorial:ℝ)/2
  have dim : Module.finrank ℝ (Space s) = 2*(s+1) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,finrank_euclideanSpace_fin]
  have hS : 0 < S := by
    change 0 < (volume : Measure (Space s)).toSphere.real univ
    rw [Measure.toSphere_real_apply_univ,dim]
    exact mul_pos (by positivity) (ENNReal.toReal_pos
      (Metric.measure_ball_pos (volume : Measure (Space s)) 0 zero_lt_one).ne' measure_ball_lt_top.ne)
  have hG : 0 < G := by dsimp [G]; positivity
  obtain ⟨c,ht⟩ := transfer s
  have eq (f : (Fin (s+1) → ℂ) → ℝ) (hf : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = f x) :
      (∫ x : Surface s, f (fun i => (x:Space s) i) ∂surface s)*G = c*∫ z, f z*density z := by
    have h := gaussian_sphere (volume : Measure (Space s)) (n := 0) dim
      (fun x => f (fun i => x i)) (by intro r hr x; simpa using hf r hr (fun i => x i))
    simp only [zero_add] at h
    refine h.symm.trans ?_
    simpa only [density_space] using ht (fun z => f z*density z)
  have h0 := eq (fun _ => 1) (by simp)
  have mass : (∫ z : Fin (s+1) → ℂ, density z) = discArea^(s+1) := by
    unfold density
    rw [integral_fintype_prod_eq_pow (Fin (s+1)) (fun z : ℂ => Real.exp (-‖z‖^2))]
    simp only [Fintype.card_fin]
    congr 1
    simpa using scalar_even_gaussian 0
  simp only [one_mul,mass,integral_const,smul_eq_mul,mul_one] at h0
  change S*G = c*discArea^(s+1) at h0
  have hq := eq q invar
  rw [probability,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  change S⁻¹ * _ * _ = _
  have hc : c ≠ 0 := by rintro rfl; rw [zero_mul] at h0; exact (mul_pos hS hG).ne' h0
  apply (mul_left_cancel₀ hc)
  let J := ∫ x : Surface s, q (fun i => (x:Space s) i) ∂surface s
  calc
    c * (S⁻¹ * J * discArea^(s+1)) = (J / S)*(c*discArea^(s+1)) := by ring
    _ = J*G := by rw [←h0]; field_simp; ring
    _ = _ := hq

theorem integral_chart (g : (Fin s → ℂ) → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    (∫ p, g (coords p) ∂projectiveVolume s) =
      ((s.factorial:ℝ)/discArea^s) * ∫ z, g z*((1+AffineGaussian.squareNorm z)^(s+1))⁻¹ := by
  have mp : (∫ p, g (coords p) ∂projectiveVolume s) =
      ∫ x : Surface s, g (ratio (fun i => (x:Space s) i)) ∂probability s := by
    have hm : Measurable (fun p : Base s => g (coords p)) := hg.measurable.comp (measurable_coords s)
    rw [projectiveVolume,integral_map (continuous_hopf s).measurable.aemeasurable hm.aestronglyMeasurable]
    simp only [coords_hopf]
  rw [mp]
  have H := angular_gaussian (fun x : Fin (s+1) → ℂ => g (ratio x)) (by
    intro r hr x
    exact congrArg g (ratio_scale x (Complex.ofReal_ne_zero.mpr hr.ne')))
  change _ * discArea^(s+1) = (∫ v, g (AffineGaussian.ratio v)*density v) at H
  rw [AffineGaussian.integral_ratio hg hgc,pow_succ] at H
  apply (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero s discArea_pos.ne') discArea_pos.ne'))
  rw [H]
  field_simp [discArea_pos.ne']; ring

#print axioms integral_chart

#print axioms angular_gaussian
end ADMath.HopfCoordinates
