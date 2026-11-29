import ADMath.SphereLift
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! Projective integration in the unit-sphere quotient model.
The projective probability measure is defined as the pushforward of
normalized Euclidean spherical measure. -/
noncomputable section
open Set Metric MeasureTheory MvPolynomial
namespace ADMath.ProjectiveMeasure
open SphereMoments SphereLift

variable {s : ℕ}
local instance (s : ℕ) : MeasurableSpace (Space s) := borel (Space s)
local instance (s : ℕ) : BorelSpace (Space s) := ⟨rfl⟩

abbrev Base (s : ℕ) := Projectivization ℂ (Space s)

theorem norm_unit (x : Surface s) : ‖(x : Space s)‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using x.property

def hopf (x : Surface s) : Base s := Projectivization.mk ℂ (x : Space s) <| by
  intro hx
  have h := norm_unit x
  rw [hx,norm_zero] at h
  norm_num at h

theorem hopf_surjective (s : ℕ) : Function.Surjective (hopf (s := s)) := by
  intro p
  let t : ℂ := ((‖p.rep‖)⁻¹ : ℝ)
  have hn := norm_pos_iff.mpr p.rep_nonzero
  have hnorm : ‖t • p.rep‖ = 1 := by
    simp [t,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),hn.ne']
  let x : Surface s := ⟨t • p.rep, by simpa only [mem_sphere,dist_zero_right] using hnorm⟩
  refine ⟨x, ?_⟩
  apply Eq.trans _ p.mk_rep
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨t,rfl⟩

theorem hopf_eq_iff (x y : Surface s) :
    hopf x = hopf y ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ (x:Space s) = c • (y:Space s) := by
  rw [hopf,hopf, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c,h⟩
    have hc := congrArg norm h
    rw [norm_smul,norm_unit,norm_unit,mul_one] at hc
    exact ⟨c,hc,h.symm⟩
  · rintro ⟨c,_,h⟩
    exact ⟨c,h.symm⟩

scoped instance (s : ℕ) : TopologicalSpace (Base s) :=
  TopologicalSpace.coinduced hopf inferInstance
scoped instance (s : ℕ) : MeasurableSpace (Base s) := borel (Base s)
scoped instance (s : ℕ) : BorelSpace (Base s) := ⟨rfl⟩

theorem continuous_hopf (s : ℕ) : Continuous (hopf (s := s)) := continuous_coinduced_rng

scoped instance (s : ℕ) : CompactSpace (Base s) := by
  constructor
  rw [← (hopf_surjective s).range_eq]
  exact isCompact_range (continuous_hopf s)

def projectiveVolume (s : ℕ) : Measure (Base s) := (probability s).map hopf

instance (s : ℕ) : IsProbabilityMeasure (projectiveVolume s) :=
  isProbabilityMeasure_map (continuous_hopf s).measurable.aemeasurable

def PhaseInvariant (f : Surface s → ℝ) : Prop :=
  ∀ x y : Surface s, ∀ c : ℂ, ‖c‖ = 1 → (x:Space s) = c • (y:Space s) → f x = f y

def descend (f : Surface s → ℝ) (p : Base s) : ℝ := f ((hopf_surjective s p).choose)

theorem descend_hopf {f : Surface s → ℝ} (h : PhaseInvariant f) (x : Surface s) :
    descend f (hopf x) = f x := by
  obtain ⟨c,hc,eq⟩ := (hopf_eq_iff _ _).mp (hopf_surjective s (hopf x)).choose_spec
  exact h _ _ c hc eq

theorem continuous_descend {f : Surface s → ℝ} (h : PhaseInvariant f) (hc : Continuous f) :
    Continuous (descend f) := by
  apply continuous_coinduced_dom.2
  simpa only [Function.comp_def,descend_hopf h] using hc

theorem integral_descend {f : Surface s → ℝ} (h : PhaseInvariant f) (hc : Continuous f) :
    (∫ p, descend f p ∂projectiveVolume s) = ∫ x, f x ∂probability s := by
  rw [projectiveVolume,integral_map (continuous_hopf s).measurable.aemeasurable
    (continuous_descend h hc).aestronglyMeasurable]
  simp only [descend_hopf h]

theorem continuous_coord (i : Fin (s+1)) : Continuous (fun x : Surface s => (x:Space s) i) :=
  ((continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (s+1) => ℂ)).continuous).comp continuous_subtype_val

theorem continuous_eval (p : Poly (s+1)) :
    Continuous (fun x : Surface s => eval (fun l => (x:Space s) l) p) := by
  simp_rw [eval_eq']
  exact continuous_finset_sum _ fun a _ => continuous_const.mul (continuous_finset_prod _ fun i _ => (continuous_coord i).pow _)

theorem continuous_valueSq (p : Poly (s+1)) : Continuous (valueSq p) := (continuous_eval p).norm.pow _

theorem phase_valueSq {n : ℕ} {p : Poly (s+1)} (hp : p.IsHomogeneous n) : PhaseInvariant (valueSq p) := by
  intro x y c hc he
  unfold valueSq
  rw [he]
  change ‖eval (fun i => c * (y : Space s) i) p‖^2 = _
  rw [eval_scale hp,norm_mul,norm_pow,hc,one_pow,one_mul]

/-- The precise Fischer moment on projective space with the quotient probability. -/
theorem projective_fischer_moment {n : ℕ} {p : Poly (s+1)} (hp : p.IsHomogeneous n) :
    fischerSq p = IntegratedLift.sphereFactor s n *
      ∫ x, descend (valueSq p) x ∂projectiveVolume s := by
  rw [integral_descend (phase_valueSq hp) (continuous_valueSq p)]
  exact FischerIdentity.homogeneous_sphere_average hp

#print axioms hopf_eq_iff
#print axioms projective_fischer_moment
end ADMath.ProjectiveMeasure
