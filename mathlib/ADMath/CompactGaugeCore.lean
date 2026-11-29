import ADMath.AffineExhaustion

/-! Convergence in rectangular variable gauges on a common compact set.
Coordinate strong convergence of the compact affine graph approximation
implies genuine strong convergence in every continuous gauge. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ADMath.CompactGaugeCore
open ProjectiveCurvature ChartGreen ChartFormsGreen AffineMollifierCore AffineJointCore MollifierL2
variable {s a c r : ℕ}

def onGauge (G : Fin r → Fin a → Scalar s) (u : Section s a) := zeroOrder G u

def WeightedSmall (G : Fin r → Fin a → Scalar s) (f : ℕ → Section s a) : Prop :=
  ∀ j, Small (fun n => onGauge G (f n) j)

theorem small_of_compact {G : Fin r → Fin a → Scalar s} (hG : ∀ j m, Continuous (G j m))
    {f : ℕ → Section s a} (hf : ∀ m, Small (fun n => f n m))
    {K : Set (Z s)} (hc : IsCompact K) (cs : ∀ n m, Function.support (f n m) ⊆ K) :
    WeightedSmall G f := fun j => Small.sum Finset.univ (fun m _ => (hf m).mulOn (hG j m) hc (fun n => cs n m))

def common (u : Section s a) : Set (Z s) := ⋃ m, enlarged (u m)

theorem common_compact {u : Section s a} (cu : ∀ m, HasCompactSupport (u m)) : IsCompact (common u) :=
  isCompact_iUnion fun m => enlarged_compact (cu m)

theorem off_common {u : Section s a} (cu : ∀ m, HasCompactSupport (u m)) {z : Z s}
    (hz : z ∉ common u) (n : ℕ) (m : Fin a) : z ∉ tsupport (moll n (u m)) :=
  fun h => hz (mem_iUnion.mpr ⟨m,closure_minimal (moll_support n (u m)) (enlarged_compact (cu m)).isClosed h⟩)

theorem differential_off (b : Bool) (L : Symbol s a c) (B : Fin c → Fin a → Scalar s)
    {u : Section s a} (cu : ∀ m, HasCompactSupport (u m)) {z : Z s} (hz : z ∉ common u)
    (n : ℕ) (j : Fin c) : differential b L B (fun m => moll n (u m)) j z = 0 := by
  have hd (i m) : wirtinger b i (moll n (u m)) z = 0 := by
    change (2:ℂ)⁻¹ * (fderiv ℝ _ z (Pi.single i 1) + _ * fderiv ℝ _ z (Pi.single i Complex.I)) = 0
    simp [fderiv_of_not_mem_tsupport (𝕜 := ℝ) (off_common cu hz n m)]
  simp only [differential,hd,zeroOrder,image_eq_zero_of_nmem_tsupport (off_common cu hz n _),
    mul_zero,Finset.sum_const_zero,add_zero]

theorem weighted_graph_small {G : Fin r → Fin c → Scalar s} (hG : ∀ j m, Continuous (G j m))
    {b : Bool} {L : Symbol s a c} {B : Fin c → Fin a → Scalar s}
    {u : Section s a} {v : Section s c} (h : Weak b L B u v)
    (hB : ∀ j m, Continuous (B j m)) (hu : ∀ m, MemLp (u m) 2 volume)
    (cu : ∀ m, HasCompactSupport (u m)) (hv : ∀ j, MemLp (v j) 2 volume)
    (cv : ∀ j, HasCompactSupport (v j)) :
    WeightedSmall G (fun n j z => differential b L B (fun m => moll n (u m)) j z - v j z) := by
  apply small_of_compact hG (graph_small h hB hu cu hv)
    (K := common u ∪ ⋃ j, tsupport (v j)) ((common_compact cu).union (isCompact_iUnion (fun j => (cv j).isCompact)))
  intro n j z hz
  by_contra hn
  have hu' : z ∉ common u := fun h => hn (Or.inl h)
  have hv' : z ∉ tsupport (v j) := fun h => hn (Or.inr (mem_iUnion.mpr ⟨j,h⟩))
  exact hz (by simp [differential_off b L B cu hu' n j,image_eq_zero_of_nmem_tsupport hv'])

theorem weighted_input_small {G : Fin r → Fin a → Scalar s} (hG : ∀ j m, Continuous (G j m))
    {u : Section s a} (hu : ∀ m, MemLp (u m) 2 volume) (cu : ∀ m, HasCompactSupport (u m)) :
    WeightedSmall G (fun n m z => moll n (u m) z-u m z) := by
  apply small_of_compact hG (fun m => moll_small (hu m)) (common_compact cu)
  exact fun n m z hz => mem_iUnion.mpr ⟨m,difference_support n (u m) hz⟩

end ADMath.CompactGaugeCore
