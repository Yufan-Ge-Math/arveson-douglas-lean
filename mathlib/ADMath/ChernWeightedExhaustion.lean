import ADMath.CompactGaugeCore

/-! Scalar exhaustion in a variable rectangular fiber gauge, shared across
exterior degrees. Exterior symbols commute with the fiber gauge, so cutoff
errors converge without a global condition number for the metric. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace ADMath.ChernWeightedExhaustion
open ProjectiveCurvature ChartGreen ChartFormsGreen MatrixExteriorBochner
open AffineMollifierCore AffineJointCore WeakSymbolCutoff ChernJointCore CompactGaugeCore
variable {s q r : ℕ}

abbrev Gauge (s q r : ℕ) := Fin r → Fin q → Scalar s

def read (G : Gauge s q r) (u : Forms s q) (J : Faces s) (k : Fin r) (z : Z s) : ℂ :=
  ∑ m, G k m z * u J m z

def fiberwise (G : Gauge s q r) : Fin (rank s r) → Fin (rank s q) → Scalar s :=
  fun j m z =>
    let J := (coding s r).symm j
    let K := (coding s q).symm m
    if J.1=K.1 then G J.2 K.2 z else 0

theorem fiberwise_cont {G : Gauge s q r} (hG : ∀ k m, Continuous (G k m)) :
    ∀ j m, Continuous (fiberwise G j m) := by
  intro j m
  change Continuous (fun z => if ((coding s r).symm j).1 = ((coding s q).symm m).1 then G ((coding s r).symm j).2 ((coding s q).symm m).2 z else 0)
  by_cases h : ((coding s r).symm j).1 = ((coding s q).symm m).1
  · simpa [fiberwise,h] using hG ((coding s r).symm j).2 ((coding s q).symm m).2
  · simp only [fiberwise,if_neg h]; exact continuous_const

theorem read_pack (G : Gauge s q r) (u : Forms s q) (J : Faces s) (k : Fin r) (z : Z s) :
    onGauge (fiberwise G) (pack u) (coding s r (J,k)) z = read G u J k z := by
  unfold onGauge zeroOrder
  rw [← (coding s q).sum_comp]
  simp [fiberwise,pack,read,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq]

abbrev L2 (G : Gauge s q r) (u : Forms s q) := ∀ J k, MemLp (read G u J k) 2 volume
abbrev Vanishes (G : Gauge s q r) (x : ℕ → Forms s q) :=
  ∀ J k, Small (fun n => read G (x n) J k)

def multiply (χ : Scalar s) (u : Forms s q) : Forms s q := fun J m z => χ z*u J m z
def escape (b : Bool) (A : Fin s → Matrix (Faces s) (Faces s) ℂ)
    (χ : Scalar s) (u : Forms s q) : Forms s q :=
  fun J m z => ∑ i, ∑ K, A i J K * (wirtinger b i χ z * u K m z)

theorem comm_pack (b : Bool) (A : Fin s → Matrix (Faces s) (Faces s) ℂ) (χ : Scalar s) (u : Forms s q) :
    comm b (lift A) χ (pack u) = pack (escape b A χ u) := by
  funext j z
  obtain ⟨⟨J,m⟩,rfl⟩ := (coding s q).surjective j
  simp only [WeakSymbolCutoff.comm,pack,Equiv.symm_apply_apply,escape]
  apply Finset.sum_congr rfl; intro i _
  rw [← (coding s q).sum_comp]
  simp [lift,pack,Fintype.sum_prod_type,ite_mul]

theorem read_add (G : Gauge s q r) (u v : Forms s q) (J k z) :
    read G (u+v) J k z = read G u J k z + read G v J k z := by
  simp [read,Finset.sum_add_distrib,mul_add]

theorem read_sub (G : Gauge s q r) (u v : Forms s q) (J k z) :
    read G (u-v) J k z = read G u J k z - read G v J k z := by
  simp [read,Finset.sum_sub_distrib,mul_sub]

theorem read_mul (G : Gauge s q r) (χ : Scalar s) (u : Forms s q) (J k z) :
    read G (multiply χ u) J k z = χ z * read G u J k z := by
  simp only [read,multiply,Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem read_escape (G : Gauge s q r) (b : Bool) (A : Fin s → Matrix (Faces s) (Faces s) ℂ)
    (χ : Scalar s) (u : Forms s q) (J k z) : read G (escape b A χ u) J k z =
      ∑ i, ∑ K, A i J K * (wirtinger b i χ z * read G u K k z) := by
  simp only [read,escape,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem small_const {f : ℕ → Scalar s} (h : Small f) (a : ℂ) : Small (fun n z => a * f n z) := by
  have mem (n) := (h.mem n).const_mul a
  refine ⟨mem,?_⟩
  apply squeeze_zero (fun n => integral_nonneg (fun z => sq_nonneg _))
    (fun n => energy_le (mem n) (h.mem n) (fun z => (norm_mul _ _).le))
  simpa using h.lim.const_mul (‖a‖^2)

theorem cutoff_error (G : Gauge s q r) {u : Forms s q} (hu : L2 G u) :
    Vanishes G (fun n => multiply (AffineExhaustion.cutoff s n) u-u) := by
  intro J k
  change Small (fun n z => read G (multiply (AffineExhaustion.cutoff s n) u-u) J k z)
  simp_rw [read_sub,read_mul,←sub_one_mul]
  exact AffineExhaustion.small_cutoff (hu J k)

theorem derivative_error (G : Gauge s q r) (b : Bool) (A : Fin s → Matrix (Faces s) (Faces s) ℂ)
    {u v : Forms s q} (hu : L2 G u) (hv : L2 G v) :
    Vanishes G (fun n => multiply (AffineExhaustion.cutoff s n) v +
      escape b A (AffineExhaustion.cutoff s n) u - v) := by
  intro J k
  change Small (fun n z => read G (multiply (AffineExhaustion.cutoff s n) v + escape b A (AffineExhaustion.cutoff s n) u - v) J k z)
  have h₁ := cutoff_error G hv J k
  change Small (fun n z => read G (multiply (AffineExhaustion.cutoff s n) v-v) J k z) at h₁
  simp_rw [read_sub,read_mul] at h₁
  have h₂ : Small (fun n z => ∑ i, ∑ K, A i J K *
      (wirtinger b i (AffineExhaustion.cutoff s n) z * read G u K k z)) :=
    Small.sum Finset.univ (fun i _ => Small.sum Finset.univ (fun K _ =>
      small_const (AffineExhaustion.small_gradient b i (hu K k)) (A i J K)))
  simp_rw [read_sub,read_add,read_mul,read_escape]
  convert h₁.add h₂ using 1
  ext n z
  ring

end ADMath.ChernWeightedExhaustion
