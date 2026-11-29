import ADMath.ProjectiveMeasure
import ADMath.TensorDerivative
import ADMath.TensorMetric
import ADMath.GradientTail
import ADMath.PaperStatement

/-! The polynomial-section form of weighted division and Proposition 5.1.
Both energies below are integrals of prescribed functions on projective
space. Neither a pointwise contraction estimate nor a derivative estimate
is included in the weighted division hypothesis. -/
noncomputable section
open Set Metric MeasureTheory MvPolynomial
open scoped ComplexConjugate BigOperators
namespace ADMath.WeightedDivision
open SphereMoments SphereLift ProjectiveMeasure
open scoped ADMath.ProjectiveMeasure
variable {s D k : ℕ}
local instance (s : ℕ) : MeasurableSpace (Space s) := borel (Space s)
local instance (s : ℕ) : BorelSpace (Space s) := ⟨rfl⟩

def coord (x : Surface s) : Fin (s+1) → ℂ := fun i => (x:Space s) i

theorem coord_unit (x : Surface s) : ∑ i, ‖coord x i‖^2 = 1 := by
  have h := congrArg (fun t : ℝ => t^2) (norm_unit x)
  simpa only [PiLp.norm_sq_eq_of_L2,one_pow,coord] using h

/-- Squared tensor norm after transverse rescaling, evaluated at a unit covector. -/
def energy (D : ℕ) (f a : Fin k → Poly (s+1)) (r : ℝ) (x : Surface s) : ℝ :=
  ∑ w, ‖TensorMetric.power (TensorMetric.transverse (coord x) r)
    (TensorDerivative.frozen D f a (coord x)) w‖^2

theorem continuous_energy (D : ℕ) (f a : Fin k → Poly (s+1)) (r : ℝ) :
    Continuous (energy D f a r) := by
  have en (w : TensorMetric.Word (s+1) D) :
      Continuous (fun x : Surface s => TensorDerivative.frozen D f a (coord x) w) := by
    apply continuous_finset_sum
    intro i _
    exact (continuous_eval (a i)).mul continuous_const
  have mat (i j : Fin (s+1)) : Continuous (fun x : Surface s => TensorMetric.transverse (coord x) r i j) := by
    unfold TensorMetric.transverse
    apply continuous_const.add
    exact (continuous_const.mul (Complex.continuous_conj.comp (continuous_coord i))).mul (continuous_coord j)
  apply continuous_finset_sum
  intro w _
  apply Continuous.pow (Continuous.norm _) 2
  apply continuous_finset_sum
  intro v _
  exact (en v).mul (continuous_finset_prod _ fun i _ => mat (w i) (v i))

theorem phase_energy {B : ℕ} (D : ℕ) (f a : Fin k → Poly (s+1))
    (ha : ∀ l, (a l).IsHomogeneous B) (r : ℝ) : PhaseInvariant (energy D f a r) := by
  intro x y c hc eq
  have coords (i : Fin (s+1)) : coord x i = c * coord y i := by
    unfold coord; rw [eq]; rfl
  have mat : TensorMetric.transverse (coord x) r = TensorMetric.transverse (coord y) r := by
    funext i j
    have hcc : conj c * c = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,hc]; norm_num
    unfold TensorMetric.transverse
    rw [coords i,coords j,map_mul]
    linear_combination (1-(r:ℂ)) * conj (coord y i) * coord y j * hcc
  have fr (w : TensorMetric.Word (s+1) D) :
      TensorDerivative.frozen D f a (coord x) w = c^B * TensorDerivative.frozen D f a (coord y) w := by
    unfold TensorDerivative.frozen
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [show coord x = fun i => c*coord y i from funext coords,SphereMoments.eval_scale (ha l)]
    ring
  unfold energy
  apply Finset.sum_congr rfl
  intro w _
  rw [mat]
  have linear : TensorMetric.power (TensorMetric.transverse (coord y) r) (TensorDerivative.frozen D f a (coord x)) w =
      c^B * TensorMetric.power (TensorMetric.transverse (coord y) r) (TensorDerivative.frozen D f a (coord y)) w := by
    unfold TensorMetric.power
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [fr]; ring
  rw [linear,norm_mul,norm_pow,hc,one_pow,one_mul]

theorem pointwise {A : ℕ} (f a : Fin k → Poly (s+1)) (hf : ∀ l, (f l).IsHomogeneous (A+1))
    {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1) (x : Surface s) :
    ∑ i, valueSq (generatorDerivative f a i) x ≤ (((A:ℝ)+1)^2/r^2)*energy (A+1) f a r x := by
  let W := TensorDerivative.frozen (A+1) f a (coord x)
  have h := TensorMetric.contraction_bound (coord x) (coord_unit x) hr h1 W
  have term (i : Fin (s+1)) : valueSq (generatorDerivative f a i) x =
      ((A:ℝ)+1)^2 * ‖TensorMetric.contract (coord x) W i‖^2 := by
    change ‖eval (coord x) (generatorDerivative f a i)‖^2 = _
    rw [TensorDerivative.eval_generatorDerivative _ f a hf i,norm_mul,mul_pow]
    have H : (((A:ℂ)+1)) = (((A:ℝ)+1):ℝ) := by push_cast; rfl
    rw [H,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rfl
  simp_rw [term]
  rw [← Finset.mul_sum]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by dsimp only [energy,W]; ring

/-- The weighted lift for one ideal. A single finite system of generators,
degree, scale and norm constant works for all sufficiently high degrees.
A lift is a tuple of polynomial sections, with its actual rescaled tensor norm. -/
def Lift (I : Ideal (Poly (s+1))) : Prop :=
  ∃ (A k K : ℕ) (R C : ℝ) (f : Fin k → Poly (s+1)),
    0 < R ∧ 0 ≤ C ∧ (∀ l, f l ∈ I ∧ (f l).IsHomogeneous (A+1)) ∧
    ∀ B ≥ K, ∀ h ∈ I, h.IsHomogeneous (A+1+B) →
      ∃ a : Fin k → Poly (s+1), (∀ l, (a l).IsHomogeneous B) ∧ h = ∑ l, f l*a l ∧
        (∫ p, descend (energy (A+1) f a (R/Real.sqrt ((A:ℝ)+B+1))) p ∂projectiveVolume s) ≤
          C * ∫ p, descend (valueSq h) p ∂projectiveVolume s

theorem gradient_of_lift {I : Ideal (Poly (s+1))} (L : Lift I) : GradientEstimate I := by
  classical
  obtain ⟨A,k,K,R,C,f,hR,hC,hf,divide⟩ := L
  obtain ⟨N,hN⟩ := exists_nat_ge (R^2)
  apply GradientTail.gradientEstimate_of_tail (K := A+K+N)
  refine ⟨((A:ℝ)+1)^2/R^2*C,by positivity,?_⟩
  intro n hn h hi hh
  let B := n-A
  have hab : A+B=n := by dsimp [B]; omega
  have hK : K ≤ B := by dsimp [B]; omega
  obtain ⟨a,ha,repr,hlift⟩ := divide B hK h hi (by convert hh using 1 <;> omega)
  let r := R/Real.sqrt ((n:ℝ)+1)
  have hpos : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have hr : 0 < r := div_pos hR hpos
  have h1 : r ≤ 1 := by
    apply (div_le_one hpos).2
    apply (Real.le_sqrt hR.le (by positivity)).2
    have hNn : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    linarith
  have nc : (A:ℝ)+B = n := by exact_mod_cast hab
  rw [nc,integral_descend (phase_energy _ f a ha _) (continuous_energy ..),
    integral_descend (phase_valueSq hh) (continuous_valueSq h)] at hlift
  have bound := SphereLift.integrated_bound hab h hh f a (fun l => (hf l).2) ha
    (energy (A+1) f a r) ((continuous_energy ..).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hR hC (pointwise f a (fun l => (hf l).2) hr h1) hlift
  let v := fun i => pderiv i h - generatorDerivative f a i
  refine ⟨v,?_,by simpa only [v,sub_sub_cancel] using bound⟩
  intro i
  refine ⟨?_,?_⟩
  · change pderiv i h - generatorDerivative f a i ∈ I
    rw [repr,differentiate_presentation]
    exact I.sum_mem (fun l _ => I.mul_mem_right _ (hf l).1)
  · apply (show (pderiv i h).IsHomogeneous n by simpa using hh.pderiv (i := i)).sub
    apply IsHomogeneous.sum
    intro l _
    have hd : (pderiv i (f l)).IsHomogeneous A := by simpa using (hf l).2.pderiv (i := i)
    exact hab ▸ hd.mul (ha l)

def UniversalLift : Prop :=
  ∀ (s : ℕ) (I : Ideal (Poly (s+1))), I ≠ ⊤ → GradedIdeal I → Lift I

theorem gradient_of_universalLift (H : UniversalLift) : UniversalGradient := by
  intro d I proper graded
  cases d with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro n h _ _
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩
  | succ s => exact gradient_of_lift (H s I proper graded)

theorem paper_of_weightedDivision (H : UniversalLift) : PaperTheorem :=
  paper_of_gradient (gradient_of_universalLift H)

#print axioms pointwise
#print axioms gradient_of_lift
#print axioms paper_of_weightedDivision
end ADMath.WeightedDivision
