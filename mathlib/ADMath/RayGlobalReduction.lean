import ADMath.RayCorrection

/-! A reduction to a uniform positive-degree right inverse on the concrete
maximal graphs. The resolution and its degree exist independently of the
critical scale, cover, input degree, and input polynomial. -/
noncomputable section
open MvPolynomial MeasureTheory
namespace ADMath.RayGlobalReduction
open FixedResolutionLift RayCorrection RayResolution RayChartPair RayUniformRadii RayHilbertSection
open RayBottomRecovery ResolutionFamily ResolutionEmbedding CenteredGluing WeakWeightedDivision
variable {s D : ℕ} {H : ℕ → ℕ}

def EstimateAt (s D : ℕ) : Prop :=
  ∃ R K : ℝ, 0<R ∧ 0≤K ∧ ∃ N : ℕ, ∀ M : Model s, M.D=D → N≤M.n →
    M.r=R/Real.sqrt M.n → M.r≤1 → Solvable M (standard s) (selected M (standard s)) K

def ProjectiveEstimate : Prop := ∀ s D : ℕ, 1≤D → EstimateAt s D

theorem dimension_zero (D : ℕ) : EstimateAt 0 D := by
  exact ⟨1,0,zero_lt_one,le_rfl,0,fun _ _ _ _ _ j hj => (Nat.not_lt_zero j hj).elim⟩

theorem generators_mem {I : Ideal (Poly (s+1))} (B : Matrices (s+1) D H) (res : Resolves I D _ B)
    (i : Fin (sizes (s+1) D H 1)) : B 0 i (0:Fin 1) ∈ I ∧ (B 0 i (0:Fin 1)).IsHomogeneous D := by
  refine ⟨((res.bottom _).mp ⟨Pi.single i 1,?_⟩).1,by simpa using res.degrees 0 i (0:Fin 1)⟩
  funext j
  change Fin 1 at j
  have ej : j=(0:Fin 1) := Subsingleton.elim ..
  subst j
  simp [ResolutionStep.act,Pi.single_apply,mul_ite]

theorem weak_lift {I : Ideal (Poly (s+1))} (graded : GradedIdeal I)
    (estimate : ∀ D, 1≤D → EstimateAt s D) : WeakLift I := by
  let m : MonomialOrder (Fin (s+1)) := MonomialOrder.lex
  let H := IdealLimits.hilbertValue I
  have bound (k) : H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k) :=
    (IdealLimits.idealSlice I k).finrank_quotient_le
  let D := selection m H bound
  have hd : 1≤D := selection_positive m H bound
  obtain ⟨B,res⟩ := selection_realized m H bound I graded (fun _ => rfl)
  obtain ⟨R,K,hR,hK,N,solve⟩ := estimate D hd
  obtain ⟨rad,C,N',pre⟩ := uniform_hilbert_at m H bound hR
  obtain ⟨L,hL⟩ := exists_nat_ge (R^2)
  let A := D-1
  have ad : A+1=D := by dsimp only [A]; omega
  let cost := baseConstant s C*(1+K)^(2*s)
  refine ⟨A,_,N+N'+L+s+1,R,cost,fun i => B 0 i (0:Fin 1),hR,
    mul_nonneg (base_nonneg ..) (pow_nonneg (by linarith) _),?_,?_⟩
  · intro i; rw [ad]; exact generators_mem B res i
  intro b hb h hi hh
  let n := D+b
  have high : D+s+1≤n := by dsimp only [n]; omega
  have big : N≤n := by dsimp only [n]; omega
  have pos : 0<n := by omega
  have sn : 0<Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast pos)
  have rpos : 0<R/Real.sqrt n := div_pos hR sn
  have r1 : R/Real.sqrt n≤1 := by
    apply (div_le_one sn).mpr
    have bl : R^2≤(n:ℝ) := hL.trans (by exact_mod_cast (show L≤n by dsimp only [n]; omega))
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
  let M : Model s := ⟨D,H,I,B,res,n,high,R/Real.sqrt n,rpos⟩
  have eligible : Eligible M D H R := ⟨rfl,rfl,graded,fun _ => rfl,pos,rfl,r1⟩
  obtain ⟨F,lift⟩ := pre M eligible (show N'≤n by dsimp only [n]; omega)
  obtain ⟨v,data,norm⟩ := lift h hi (by simpa only [ad] using hh)
  have result := correct M rad F (selected M (standard s)) h r1 hK (solve M rfl big rfl r1)
    C v data (fun j hj => norm j hj _ _)
  have order : Order M 0=b := by change D+b-(D+0)=b; omega
  have radE : M.r=R/Real.sqrt ((A:ℝ)+b+1) := by
    change R/Real.sqrt (↑(D+b):ℝ)=_; rw [←ad]; push_cast; ring_nf
  change Nonempty (WeakLiftAt (generator M) (A+1) b _ cost h)
  rw [ad,←radE,←order]
  exact result

theorem paper_of_projectiveEstimate (estimate : ProjectiveEstimate) : PaperTheorem :=
  paper_of_weakLift (fun s _ _ graded => weak_lift graded (estimate s))

#print axioms paper_of_projectiveEstimate
#print axioms weak_lift
end ADMath.RayGlobalReduction
