import ADMath.SinglePatchParametrix
import ADMath.RayCorrection

/-! Single-chart primitives provided simultaneously on the fixed finite
covers of every syzygy level. Their norm constants are summable uniformly
in the ideal, rank, twist degree, frame and datum. -/
noncomputable section
open Set Filter MeasureTheory
namespace ADMath.RayUniformPatches
open ProjectiveCurvature RayResolution RayChartPair RayHilbertSection ProjectiveMeasure
open SinglePatchParametrix FlatProjectiveInput
variable {s : ℕ}

def Local (M : Model s) (j : ℕ) (F : Finset (Base s)) (c : ℝ) : Prop :=
  ∀ (a : F) (P : FrameAt M (CenteredFrames.centered a) (j+1)),
    let k := Order M (j+1)
    let A := ProjectiveMaximal.actual j k M.positive P.orth
    let B := ProjectiveMaximal.actual (j+1) k M.positive P.orth
    let χ := FixedAffinePartition.cutAt F a
    ∀ v : WeakGaugeGraph.Space B, (v,0) ∈ (ProjectiveMaximal.dbar (j+1) k M.positive P.orth).graph →
    ∃ u : WeakGaugeGraph.Space A, ∃ g e : WeakGaugeGraph.Space B,
      (u,g+e) ∈ (ProjectiveMaximal.dbar j k M.positive P.orth).graph ∧
      coeffs B g =ᵐ[volume] (fun z => χ z • coeffs B v z) ∧
      ‖u‖ ≤ c*M.r*‖v‖ ∧ ‖e‖ ≤ c*M.r*‖v‖

def cost (B : ℝ) (p : ℕ) (R : ℝ) :=
  Real.sqrt (B/(AffineCurvatureBarrier.uniformConstant/4*((p:ℝ)+1))) / R

theorem convert_cost {n p : ℕ} (hn : 0<n) {R B u v : ℝ} (hR : 0<R) (hB : 0≤B)
    (hu : 0≤u) (hv : 0≤v) (h : u^2≤(B/PenalizedFlatSolve.gap n p)*v^2) :
    u ≤ cost B p R * (R/Real.sqrt n)*v := by
  let δ := AffineCurvatureBarrier.uniformConstant/4*((p:ℝ)+1)
  have d0 : 0<δ := by dsimp [δ]; have := AffineCurvatureBarrier.constant_pos; positivity
  have n0 : (0:ℝ)<n := by exact_mod_cast hn
  have sg := Real.sqrt_pos.mpr n0
  have eq : PenalizedFlatSolve.gap n p=(n:ℝ)*δ := by unfold PenalizedFlatSolve.gap; dsimp only [δ]; ring
  have hs : cost B p R*(R/Real.sqrt n) = Real.sqrt (B/δ)/Real.sqrt n := by
    change (Real.sqrt (B/δ)/R)*(R/Real.sqrt n) = Real.sqrt (B/δ)/Real.sqrt n
    calc
      _ = (Real.sqrt (B/δ)/Real.sqrt n)*(R/R) := by ring
      _ = _ := by rw [div_self hR.ne',mul_one]
  rw [hs]
  apply (sq_le_sq₀ hu (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) sg.le) hv)).mp
  rw [mul_pow,div_pow,Real.sq_sqrt (div_nonneg hB d0.le),Real.sq_sqrt n0.le]
  simpa only [eq,div_div,mul_comm] using h

private theorem move_radius {s t k n : ℕ} {r R : ℝ} (e : r=R) (h₁ : 0<r) (h₂ : 0<R)
    (h : Solves s t k n h₂) : Solves s t k n h₁ := by subst R; exact h

theorem uniform (s D : ℕ) :
    ∃ R C : ℝ, 0<R ∧ 0≤C ∧ ∃ N : ℕ, ∀ M : Model s, M.D=D → N≤M.n → M.r=R/Real.sqrt M.n →
    ∀ j, j<s → ∃ (F : Finset (Base s)) (c : ℝ), 0≤c ∧ (∑ _ : F, c)≤C ∧
      (∀ z, ∑ a∈F, ProjectiveCutoffs.partition F FixedAffinePartition.radius a z=1) ∧ Local M j F c := by
  classical
  choose patches B b0 unity loc using fun j : Fin s => SinglePatchParametrix.patch s j.val
  obtain ⟨R,r0,tail⟩ := common s (fun j : Fin s => D+(j.val+1)) (fun j : Fin s => D+(j.val+1))
  obtain ⟨N,all⟩ := tail R le_rfl
  let c (j : Fin s) := cost (B j) j.val R
  let C := ∑ j : Fin s, ∑ _ : patches j, c j
  have cn (j : Fin s) : 0≤c j := div_nonneg (Real.sqrt_nonneg _) r0.le
  have tot (j : Fin s) : 0≤∑ _ : patches j, c j := Finset.sum_nonneg fun _ _ => cn j
  refine ⟨R,C,r0,Finset.sum_nonneg (fun j _ => tot j),N,?_⟩
  intro M eD hn hr j hj
  subst D
  let i : Fin s := ⟨j,hj⟩
  obtain ⟨n0,pr,sol⟩ := all M.n hn
  have sl : Solves s (M.D+(j+1)) (Order M (j+1)) M.n M.positive := by
    apply move_radius hr M.positive pr
    exact fun {_} {_} hF => sol i hF
  refine ⟨patches i,c i,cn i,Finset.single_le_sum (s := Finset.univ) (fun j _ => tot j) (Finset.mem_univ i),unity i,?_⟩
  intro a P
  dsimp only
  intro v closed
  obtain ⟨u,g,e,graph,eq,ub,eb⟩ := loc i a (Order M (j+1)) M.n M.positive n0 sl P.orth v closed
  exact ⟨u,g,e,graph,eq,(convert_cost n0 r0 (b0 i) (norm_nonneg _) (norm_nonneg _) ub).trans_eq (congrArg (fun r => c i*r*‖v‖) hr.symm),
    (convert_cost n0 r0 (b0 i) (norm_nonneg _) (norm_nonneg _) eb).trans_eq (congrArg (fun r => c i*r*‖v‖) hr.symm)⟩

#print axioms uniform
end ADMath.RayUniformPatches
