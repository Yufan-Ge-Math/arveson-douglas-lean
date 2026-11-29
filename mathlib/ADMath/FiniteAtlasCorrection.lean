import ADMath.ApproximateCorrection
import ADMath.RayGlobalReduction

/-! Summing primitives from a fixed finite atlas. Only the sum of the
Leibniz errors is a cycle. A uniform threshold for the degree absorbs this
error on every syzygy level of the actual complex. -/
noncomputable section
open Set
namespace ADMath.FiniteAtlasCorrection
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
variable (A : E →ₗ.[ℂ] V) (B : V →ₗ.[ℂ] W)

/-- The components of the partitioned datum sum to the original cycle.
The local prolongations and the signed Leibniz errors are in the common
reference Hilbert spaces. Individual partitioned data need not be closed. -/
def Pieces {ι : Type*} [Fintype ι] (c : ι → ℝ) (r : ℝ) (x : V) : Prop :=
  ∃ g : ι → V, (∑ i, g i) = x ∧ ∀ i, ∃ u : E, ∃ e : V,
    (u,g i+e) ∈ A.graph ∧ ‖u‖≤c i*r*‖x‖ ∧ ‖e‖≤c i*r*‖x‖

private theorem norm_sum_cost {ι T : Type*} [Fintype ι] [NormedAddCommGroup T]
    (c : ι → ℝ) {r H C : ℝ} (hr : 0≤r) (hH : 0≤H) (sumCost : (∑ i,c i)≤C)
    (u : ι → T) (h : ∀ i, ‖u i‖≤c i*r*H) : ‖∑ i,u i‖≤C*r*H := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  simp only [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sumCost hr) hH

theorem solve {ι : Type*} [Fintype ι] (c : ι → ℝ) {r C : ℝ}
    (hr : 0≤r) (hC : 0≤C) (sumCost : (∑ i, c i)≤C) (absorb : C*r≤1/2)
    (cl : IsClosed (A.graph : Set (E×V)))
    (square : ∀ {u v}, (u,v)∈A.graph → (v,0)∈B.graph)
    (parts : ∀ x : V, (x,0)∈B.graph → Pieces A c r x) (v : V) (hv : (v,0)∈B.graph) :
    ∃ u : E, (u,v)∈A.graph ∧ ‖u‖≤(2*C)*r*‖v‖ := by
  let Z : Submodule ℂ V := B.graph.comap (LinearMap.inl ℂ V W)
  have step (x : Z) : ∃ a : A.domain, ∃ y : Z, A a = x.val-y.val ∧
      ‖(a:E)‖≤(C*r)*‖x‖ ∧ ‖y‖≤(1/2:ℝ)*‖x‖ := by
    obtain ⟨g,hg,pieces⟩ := parts x.val x.property
    choose u e he hu hc using pieces
    have summ := A.graph.sum_mem (fun i (_ : i∈Finset.univ) => he i)
    have graph : (∑ i, u i,x.val+∑ i,e i)∈A.graph := by
      have eq : (∑ i, (u i,g i+e i))=(∑ i,u i,x.val+∑ i,e i) := by
        apply Prod.ext
        · exact map_sum (AddMonoidHom.fst E V) _ _
        · exact (map_sum (AddMonoidHom.snd E V) (fun k : ι => (u k,g k+e k)) Finset.univ).trans
            (by change (∑ i : ι, (g i + e i)) = _; rw [Finset.sum_add_distrib,hg])
      rwa [←eq]
    obtain ⟨a,ha,da⟩ := A.mem_graph_iff.mp graph
    have ymem : x.val-(x.val+∑ i,e i) ∈ Z := Z.sub_mem x.property (square graph)
    have yn : x.val-(x.val+∑ i,e i) = -(∑ i,e i) := by abel
    let y : Z := ⟨_,ymem⟩
    refine ⟨a,y,?_,?_,?_⟩
    · change A a = x.val-(x.val-(x.val+∑ i,e i)); rw [da]; abel
    · rw [ha]; exact norm_sum_cost c hr (norm_nonneg _) sumCost u hu
    · change ‖x.val-(x.val+∑ i,e i)‖ ≤ _
      rw [yn,norm_neg]; exact (norm_sum_cost c hr (norm_nonneg _) sumCost e hc).trans (mul_le_mul_of_nonneg_right absorb (norm_nonneg _))
  obtain ⟨u,eq,cost⟩ := ApproximateCorrection.exact_of_approx A cl Z (mul_nonneg hC hr)
    (show 0≤(1/2:ℝ) by norm_num) (show (1/2:ℝ)<1 by norm_num) step ⟨v,hv⟩
  change A u = v at eq
  refine ⟨u,by rw [←eq]; exact A.mem_graph u,?_⟩
  exact cost.trans_eq (by change C*r/(1-1/2)*‖v‖ = _; ring)

open RayResolution RayCorrection RayHilbertHorizontal RayHilbertSection RayGlobalReduction CenteredGluing
variable {s D : ℕ}

def ChartBounds (s D : ℕ) : Prop :=
  ∃ R C : ℝ, 0<R ∧ 0≤C ∧ ∃ N : ℕ, ∀ M : Model s, M.D=D → N≤M.n →
    M.r=R/Real.sqrt M.n → M.r≤1 → ∀ j (hj : j<s),
    let F := selected M (standard s) (j+1) hj
    let A := ProjectiveMaximal.dbar j (Order M (j+1)) M.positive F.orth
    let B := ProjectiveMaximal.dbar (j+1) (Order M (j+1)) M.positive F.orth
    ∃ (m : ℕ) (c : Fin m → ℝ), (∑ i,c i)≤C ∧
      ∀ v, (v,0)∈B.graph → Pieces A c M.r v

theorem projective_of_charts (h : ChartBounds s D) : EstimateAt s D := by
  obtain ⟨R,C,hR,hC,N,atlas⟩ := h
  obtain ⟨L,hL⟩ := exists_nat_ge ((2*C*R)^2)
  refine ⟨R,2*C,hR,by positivity,max N L,?_⟩
  intro M hD hn er hr j hj v closed
  have pos : 0<Real.sqrt M.n := by
    by_contra! e
    have z := le_antisymm e (Real.sqrt_nonneg _)
    have := M.positive
    rw [er,z,div_zero] at this
    linarith
  have big : (2*C*R)^2≤(M.n:ℝ) := hL.trans (by exact_mod_cast (le_max_right N L).trans hn)
  have absorb : C*M.r ≤ 1/2 := by
    rw [er,←mul_div_assoc,div_le_iff₀ pos]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) M.n)]
  obtain ⟨m,c,cost,patch⟩ := atlas M hD ((le_max_left N L).trans hn) er hr j hj
  exact solve _ _ c M.positive.le hC cost absorb (ProjectiveMaximal.closed ..)
    (fun h => ProjectiveMaximal.square _ _ _ _ h) patch v closed

#print axioms projective_of_charts
#print axioms solve
end ADMath.FiniteAtlasCorrection
