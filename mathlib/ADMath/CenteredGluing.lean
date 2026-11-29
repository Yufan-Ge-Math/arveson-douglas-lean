import ADMath.CenteredCutoffs

/-! Measurability of finite Čech gluing in the moving centered frame.
Irrelevant cochain values may be arbitrary outside their holomorphy balls. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.CenteredGluing
open CenteredFrames CenteredCutoffs ProjectiveCochainSections ProjectiveCochainTower ProjectiveCutoffs
open ProjectiveChordal ProjectiveMeasure ProjectiveAtlas ProjectiveInvariance ProjectiveCurvature ExteriorDolbeault
open GluedDolbeault MovingTensorNorm SphereMoments SphereLift
variable {s q : ℕ} {ι α : Type*} [Fintype ι] [MeasurableSpace α]

def standard (s : ℕ) : Unitary s := LinearIsometryEquiv.refl ℂ _

theorem standard_point (z : Z s) : point (standard s) z = affine z := by
  change hopf (rotate (standard s) (affineUnit z)) = hopf (affineUnit z)
  rfl

theorem read_frame (k : Fin q → ℕ) (u : Base s → Fin q → ℂ) (z : Z s) :
    localize k (unitary z) u 0 =
      diag k ((affineUnit z : Space s) 0) (localize k (standard s) u z) := by
  have n : numerator ((unitary z).trans (standard s).symm) 0 0 = (affineUnit z : Space s) 0 := by
    have e : affineVec (0 : Z s) = pole s := by
      ext i; cases i using Fin.cases <;> simp [affineVec,pole,EuclideanSpace.single_apply,TensorMetric.hilb]
    change unitary z (affineVec 0) 0 = _
    rw [e,sends]
  have hz : (0 : Z s)∈overlapSet (unitary z) (standard s) := by
    unfold overlapSet
    change numerator _ 0 0≠0
    rw [n,affine_real]; exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (affine_ne z)))
  have tr := same_point (unitary z) (standard s) hz
  rw [standard_point,show point (unitary z) 0 = affine z from (center_chart_zero _).trans (center_affine z)] at tr
  have et := congrArg HopfCoordinates.coords tr
  simp only [coords_affine] at et
  have h := frame_change k (unitary z) (standard s) hz u
  rw [n,et] at h
  exact h.symm

theorem clipped {B : Set (Base s)} (hB : IsOpen B) (k : Fin q → ℕ) (u : Base s → Fin q → ℂ)
    (hol : AnalyticOnNhd ℂ (localize k (standard s) u) ((point (standard s)) ⁻¹' B)) (m : Fin q) :
    Measurable ((affine ⁻¹' B).indicator (fun z : Z s => localize k (unitary z) u 0 m)) := by
  classical
  let S := affine ⁻¹' B
  have ho : IsOpen S := hB.preimage continuous_affine
  have hc : ContinuousOn (fun z : Z s => localize k (unitary z) u 0 m) S := by
    have hcy := hol.continuousOn
    simp only [standard_point] at hcy
    simp only [read_frame,diag,LinearMap.coe_mk,AddHom.coe_mk]
    have ev : Continuous (fun z : Z s => (affineUnit z : Space s) 0) :=
      (PiLp.proj (p:=2) (𝕜:=ℂ) (β:=fun _ : Fin (s+1) => ℂ) 0).continuous.comp continuous_unit
    exact (ev.pow _).continuousOn.mul ((continuous_apply m).comp_continuousOn hcy)
  apply measurable_of_restrict_of_restrict_compl ho.measurableSet
  · convert (continuousOn_iff_continuous_restrict.mp hc).measurable using 1
    ext z
    exact Set.indicator_of_mem z.property _
  · have e : (Sᶜ.restrict ((affine ⁻¹' B).indicator (fun z : Z s => localize k (unitary z) u 0 m))) =
        fun _ => 0 := funext (fun z => Set.indicator_of_not_mem z.property _)
    rw [e]; exact measurable_const

theorem tails_measurable (ρ : α → ι → Scalar s) (Z' : α → Z s) (j : ℕ)
    (grad : ∀ i k, Measurable (fun z => gradient (ρ z i) (Z' z) k))
    (v : α → List ι → Z s → Fin q → ℂ) (hv : ∀ l, l.length=j → ∀ m, Measurable (fun z => v z l (Z' z) m))
    (J : KahlerForm.Face s) (m : Fin q) : Measurable (fun z => tails (ρ z) j (v z) (Z' z) J m) := by
  classical
  induction j generalizing v J with
  | zero =>
    change Measurable (fun z => (if J=∅ then v z [] (Z' z) else 0) m)
    by_cases e : J=∅
    · simpa only [if_pos e] using hv [] rfl m
    · simp [e]
  | succ j ih =>
    have e (z : α) : tails (ρ z) (j+1) (v z) (Z' z) J m =
        ∑ i : ι, ∑ k : Fin s, gradient (ρ z i) (Z' z) k *
          KahlerForm.create k (fun K => tails (ρ z) j (fun l => v z (i::l)) (Z' z) K m) J := by
      simp [tails,List.replicate_succ,Cech.evaluate,etaOp,wedge_apply,L,Finset.sum_apply]
    simp only [e]
    apply Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ => (grad i k).mul ?_
    by_cases hk : k∈J
    · simp only [KahlerForm.create,hk,if_true]
      exact measurable_const.mul (ih _ (fun l hl m => hv (i::l) (by simp [hl]) m) _)
    · simp [KahlerForm.create,hk]

theorem glued_measurable (ρ : α → ι → Scalar s) (Z' : α → Z s) (j : ℕ)
    (rho : ∀ i, Measurable (fun z => ρ z i (Z' z)))
    (grad : ∀ i k, Measurable (fun z => gradient (ρ z i) (Z' z) k))
    (v : α → List ι → Z s → Fin q → ℂ) (hv : ∀ l, l.length=j+1 → ∀ m, Measurable (fun z => v z l (Z' z) m))
    (J : KahlerForm.Face s) (m : Fin q) : Measurable (fun z => glued (ρ z) j (v z) (Z' z) J m) := by
  have e (z : α) : glued (ρ z) j (v z) (Z' z) J m =
      ∑ i : ι, ρ z i (Z' z) * tails (ρ z) j (fun l => v z (i::l)) (Z' z) J m := by
    simp [glued,tails,Cech.evaluate,rhoOp,Finset.sum_apply]
  simp only [e]
  exact Finset.measurable_sum _ fun i _ => (rho i).mul
    (tails_measurable ρ Z' j grad _ (fun l hl m => hv (i::l) (by simp [hl]) m) J m)

theorem glued_congr (ρ : ι → Scalar s) (j : ℕ) (u v : List ι → Z s → Fin q → ℂ) (z : Z s)
    (S : Finset ι) (off : ∀ i∉S, z∉tsupport (ρ i))
    (eq : ∀ l, l.length=j+1 → (∀ i∈l, i∈S) → u l z=v l z) :
    glued ρ j u z=glued ρ j v z := by
  let W : List (ι → Form s q →+ Form s q) := rhoOp ρ z :: List.replicate j (etaOp ρ z)
  have zero (w : ι → Form s q →+ Form s q) (hw : w∈W) (i : ι) (hi : i∉S) : w i=0 := by
    have ho := off i hi
    rcases List.mem_cons.mp hw with e|e
    · subst w
      have hz : ρ i z = 0 := (not_mem_tsupport_iff_eventuallyEq.mp ho).eq_of_nhds
      ext v J m; simp [rhoOp,hz]
    · rw [List.eq_of_mem_replicate e]
      have hz : gradient (ρ i) z=0 := by
        funext m
        change (2:ℂ)⁻¹*(fderiv ℝ (ρ i) z _ + Complex.I*fderiv ℝ (ρ i) z _) = _
        simp [fderiv_of_not_mem_tsupport (𝕜:=ℝ) ho]
      ext v J m; simp [etaOp,hz,wedge]
  change Cech.evaluate W _ = Cech.evaluate W _
  rw [on_active S W _ zero,on_active S W _ zero]
  apply eval_congr
  intro l len
  apply congrArg (zeroForm (s:=s))
  apply eq
  · simpa [W] using len
  · intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact a.property

#print axioms glued_congr
#print axioms read_frame
#print axioms clipped
#print axioms glued_measurable
end ADMath.CenteredGluing
