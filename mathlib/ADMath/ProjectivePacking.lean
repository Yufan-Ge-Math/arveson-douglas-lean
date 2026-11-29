import ADMath.ProjectiveChordal

/-! Finite separated covers of the projective base. The overlap
bound is uniform in the critical scale, using ambient matrix packing. -/
noncomputable section
open Set Metric
open scoped ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.ProjectivePacking
open ProjectiveMeasure ProjectiveChordal

private theorem finite_net {X : Type*} [MetricSpace X] [CompactSpace X] {t : ℝ} (ht : 0<t) :
    ∃ F : Finset X, (F : Set X).Pairwise (fun x y => t≤dist x y) ∧
      ∀ x : X, ∃ y ∈ F, dist x y<t := by
  classical
  let S : Set (Set X) := {A | A.Pairwise (fun x y => t≤dist x y)}
  have chains (C : Set (Set X)) (hC : C⊆S) (hc : IsChain (· ⊆ ·) C) :
      ∃ A ∈ S, ∀ a ∈ C, a ⊆ A := by
    refine ⟨⋃₀ C,?_,fun a ha => Set.subset_sUnion_of_mem ha⟩
    intro x hx y hy hne
    obtain ⟨A,hA,hx⟩ := Set.mem_sUnion.mp hx
    obtain ⟨B,hB,hy⟩ := Set.mem_sUnion.mp hy
    rcases hc.total hA hB with h|h
    · exact hC hB (h hx) hy hne
    · exact hC hA hx (h hy) hne
  obtain ⟨A,hA,hmax⟩ := zorn_subset S chains
  change A.Pairwise _ at hA
  have cover (x : X) : ∃ y ∈ A, dist x y<t := by
    by_contra! hn
    have hi : insert x A ∈ S := hA.insert_of_symmetric (fun a b h => (dist_comm a b) ▸ h)
      (fun y hy _ => hn y hy)
    have inA : x∈A := hmax hi (Set.subset_insert x A) (Set.mem_insert x A)
    exact (not_le_of_gt ht) (by simpa using hn x inA)
  obtain ⟨E,_,hf,hcov⟩ := finite_cover_balls_of_compact (isCompact_univ : IsCompact (Set.univ : Set X))
    (show 0<t/2 by positivity)
  letI := hf.fintype
  have near (x : A) : ∃ y : E, dist (x:X) y < t/2 := by
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ x.val))
    obtain ⟨hyE,hn⟩ := Set.mem_iUnion.mp hy
    exact ⟨⟨y,hyE⟩,hn⟩
  choose f hf using near
  have inj : Function.Injective f := by
    intro x y eq
    by_contra hne
    have ne_val : x.val ≠ y.val := fun h => hne (Subtype.ext h)
    have h : t ≤ dist (x:X) (y:X) := hA x.property y.property ne_val
    have tri := dist_triangle_right (x:X) (y:X) (f x : X)
    have hy := hf y
    rw [←eq] at hy
    linarith [hf x]
  letI : Finite A := Finite.of_injective f inj
  have fin := Set.toFinite A
  exact ⟨fin.toFinset,by simpa using hA,fun x => by simpa using cover x⟩

variable {s : ℕ}

/-- A fixed radius ratio admits a uniform local count. Rescaling and
translating the projection matrices sends the active centers into one fixed
compact ball of the ambient Euclidean matrix space. -/
theorem overlap_bound (s : ℕ) {η : ℝ} (hη : 0<η) (b : ℝ) :
    ∃ N : ℕ, ∀ {r : ℝ}, 0<r → ∀ (F : Finset (Base s)),
      (F : Set (Base s)).Pairwise (fun x y => η*r≤dist x y) →
      ∀ x : Base s, (F.filter (fun y => dist x y<b*r)).card ≤ N := by
  classical
  obtain ⟨E,_,hE,hcover⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0:HS s) b)
    (show 0<η/2 by positivity)
  letI := hE.fintype
  refine ⟨Fintype.card E,?_⟩
  intro r hr F sep x
  let A := F.filter (fun y => dist x y < b*r)
  let f (y : Base s) : HS s := r⁻¹ • (projector y - projector x)
  have scale (y z : Base s) : dist (f y) (f z) = (dist y z)/r := by
    change ‖r⁻¹ • (projector y-projector x)-r⁻¹ • (projector z-projector x)‖ = _
    rw [←smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    change r⁻¹ * ‖projector y-projector z‖ = ‖projector y-projector z‖/r
    ring
  have fx : f x = 0 := by simp [f]
  have near (y : A) : ∃ t : E, dist (f y) t < η/2 := by
    have hy := (Finset.mem_filter.mp y.property).2
    have inside : f y ∈ closedBall 0 b := by
      rw [mem_closedBall,←fx,scale, dist_comm]
      exact ((div_lt_iff₀ hr).mpr hy).le
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hcover inside)
    obtain ⟨hpE,hp'⟩ := Set.mem_iUnion.mp hp
    exact ⟨⟨p,hpE⟩,hp'⟩
  choose g hg using near
  have inj : Function.Injective g := by
    intro y z eq
    by_contra ne
    have far := sep (Finset.mem_filter.mp y.property).1 (Finset.mem_filter.mp z.property).1
      (fun e => ne (Subtype.ext e))
    have far' : η ≤ dist (f y) (f z) := by rw [scale]; exact (le_div_iff₀ hr).mpr far
    have tri := dist_triangle_right (f y) (f z) (g y : HS s)
    have hn := hg z
    rw [← eq] at hn
    linarith [hg y]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj

/-- For every scale the net covers by the open balls of radius ηr, and
the number of its centers in a ball of radius br is bounded independently
of that scale and of the center of the ball. -/
theorem projective_net (s : ℕ) {η : ℝ} (hη : 0<η) (b : ℝ) :
    ∃ N : ℕ, ∀ {r : ℝ}, 0<r → ∃ F : Finset (Base s),
      (F : Set (Base s)).Pairwise (fun x y => η*r≤dist x y) ∧
      (∀ x : Base s, ∃ y∈F, dist x y<η*r) ∧
      ∀ x : Base s, (F.filter (fun y => dist x y<b*r)).card ≤ N := by
  obtain ⟨N,hN⟩ := overlap_bound s hη b
  refine ⟨N,?_⟩
  intro r hr
  obtain ⟨F,sep,cov⟩ := finite_net (X:=Base s) (mul_pos hη hr)
  exact ⟨F,sep,cov,hN hr F sep⟩

#print axioms projective_net
end ADMath.ProjectivePacking
