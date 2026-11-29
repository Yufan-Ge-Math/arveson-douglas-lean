import ADMath.WeakHodge
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Tactic.Linarith

/-! A coercive estimate on the full energy domain of a closed, unbounded Hilbert
complex yields a solution in the domain of its first operator. -/
noncomputable section
namespace ADMath.ClosedComplex
variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "⟪" x ", " y "⟫" => @inner ℂ _ _ x y

/-- For a densely defined closed operator, testing the weak equation against
its full Hilbert adjoint recovers membership of the original closed graph. -/
theorem mem_graph_of_pairing (A : E →ₗ.[ℂ] V) (closed : IsClosed (A.graph : Set (E × V)))
    (dense : Dense (A.domain : Set E)) (w : E) (v : V)
    (weak : ∀ y : A.adjoint.domain, ⟪w, A.adjoint y⟫ = ⟪v, (y : V)⟫) :
    (w,v) ∈ A.graph := by
  classical
  letI : IsClosed (A.graph : Set (E × V)) := closed
  let Q := A.graph.mkQ.mkContinuous 1 (fun p => by simpa using Submodule.Quotient.norm_mk_le A.graph p)
  by_contra hnot
  have hQ : Q (w,v) ≠ 0 := fun h => hnot ((Submodule.Quotient.mk_eq_zero A.graph).mp h)
  obtain ⟨g,_,hg⟩ := exists_dual_vector ℂ _ hQ
  let L := g.comp Q
  let x := (InnerProductSpace.toDual ℂ E).symm (L.comp (ContinuousLinearMap.inl ℂ E V))
  let y := (InnerProductSpace.toDual ℂ V).symm (L.comp (ContinuousLinearMap.inr ℂ E V))
  have hL (e : E) (z : V) : L (e,z) = ⟪x,e⟫ + ⟪y,z⟫ := by
    dsimp only [x,y]
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    change L (e,z) = L (e,0) + L (0,z)
    rw [← map_add]
    simp
  have hg0 (a : A.domain) : L (a,A a) = 0 := by
    change g (Submodule.Quotient.mk ((a:E), A a)) = 0
    rw [(Submodule.Quotient.mk_eq_zero A.graph).mpr (A.mem_graph a), map_zero]
  have hp (a : A.domain) : ⟪-x,(a:E)⟫ = ⟪y,A a⟫ := by
    have h := hg0 a
    rw [hL] at h
    rw [inner_neg_left]
    exact neg_eq_of_add_eq_zero_left (by rwa [add_comm])
  have hdom := LinearPMap.mem_adjoint_domain_of_exists (T := A) y ⟨-x,hp⟩
  have hpair := weak ⟨y,hdom⟩
  rw [LinearPMap.adjoint_apply_eq dense _ hp] at hpair
  have hpair' := congrArg (starRingEnd ℂ) hpair
  simp only [inner_conj_symm,inner_neg_left] at hpair'
  have hzero : L (w,v) = 0 := by rw [hL, ← hpair']; exact add_neg_cancel _
  change g (Q (w,v)) = 0 at hzero
  rw [hg] at hzero
  exact hQ (norm_eq_zero.mp (by simpa using congrArg Complex.re hzero))

/-- A lower bound for the Hilbert adjoint implies quantitative strong
surjectivity of any densely defined closed operator. -/
theorem onto_of_adjoint_bound (A : E →ₗ.[ℂ] V) (closed : IsClosed (A.graph : Set (E × V)))
    (dense : Dense (A.domain : Set E)) {c : ℝ} (hc : 0 ≤ c)
    (lower : ∀ y : A.adjoint.domain, ‖(y:V)‖ ≤ c * ‖A.adjoint y‖) (v : V) :
    ∃ w : A.domain, A w = v ∧ ‖(w:E)‖ ≤ c * ‖v‖ := by
  obtain ⟨w,hw,weak⟩ := ADMath.WeakHodge.weak_solution A.adjoint.domain A.adjoint.toFun hc lower v
  obtain ⟨u,hu,hv⟩ := A.mem_graph_iff.mp (mem_graph_of_pairing A closed dense w v weak)
  exact ⟨u,hv,hu ▸ hw⟩

/-- The actual nullspace of a partially defined operator, in its ambient space. -/
def cycles (B : V →ₗ.[ℂ] W) : Submodule ℂ V := B.graph.comap (LinearMap.inl ℂ V W)

omit [CompleteSpace V] in
theorem mem_cycles (B : V →ₗ.[ℂ] W) (v : V) :
    v ∈ cycles B ↔ ∃ h : v ∈ B.domain, B ⟨v,h⟩ = 0 := by
  change (v,(0:W)) ∈ B.graph ↔ _
  rw [B.mem_graph_iff]
  constructor
  · rintro ⟨⟨w,h⟩, hw, h0⟩
    change w = v at hw
    subst w
    exact ⟨h,h0⟩
  · rintro ⟨h,h0⟩
    exact ⟨⟨v,h⟩,rfl,h0⟩

omit [CompleteSpace V] in
theorem closed_cycles (B : V →ₗ.[ℂ] W) (hB : IsClosed (B.graph : Set (V × W))) : IsClosed (cycles B : Set V) :=
  hB.preimage (continuous_id.prodMk continuous_const)

#print axioms mem_graph_of_pairing
#print axioms onto_of_adjoint_bound

/-- Full maximal-domain Hilbert-complex lifting theorem. The coercive
estimate only compares test vectors belonging to both graph domains.
The primitive belongs to the actual domain of A, with sharp bound λ⁻¹ᐟ². -/
theorem lift_cycle (A : E →ₗ.[ℂ] V) (B : V →ₗ.[ℂ] W)
    (closedA : IsClosed (A.graph : Set (E × V))) (denseA : Dense (A.domain : Set E))
    (closedB : IsClosed (B.graph : Set (V × W))) (complex : ∀ u : A.domain, A u ∈ cycles B)
    {lam : ℝ} (positive : 0 < lam)
    (gap : ∀ (x : A.adjoint.domain) (hx : (x:V) ∈ B.domain),
      lam * ‖(x:V)‖^2 ≤ ‖A.adjoint x‖^2 + ‖B ⟨x,hx⟩‖^2)
    (v : V) (cycle : v ∈ cycles B) :
    ∃ u : A.domain, A u = v ∧ ‖(u:E)‖ ≤ (1 / Real.sqrt lam) * ‖v‖ := by
  let Z := cycles B
  letI : CompleteSpace Z := (closed_cycles B closedB).completeSpace_coe
  let a : E →ₗ.[ℂ] Z := ⟨A.domain,A.toFun.codRestrict Z complex⟩
  have hgraph : (a.graph : Set (E × Z)) =
      (fun p : E × Z => (p.1,(p.2:V))) ⁻¹' (A.graph : Set (E × V)) := by
    ext p
    change p ∈ a.graph ↔ (p.1,(p.2:V)) ∈ A.graph
    rw [a.mem_graph_iff, A.mem_graph_iff]
    constructor
    · rintro ⟨u,hu,hv⟩
      exact ⟨u,hu,congrArg Subtype.val hv⟩
    · rintro ⟨u,hu,hv⟩
      exact ⟨u,hu,Subtype.ext hv⟩
  have ha : IsClosed (a.graph : Set (E × Z)) := by
    rw [hgraph]
    exact closedA.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hscale := Real.sqrt_pos.mpr positive
  have lower (x : a.adjoint.domain) : ‖(x:Z)‖ ≤ (1 / Real.sqrt lam) * ‖a.adjoint x‖ := by
    let z : Z := x
    have pair (u : A.domain) : ⟪a.adjoint x,(u:E)⟫ = ⟪(z:V),A u⟫ :=
      LinearPMap.adjoint_isFormalAdjoint (T := a) denseA x u
    have haDom := LinearPMap.mem_adjoint_domain_of_exists (T := A) (z:V) ⟨a.adjoint x,pair⟩
    obtain ⟨hbDom,hbz⟩ := (mem_cycles B (z:V)).mp z.property
    have h := gap ⟨z,haDom⟩ hbDom
    rw [hbz, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      LinearPMap.adjoint_apply_eq denseA _ pair] at h
    have hsq : Real.sqrt lam * ‖(z:V)‖ ≤ ‖a.adjoint x‖ := by
      apply (sq_le_sq₀ (mul_nonneg hscale.le (norm_nonneg _)) (norm_nonneg _)).mp
      simpa only [mul_pow, Real.sq_sqrt positive.le] using h
    change ‖(z:V)‖ ≤ (1 / Real.sqrt lam) * ‖a.adjoint x‖
    rwa [div_mul_eq_mul_div₀, one_mul, le_div_iff₀ hscale, mul_comm]
  obtain ⟨u,hu,bound⟩ := onto_of_adjoint_bound a ha denseA (by positivity) lower ⟨v,cycle⟩
  exact ⟨u,congrArg Subtype.val hu,bound⟩

#print axioms lift_cycle
end ADMath.ClosedComplex
