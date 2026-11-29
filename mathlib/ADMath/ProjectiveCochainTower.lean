import ADMath.ProjectiveCochainSections
import ADMath.SeveralVariableAnalytic

/-! The geometric augmentation, overlap and terminal equations on actual
chordal projective balls. Fiber coordinates refer to unit representatives.
Every differentiated cutoff is the pullback of the constructed partition. -/
noncomputable section
open Set Metric Filter MvPolynomial
open scoped Topology ContDiff ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.ProjectiveCochainTower
open ProjectiveMeasure ProjectiveInvariance ProjectiveCutoffs ProjectiveCurvature
open ProjectiveCochainSections ExteriorDolbeault GluedDolbeault ShrinkingCochains
variable {s q : ℕ}

def actual (F : Finset (Base s)) (t : ℝ) (p : F) (x : Base s) := (partition F t p.val x : ℂ)

theorem actual_smooth {F : Finset (Base s)} {t : ℝ} (ht : 0<t)
    (cov : ∀ x : Base s, ∃ i∈F, dist x i < t) (U : Unitary s) (p : F) :
    ContDiff ℝ ∞ (cutIn (actual F t) U p) :=
  Complex.ofRealCLM.contDiff.comp (partition_smooth ht cov p.val U)

theorem actual_unit {F : Finset (Base s)} {t : ℝ} (ht : 0<t)
    (cov : ∀ x : Base s, ∃ i∈F, dist x i < t) (U : Unitary s) (z : Z s) :
    ∑ i : F, cutIn (actual F t) U i z = 1 := by
  change (∑ i : F, (partition F t i.val (point U z) : ℂ)) = _
  rw [←Complex.ofReal_sum,←Finset.sum_subtype F (fun _ => Iff.rfl) (fun i => partition F t i (point U z)),
    partition_sum ht cov]; rfl

theorem active_inside {F : Finset (Base s)} {t : ℝ} (ht : 0<t) (U : Unitary s) (z : Z s)
    (i : F) (hi : z ∈ tsupport (cutIn (actual F t) U i)) : point U z ∈ ball i.val (2*t) := by
  have h : point U z ∈ tsupport (partition F t i.val) := by
    by_contra hn
    refine (not_mem_tsupport_iff_eventuallyEq.mpr ?_) hi
    have eq := (not_mem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto (continuous_point U).continuousAt
    filter_upwards [eq] with y hy
    change (partition F t i.val (point U y) : ℂ) = 0
    exact_mod_cast hy
  have bd := partition_tsupport F ht i.val h
  rw [mem_closedBall] at bd
  rw [mem_ball]; linarith

variable (n : ℕ → ℕ) (k : ∀ j, Fin (n j) → ℕ)

/-- Local analytic sections of the actual finite sum of O(k) frames.
Smoothness is a consequence of convergent local power series. -/
def holomorphicOps : HolomorphicOps (fun j (_ : Base s) => Fin (n j) → ℂ) where
  hol j B v := ∀ U : Unitary s, AnalyticOnNhd ℂ (localize (k j) U v) ((point U) ⁻¹' B)
  mono := by
    intro j B B' f h hf U z hz
    exact hf U z (h hz)
  zero j B U z hz := by
    have eq : localize (k j) U 0 = (fun _ => (0 : Fin (n j) → ℂ)) := funext (fun y => (frame (k j) U y).map_zero)
    rw [eq]; exact analyticAt_const
  sub j B f g hf hg U z hz := by
    have eq : localize (k j) U (f-g) = localize (k j) U f - localize (k j) U g := funext (fun y => (frame (k j) U y).map_sub _ _)
    rw [eq]; exact (hf U z hz).sub (hg U z hz)

variable (D : ∀ j, (Base s) → (Fin (n (j+1)) → ℂ) →ₗ[ℂ] (Fin (n j) → ℂ))

def horizontal (U : Unitary s) (j : ℕ) (z : Z s) :=
  ((frame (k j) U z).toLinearMap.comp (D j (point U z))).comp (frame (k (j+1)) U z).symm.toLinearMap

variable {F : Finset (Base s)} [Inhabited F] {ε t : ℝ} {M : F → ℝ} {a C : ℕ → ℝ}
variable (v : (j : ℕ) → List F → Base s → Fin (n j) → ℂ)

abbrev ProjectiveLayer (j : ℕ) : Prop :=
  Layer (fun i : F => i.val) ε M a C (holomorphicOps (s := s) n k) (fun i p => (D i p).toAddMonoidHom)
    j (v j) (v (j+1))

private theorem map_faces {ι E G : Type*} [AddCommGroup E] [AddCommGroup G] (A : E →+ G)
    (f : List ι → E) (l : List ι) : A (Cech.faces f l) = Cech.faces (fun k => A (f k)) l := by
  induction l generalizing f with
  | nil => exact A.map_zero
  | cons i l ih => simp only [Cech.faces,map_sub,ih]

/-- The analytic and algebraic contents of a shrinking layer. The input
fiber metric may be the moving Hilbert metric used in local division. -/
def GeometricLayer (j : ℕ) : Prop :=
  ∀ l : List F, l.length=j+1 → Near (fun i : F => i.val) ε l →
    let B := ball (ShrinkingCochains.center (fun i : F => i.val) l) (a j)
    (holomorphicOps (s := s) n k).hol (j+1) B (v (j+1) l) ∧
      ∀ p ∈ B, D j p (v (j+1) l p) = Cech.faces (fun w => v j w p) l

theorem geometric_of_projective {j : ℕ}
    (layer : ProjectiveLayer (ε := ε) (M := M) (a := a) (C := C) n k D v j) :
    GeometricLayer (ε := ε) (a := a) n k D v j := by
  intro l len near
  have h := layer l len near
  exact ⟨h.1,fun p hp => (h.2 p hp).1⟩

/-- Forgetting the norm used to produce a physical cochain does not require
a bound in the unweighted norm. Only chart holomorphy and compatibility of
the evaluated resolution matrix with the fiber coordinates are used. -/
theorem geometric_of_physical
    (E : ℕ → Base s → Type*) [∀ j p, NormedAddCommGroup (E j p)] (H : HolomorphicOps E)
    (T : ∀ j p, E (j+1) p →+ E j p)
    (read : ∀ j p, E j p →+ (Fin (n j) → ℂ))
    (comm : ∀ j p w, D j p (read (j+1) p w) = read j p (T j p w))
    (hol : ∀ j (B : Set (Base s)) (f : Section E j), H.hol j B f →
      (holomorphicOps (s := s) n k).hol j B (fun p => read j p (f p)))
    (u : (j : ℕ) → Cochain (ι := F) E j) {j : ℕ}
    (layer : Layer (fun i : F => i.val) ε M a C H T j (u j) (u (j+1))) :
    GeometricLayer (ε := ε) (a := a) n k D (fun b l p => read b p (u b l p)) j := by
  intro l len near
  have h := layer l len near
  refine ⟨hol _ _ _ h.1,?_⟩
  intro p hp
  rw [comm,(h.2 p hp).1]
  exact map_faces _ _ _

theorem holomorphic_of_differentiable {j : ℕ} (B : Set (Base s)) (oB : IsOpen B)
    (f : Base s → Fin (n j) → ℂ)
    (h : ∀ U : Unitary s, DifferentiableOn ℂ (localize (k j) U f) ((point U) ⁻¹' B)) :
    (holomorphicOps n k).hol j B f :=
  fun U => SeveralVariableAnalytic.vector (oB.preimage (continuous_point U)) (h U)

private theorem layer_germ {j : ℕ} (layer : GeometricLayer (ε := ε) (a := a) n k D v j)
    (ht : 0<t) (sep : 2*(2*t) ≤ ε) (small : 2*t ≤ a j) (U : Unitary s) {z : Z s} {l : List F}
    (hl : l.length=j+1) (active : ∀ i∈l, z∈tsupport (cutIn (actual F t) U i)) :
    AnalyticAt ℂ (localize (k (j+1)) U (v (j+1) l)) z ∧
    horizontal n k D U j z (localize (k (j+1)) U (v (j+1) l) z) =
      Cech.faces (fun b => localize (k j) U (v j b) z) l := by
  have inside (i : F) (hi : i∈l) := active_inside ht U z i (active i hi)
  have near := near_of_common_ball (fun i : F => i.val) ε (2*t) sep inside
  have head : l.headD default ∈ l := by cases l with
                                        | nil => simp at hl
                                        | cons i l => simp
  have here := ball_subset_ball small (inside _ head)
  have data := layer l hl near
  refine ⟨data.1 U z here,?_⟩
  change frame (k j) U z (D j (point U z)
    ((frame (k (j+1)) U z).symm (frame (k (j+1)) U z _))) = _
  rw [LinearEquiv.symm_apply_apply]
  have eq := data.2 (point U z) here
  change D j (point U z) _ = _ at eq
  rw [eq]
  exact map_faces (frame (k j) U z).toLinearMap.toAddMonoidHom _ _

/-- All actual projective cochain coordinates are assembled using one
global projective partition, one projective tower and arbitrary unitary charts. -/
def forms (j : ℕ) (U : Unitary s) : ExteriorDolbeault.Field s (n (j+1)) :=
  glued (cutIn (actual F t) U) j (fun l => localize (k (j+1)) U (v (j+1) l))

theorem forms_smooth {j : ℕ} (layer : GeometricLayer (ε := ε) (a := a) n k D v j)
    (ht : 0<t) (cov : ∀ x : Base s, ∃ i∈F, dist x i < t) (sep : 2*(2*t) ≤ ε) (small : 2*t ≤ a j)
    (U : Unitary s) (J : KahlerForm.Face s) (m : Fin (n (j+1))) :
    ContDiff ℝ ∞ (fun z => forms (t := t) n k v j U z J m) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  apply smooth_glued _ (actual_smooth ht cov U) j
  intro l hl h
  exact ((layer_germ n k D v layer ht sep small U hl h).1.restrictScalars (𝕜 := ℝ)).contDiffAt

theorem forms_overlap (j : ℕ)
    (lo : GeometricLayer (ε := ε) (a := a) n k D v j)
    (hi : GeometricLayer (ε := ε) (a := a) n k D v (j+1))
    (ht : 0<t) (cov : ∀ x : Base s, ∃ i∈F, dist x i < t) (sep : 2*(2*t) ≤ ε)
    (slo : 2*t ≤ a j) (shi : 2*t ≤ a (j+1)) (U : Unitary s) (z : Z s) :
    fiber (horizontal n k D U (j+1) z) (forms (t := t) n k v (j+1) U z) =
      dbar (forms (t := t) n k v j U) z := by
  apply overlap _ (actual_smooth ht cov U) j _ _ z _ (.of_forall (actual_unit ht cov U))
  · exact fun l hl h => (layer_germ n k D v lo ht sep slo U hl h).1.differentiableAt
  · exact fun l hl h => (layer_germ n k D v hi ht sep shi U hl h).2

theorem forms_augmentation
    (lo : GeometricLayer (ε := ε) (a := a) n k D v 0)
    (ht : 0<t) (cov : ∀ x : Base s, ∃ i∈F, dist x i < t) (sep : 2*(2*t) ≤ ε)
    (small : 2*t ≤ a 0) (U : Unitary s) (z : Z s) :
    fiber (horizontal n k D U 0 z) (forms (t := t) n k v 0 U z) = zeroForm (localize (k 0) U (v 0 []) z) := by
  let A := horizontal n k D U 0 z
  let r := cutIn (actual F t) U
  change fiber A (∑ i : F, r i z • zeroForm (localize (k 1) U (v 1 [i]) z)) = _
  rw [map_sum]
  have e (i : F) : fiber (s := s) A (r i z • zeroForm (localize (k 1) U (v 1 [i]) z)) =
      r i z • zeroForm (localize (k 0) U (v 0 []) z) := by
    by_cases h : z∈tsupport (r i)
    · have eq := (layer_germ n k D v lo ht sep small U (l := [i]) rfl (by simpa [r] using h)).2
      simp only [Cech.faces,sub_zero] at eq
      rw [map_smul,fiber_zeroForm,show A _ = _ from eq]
    · have zero : r i z = 0 := (not_mem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds
      simp [zero]
  simp only [e,←Finset.sum_smul,show ∑ i, r i z=1 from actual_unit ht cov U z,one_smul]

theorem forms_terminal_dimension
    (layer : GeometricLayer (ε := ε) (a := a) n k D v s)
    (ht : 0<t) (cov : ∀ x : Base s, ∃ i∈F, dist x i<t) (sep : 2*(2*t)≤ε) (small : 2*t≤a s)
    (U : Unitary s) (z : Z s) : dbar (forms (t := t) n k v s U) z = 0 := by
  apply terminal_dimension _ (actual_smooth ht cov U)
  exact fun l hl h => (layer_germ n k D v layer ht sep small U hl h).1.differentiableAt

theorem forms_terminal_matrix {j : ℕ}
    (layer : GeometricLayer (ε := ε) (a := a) n k D v j)
    (ht : 0<t) (cov : ∀ x : Base s, ∃ i∈F, dist x i<t) (sep : 2*(2*t)≤ε) (small : 2*t≤a j)
    (U : Unitary s) (B : Fin (n (j+1)) → ResolutionStep.Rows s (n j))
    (injective : Function.Injective (ResolutionStep.act B))
    (matrix : ∀ z u m, horizontal n k D U j z u m = ∑ i, eval z (B i m)*u i) (z : Z s) :
    dbar (forms (t := t) n k v j U) z = 0 := by
  apply terminal_matrix _ (actual_smooth ht cov U) j (fun l => localize (k (j+1)) U (v (j+1) l))
    (fun l => localize (k j) U (v j l)) (horizontal n k D U j) Set.univ isOpen_univ B
    injective (fun y _ => matrix y) (fun _ _ => .of_forall (actual_unit ht cov U)) _ z (Set.mem_univ _)
  intro y _ l hl ha
  have h := layer_germ n k D v layer ht sep small U hl ha
  exact ⟨h.1.differentiableAt,h.2⟩

#print axioms forms_smooth
#print axioms forms_augmentation
#print axioms forms_overlap
#print axioms forms_terminal_dimension
#print axioms forms_terminal_matrix
end ADMath.ProjectiveCochainTower
