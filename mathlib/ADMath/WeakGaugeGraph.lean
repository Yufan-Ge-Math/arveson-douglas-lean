import ADMath.WeakExteriorDolbeault
import ADMath.HilbertGauge
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Closed maximal Dolbeault graphs inside the concrete Hilbert spaces
of square-integrable sections of rectangular gauges. The local tests are
compactly supported smooth functions of the ordinary affine variable. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace ADMath.WeakGaugeGraph
open ProjectiveCurvature WeakExteriorDolbeault ExteriorDolbeault
variable {s q : ℕ}

/-- A gauge with a left inverse and a separating finite array of exterior
and bundle coordinates. Pure-degree spaces allow all other coordinates to
be identically zero. -/
structure Gauge (s q : ℕ) (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  encode : Z s → E →L[ℂ] F
  inverse : Z s → F →L[ℂ] E
  continuous_inverse : Continuous inverse
  left : ∀ z v, inverse z (encode z v) = v
  coord : KahlerForm.Face s → Fin q → E →L[ℂ] ℂ
  separates : ∀ a b : E, (∀ J m, coord J m a = coord J m b) → a=b

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

abbrev Space (A : Gauge s q E F) := HilbertGauge.sections volume A.encode

def read (A : Gauge s q E F) (u : Space A) : ExteriorDolbeault.Field s q := fun z J m =>
  A.coord J m (HilbertGauge.decode volume A.encode A.inverse u z)

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
theorem read_zero (A : Gauge s q E F) : read A 0 =ᵐ[volume] 0 := by
  filter_upwards [HilbertGauge.decode_zero_ae volume A.encode A.inverse] with z hz
  funext J m
  exact (congrArg (A.coord J m) hz).trans (map_zero _)

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
theorem read_add (A : Gauge s q E F) (a b : Space A) :
    read A (a+b) =ᵐ[volume] read A a+read A b := by
  filter_upwards [HilbertGauge.decode_add_ae volume A.encode A.inverse a b] with z hz
  funext J m
  exact (congrArg (A.coord J m) hz).trans (map_add ..)

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
theorem read_smul (A : Gauge s q E F) (c : ℂ) (a : Space A) :
    read A (c • a) =ᵐ[volume] c • read A a := by
  filter_upwards [HilbertGauge.decode_smul_ae volume A.encode A.inverse c a] with z hz
  funext J m
  exact (congrArg (A.coord J m) hz).trans (map_smul ..)

omit [FiniteDimensional ℂ E] [CompleteSpace F] in
theorem read_separates (A : Gauge s q E F) {a b : Space A} (h : read A a =ᵐ[volume] read A b) :
    a=b := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h,HilbertGauge.realizes volume A.encode A.inverse A.left a,
    HilbertGauge.realizes volume A.encode A.inverse A.left b] with z hz ea eb
  refine ea.symm.trans ((congrArg (A.encode z) ?_).trans eb)
  exact A.separates _ _ (fun J m => congrFun (congrFun hz J) m)

theorem read_loc (A : Gauge s q E F) (a : Space A) : Loc univ (read A a) := by
  intro J m
  rw [locallyIntegrableOn_univ]
  apply locallyIntegrable_iff.mpr
  intro K hK
  apply (A.coord J m).integrable_comp
  exact (HilbertGauge.decode_locallyIntegrable volume A.encode A.inverse A.continuous_inverse a).integrableOn_isCompact hK

/-- Test evaluation on the decoded coordinates is continuous for the
gauge Hilbert norm, without requiring a bound on the inverse gauge at infinity. -/
theorem continuous_entry (A : Gauge s q E F) (J : KahlerForm.Face s) (m : Fin q)
    (ψ : ExteriorDolbeault.Scalar s) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Continuous (fun a : Space A => Pair (fun z => read A a z J m) ψ) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let B := A.coord J m
  let φ := fun z => B.adjoint (conj (ψ z))
  have hφ : Continuous φ := B.adjoint.continuous.comp (Complex.continuous_conj.comp hψ)
  have cφ : HasCompactSupport φ := (hc.comp_left (map_zero (starRingEnd ℂ))).comp_left B.adjoint.map_zero
  have he (a : Space A) : Pair (fun z => read A a z J m) ψ =
      ∫ z, inner (𝕜 := ℂ) (φ z) (HilbertGauge.decode volume A.encode A.inverse a z) := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    change B _ * ψ z = inner (𝕜 := ℂ) (B.adjoint (conj (ψ z))) _
    rw [B.adjoint_inner_left,RCLike.inner_apply]
    simp
  simp_rw [he]
  exact HilbertGauge.continuous_pairing volume A.encode A.inverse A.continuous_inverse φ hφ cφ

variable {E' F' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
variable (A : Gauge s q E F) (B : Gauge s q E' F')

def graph : Submodule ℂ (Space A × Space B) where
  carrier := {w | HasWeakOn univ (read A w.1) (read B w.2)}
  zero_mem' := congr_ae isOpen_univ (WeakExteriorDolbeault.zero univ)
    ((read_zero A).mono (fun _ h _ => h.symm)) ((read_zero B).mono (fun _ h _ => h.symm))
  add_mem' := by
    intro a b ha hb
    exact congr_ae isOpen_univ (WeakExteriorDolbeault.add ha hb)
      ((read_add A a.1 b.1).mono (fun _ h _ => h.symm)) ((read_add B a.2 b.2).mono (fun _ h _ => h.symm))
  smul_mem' := by
    intro c a ha
    exact congr_ae isOpen_univ (WeakExteriorDolbeault.smul isOpen_univ ha c)
      ((read_smul A c a.1).mono (fun _ h _ => h.symm)) ((read_smul B c a.2).mono (fun _ h _ => h.symm))

theorem graph_closed : IsClosed (graph A B : Set (Space A × Space B)) := by
  let C (J : KahlerForm.Face s) (m : Fin q) (ψ : {f : ExteriorDolbeault.Scalar s // Test univ f}) :
      Set (Space A × Space B) := {a | ∑ i, incidence i J *
        Pair (fun z => read A a.1 z (J.erase i) m) (wirtinger true i ψ.val) = -Pair (fun z => read B a.2 z J m) ψ.val}
  have desc : (graph A B : Set (Space A × Space B)) = ⋂ J, ⋂ m, ⋂ ψ, C J m ψ := by
    ext a
    simp only [mem_iInter]
    constructor
    · exact fun h J m ψ => (show HasWeakOn univ _ _ from h).test J m ψ.val ψ.property
    · intro h
      exact ⟨read_loc A a.1,read_loc B a.2,fun J m ψ hψ => h J m ⟨ψ,hψ⟩⟩
  rw [desc]
  apply isClosed_iInter
  intro J
  apply isClosed_iInter
  intro m
  apply isClosed_iInter
  intro ψ
  apply isClosed_eq
  · apply continuous_finset_sum
    intro i _
    exact continuous_const.mul ((continuous_entry A (J.erase i) m _
      (w_smooth ψ.property.1 true i).continuous (ChartGreen.compact_w ψ.property.2.1 true i)).comp continuous_fst)
  · exact ((continuous_entry B J m ψ.val ψ.property.1.continuous ψ.property.2.1).comp continuous_snd).neg

theorem single_valued {w w' : Space B} {a : Space A}
    (h : (a,w) ∈ graph A B) (h' : (a,w') ∈ graph A B) : w=w' := by
  apply read_separates B
  exact (unique isOpen_univ h h').mono (fun z he => he (mem_univ z))

def maximal := (graph A B).toLinearPMap

theorem maximal_graph : (maximal A B).graph = graph A B :=
  (graph A B).toLinearPMap_graph_eq (by
    rintro ⟨a,b⟩ hab ha
    change a=0 at ha
    subst a
    exact single_valued A B hab (graph A B).zero_mem)

theorem closed_maximal : IsClosed ((maximal A B).graph : Set (Space A × Space B)) := by
  rw [maximal_graph]; exact graph_closed A B

variable {E'' F'' : Type*} [NormedAddCommGroup E''] [InnerProductSpace ℂ E''] [FiniteDimensional ℂ E'']
  [NormedAddCommGroup F''] [InnerProductSpace ℂ F''] [CompleteSpace F'']

theorem complex (C : Gauge s q E'' F'') {u : Space A} {v : Space B}
    (h : (u,v) ∈ (maximal A B).graph) : (v,0) ∈ (maximal B C).graph := by
  rw [maximal_graph] at h ⊢
  exact congr_ae isOpen_univ (WeakExteriorDolbeault.square h) (.of_forall (fun _ _ => rfl))
    ((read_zero C).mono (fun _ h _ => h.symm))

#print axioms continuous_entry
#print axioms closed_maximal
#print axioms complex
end ADMath.WeakGaugeGraph
