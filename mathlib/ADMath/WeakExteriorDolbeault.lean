import ADMath.WeakDolbeault
import ADMath.ExteriorDolbeault
import ADMath.SeveralVariableAnalytic

/-! The distributional (0,*) differential on open affine charts, defined
by compactly supported smooth scalar tests in every exterior and fiber
coordinate. Only the signed sum of weak derivatives is required to be a
function in the maximal domain. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff
namespace ADMath.WeakExteriorDolbeault
open ProjectiveCurvature KahlerForm ExteriorDolbeault
variable {s q t : ℕ}

def incidence (i : Fin s) (J : Face s) : ℂ := if i∈J then sign (J.erase i) i else 0

theorem dbar_component (u : ExteriorDolbeault.Field s q) (J : Face s) (m : Fin q) (z : Z s) :
    dbar u z J m = ∑ i, incidence i J * wirtinger true i (fun y => u y (J.erase i) m) z := by
  simp only [dbar,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i∈J <;> simp [L,create,incidence,componentD,h]

def Loc (U : Set (Z s)) (u : ExteriorDolbeault.Field s q) :=
  ∀ J m, LocallyIntegrableOn (fun z => u z J m) U volume

def Pair (u ψ : Scalar s) := ∫ z, u z*ψ z

def Test (U : Set (Z s)) (ψ : Scalar s) : Prop :=
  ChartGreen.Smooth ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U

/-- The maximal local graph equation in the bilinear coordinate pairing. -/
structure HasWeakOn (U : Set (Z s)) (u v : ExteriorDolbeault.Field s q) : Prop where
  source : Loc U u
  target : Loc U v
  test : ∀ (J : Face s) (m : Fin q) (ψ : Scalar s), Test U ψ →
    ∑ i, incidence i J * Pair (fun z => u z (J.erase i) m) (wirtinger true i ψ) =
      -Pair (fun z => v z J m) ψ

theorem restrict {U V : Set (Z s)} {u v : ExteriorDolbeault.Field s q}
    (h : HasWeakOn U u v) (sub : V ⊆ U) : HasWeakOn V u v :=
  ⟨fun J m => (h.source J m).mono_set sub,fun J m => (h.target J m).mono_set sub,
    fun J m ψ p => h.test J m ψ ⟨p.1,p.2.1,p.2.2.trans sub⟩⟩

theorem w_off {f : Scalar s} {z : Z s} (hz : z ∉ tsupport f) (i : Fin s) :
    wirtinger true i f z = 0 := by
  change (2:ℂ)⁻¹ * (fderiv ℝ f z _ + Complex.I * fderiv ℝ f z _) = _
  simp [fderiv_of_not_mem_tsupport (𝕜 := ℝ) hz]

theorem derivative_test {U : Set (Z s)} {ψ : Scalar s} (h : Test U ψ) (i : Fin s) :
    Test U (wirtinger true i ψ) := by
  refine ⟨w_smooth h.1 true i,ChartGreen.compact_w h.2.1 true i,?_⟩
  refine (closure_minimal ?_ (isClosed_tsupport ψ)).trans h.2.2
  intro z hz
  by_contra ne
  exact hz (w_off ne i)

theorem integrable_pair {U : Set (Z s)} {f ψ : Scalar s}
    (hf : LocallyIntegrableOn f U volume) (h : Test U ψ) :
    Integrable (fun z => f z*ψ z) volume := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) ?_).mp
  · exact (hf.integrableOn_compact_subset h.2.2 h.2.1).mul_continuousOn h.1.continuous.continuousOn h.2.1
  · intro z hz
    by_contra hn
    exact hz (by simp [image_eq_zero_of_nmem_tsupport hn])

theorem scalar_strong (f : Scalar s) (hf : ChartGreen.Smooth f) (i : Fin s) :
    WeakDolbeault.HasWeak i f (wirtinger true i f) := by
  refine ⟨hf.continuous.locallyIntegrable,(w_smooth hf true i).continuous.locallyIntegrable,?_⟩
  intro ψ hψ cψ
  have hi := ChartGreen.integral_wirtinger (hf.mul hψ) cψ.mul_left true i
  have eq (z) : wirtinger true i (fun y => f y*ψ y) z =
      f z*wirtinger true i ψ z + (wirtinger true i f z)*ψ z := by
    rw [w_prod (hf.differentiable (by simp) z) (hψ.differentiable (by simp) z),mul_comm (ψ z)]
  change (∫ z, wirtinger true i (fun y => f y*ψ y) z) = 0 at hi
  simp_rw [eq] at hi
  have hu := (hf.continuous.mul (w_smooth hψ true i).continuous).integrable_of_hasCompactSupport
    (ChartGreen.compact_w cψ true i).mul_left (μ := volume)
  have hv := ((w_smooth hf true i).continuous.mul hψ.continuous).integrable_of_hasCompactSupport
    cψ.mul_left (μ := volume)
  rw [integral_add hu hv] at hi
  exact eq_neg_of_add_eq_zero_left hi

/-- Classical smooth forms, with the signed exterior differential of
ChartFormsGreen, lie in the distributional graph. -/
theorem of_smooth {u : ExteriorDolbeault.Field s q} (hu : ∀ J m, ChartGreen.Smooth (fun z => u z J m))
    (U : Set (Z s)) : HasWeakOn U u (dbar u) := by
  have hd J m : ChartGreen.Smooth (fun z => dbar u z J m) := by
    simp only [dbar_component]
    exact ContDiff.sum fun i _ => contDiff_const.mul (w_smooth (hu _ m) true i)
  refine ⟨fun J m => (hu J m).continuous.locallyIntegrable.locallyIntegrableOn U,
    fun J m => (hd J m).continuous.locallyIntegrable.locallyIntegrableOn U,?_⟩
  intro J m ψ hψ
  have hv (i : Fin s) := (scalar_strong (fun z => u z (J.erase i) m) (hu _ _) i).2.2 ψ hψ.1 hψ.2.1
  have hi (i : Fin s) : Integrable (fun z => incidence i J *
      (wirtinger true i (fun y => u y (J.erase i) m) z * ψ z)) volume :=
    (integrable_pair ((w_smooth (hu (J.erase i) m) true i).continuous.locallyIntegrable.locallyIntegrableOn U) hψ).const_mul _
  simp only [Pair,dbar_component,Finset.sum_mul,mul_assoc,integral_finset_sum _ (fun i _ => hi i),
    integral_const_mul,hv,mul_neg,Finset.sum_neg_distrib]

theorem unique {U : Set (Z s)} (oU : IsOpen U) {u v w : ExteriorDolbeault.Field s q}
    (h : HasWeakOn U u v) (h' : HasWeakOn U u w) :
    ∀ᵐ z ∂volume, z∈U → v z = w z := by
  have coord (J : Face s) (m : Fin q) : ∀ᵐ z ∂volume, z∈U → v z J m - w z J m = 0 := by
    apply oU.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((h.target J m).sub (h'.target J m))
    intro g hg cg sg
    let ψ := fun z => (g z : ℂ)
    have p : Test U ψ := by
      refine ⟨Complex.ofRealCLM.contDiff.comp hg,cg.comp_left Complex.ofReal_zero,?_⟩
      exact (closure_minimal (fun x hx => by
        apply subset_tsupport g
        intro eq
        exact hx (by simp [ψ,show g x=0 from eq])) (isClosed_tsupport g)).trans sg
    have eq := neg_inj.mp ((h.test J m ψ p).symm.trans (h'.test J m ψ p))
    change (∫ z, g z • (v z J m - w z J m)) = 0
    have expand (z) : g z • (v z J m - w z J m) = v z J m * ψ z - w z J m * ψ z := by
      rw [Complex.real_smul]; dsimp [ψ]; ring
    simp_rw [expand]
    rw [integral_sub (integrable_pair (h.target J m) p) (integrable_pair (h'.target J m) p)]
    exact sub_eq_zero.mpr eq
  filter_upwards [eventually_all.mpr (fun J => eventually_all.mpr (coord J))] with z hz hU
  funext J m
  exact sub_eq_zero.mp (hz J m hU)


private theorem test_mul {U : Set (Z s)} (oU : IsOpen U) {a ψ : Scalar s}
    (ha : DifferentiableOn ℂ a U) (p : Test U ψ) :
    Test U (fun z => a z*ψ z) ∧ ∀ i, wirtinger true i (fun z => a z*ψ z) =
      fun z => a z*wirtinger true i ψ z := by
  have inside : tsupport (fun z => a z*ψ z) ⊆ tsupport ψ := tsupport_mul_subset_right
  have hol := SeveralVariableAnalytic.scalar oU ha
  constructor
  · refine ⟨contDiff_iff_contDiffAt.mpr ?_,p.2.1.mul_left,inside.trans p.2.2⟩
    intro z
    by_cases hz : z∈tsupport ψ
    · exact ((hol z (p.2.2 hz)).restrictScalars (𝕜 := ℝ)).contDiffAt.mul p.1.contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (not_mem_tsupport_iff_eventuallyEq.mp (fun h => hz (inside h)))
  · intro i; funext z
    by_cases hz : z∈tsupport ψ
    · have d := (hol z (p.2.2 hz)).differentiableAt
      rw [w_prod (d.restrictScalars ℝ) (p.1.differentiable (by simp) z),
        PartitionedCochains.dbar_hol d,mul_zero,add_zero]
    · rw [w_off (fun h => hz (inside h)) i,w_off hz,mul_zero]

def multiply (a : Fin q → Scalar s) (u : ExteriorDolbeault.Field s q) : ExteriorDolbeault.Field s q :=
  fun z J m => a m z * u z J m

theorem multiply_holomorphic {U : Set (Z s)} (oU : IsOpen U) {u v : ExteriorDolbeault.Field s q}
    (h : HasWeakOn U u v) (a : Fin q → Scalar s) (ha : ∀ m, DifferentiableOn ℂ (a m) U) :
    HasWeakOn U (multiply a u) (multiply a v) := by
  refine ⟨fun J m => (h.source J m).continuousOn_mul (ha m).continuousOn oU.isLocallyClosed,
    fun J m => (h.target J m).continuousOn_mul (ha m).continuousOn oU.isLocallyClosed,?_⟩
  intro J m ψ p
  have test := test_mul oU (ha m) p
  have use := h.test J m _ test.1
  simp_rw [test.2] at use
  simpa only [multiply,Pair,mul_comm (a m _) _,mul_assoc] using use

theorem component {U : Set (Z s)} {u v : ExteriorDolbeault.Field s q}
    (h : HasWeakOn U u v) (k : Fin t → Fin q) :
    HasWeakOn U (fun z J m => u z J (k m)) (fun z J m => v z J (k m)) :=
  ⟨fun J m => h.source J (k m),fun J m => h.target J (k m),fun J m => h.test J (k m)⟩

private theorem loc_sum {ι : Type*} [Fintype ι] {U : Set (Z s)} (oU : IsOpen U)
    (u : ι → ExteriorDolbeault.Field s q) (hu : ∀ i, Loc U (u i)) :
    Loc U (fun z => ∑ i, u i z) := by
  intro J m
  apply (locallyIntegrableOn_iff oU.isLocallyClosed).mpr
  intro K hK cK
  simpa only [Finset.sum_apply] using
    (integrable_finset_sum Finset.univ (fun i _ => (hu i J m).integrableOn_compact_subset hK cK))

private theorem pair_sum {ι : Type*} [Fintype ι] {U : Set (Z s)} (u : ι → Scalar s)
    (hu : ∀ i, LocallyIntegrableOn (u i) U volume) {ψ : Scalar s} (p : Test U ψ) :
    Pair (fun z => ∑ i, u i z) ψ = ∑ i, Pair (u i) ψ := by
  simp only [Pair,Finset.sum_mul,integral_finset_sum _ (fun i _ => integrable_pair (hu i) p)]

theorem finite_sum {ι : Type*} [Fintype ι] {U : Set (Z s)} (oU : IsOpen U)
    (u v : ι → ExteriorDolbeault.Field s q) (hs : ∀ i, HasWeakOn U (u i) (v i)) :
    HasWeakOn U (fun z => ∑ i, u i z) (fun z => ∑ i, v i z) := by
  refine ⟨loc_sum oU u (fun i => (hs i).source),loc_sum oU v (fun i => (hs i).target),?_⟩
  intro J m ψ p
  simp only [Finset.sum_apply]
  simp_rw [pair_sum _ (fun i => (hs i).source _ m) (derivative_test p _),
    pair_sum _ (fun i => (hs i).target J m) p,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [(hs _).test J m ψ p,Finset.sum_neg_distrib]

/-- Local action of a matrix, with its input fiber index summed. -/
def matrixAction (A : Fin t → Fin q → Scalar s) (u : ExteriorDolbeault.Field s q) :
    ExteriorDolbeault.Field s t := fun z J b => ∑ m, A b m z * u z J m

/-- Smooth holomorphic matrices act on the maximal distributional graph
and commute with the signed exterior differential in all form degrees. -/
theorem matrix_holomorphic {U : Set (Z s)} (oU : IsOpen U) {u v : ExteriorDolbeault.Field s q}
    (h : HasWeakOn U u v) (A : Fin t → Fin q → Scalar s) (ha : ∀ m i, DifferentiableOn ℂ (A m i) U) :
    HasWeakOn U (matrixAction A u) (matrixAction A v) := by
  let term (m : Fin q) (a : ExteriorDolbeault.Field s q) :=
    multiply (fun k => A k m) (fun z J (_ : Fin t) => a z J m)
  have hs m : HasWeakOn U (term m u) (term m v) :=
    multiply_holomorphic oU (component h (fun _ => m)) (fun k => A k m) (fun k => ha k m)
  have e (b : ExteriorDolbeault.Field s q) : (fun z => ∑ m, term m b z) = matrixAction A b := by
    funext z J k
    simp [term,multiply,matrixAction,Finset.sum_apply]
  simpa only [e] using finite_sum oU _ _ hs

/-- The degree-zero component of the maximal graph is exactly the
distributional Wirtinger derivative tested in WeakDolbeault. -/
theorem scalar_component {u v : ExteriorDolbeault.Field s q} (h : HasWeakOn univ u v)
    (i : Fin s) (m : Fin q) :
    WeakDolbeault.HasWeak i (fun z => u z ∅ m) (fun z => v z {i} m) := by
  refine ⟨locallyIntegrableOn_univ.mp (h.source _ _),locallyIntegrableOn_univ.mp (h.target _ _),?_⟩
  intro ψ hψ cψ
  have e := h.test {i} m ψ ⟨hψ,cψ,subset_univ _⟩
  simpa [incidence,KahlerForm.sign,Pair] using e


theorem zero (U : Set (Z s)) : HasWeakOn U (0 : ExteriorDolbeault.Field s q) 0 := by
  refine ⟨fun _ _ => locallyIntegrableOn_zero,fun _ _ => locallyIntegrableOn_zero,?_⟩
  intro J m ψ p
  simp [Pair]

theorem pair_add {U : Set (Z s)} {f g ψ : Scalar s} (hf : LocallyIntegrableOn f U volume)
    (hg : LocallyIntegrableOn g U volume) (p : Test U ψ) :
    Pair (fun z => f z+g z) ψ = Pair f ψ + Pair g ψ := by
  simp only [Pair,add_mul,integral_add (integrable_pair hf p) (integrable_pair hg p)]

theorem add {U : Set (Z s)} {u v u' v' : ExteriorDolbeault.Field s q}
    (h : HasWeakOn U u v) (h' : HasWeakOn U u' v') : HasWeakOn U (u+u') (v+v') := by
  refine ⟨fun J m => (h.source J m).add (h'.source J m),fun J m => (h.target J m).add (h'.target J m),?_⟩
  intro J m ψ p
  simp only [Pi.add_apply]
  simp_rw [pair_add (h.source _ m) (h'.source _ m) (derivative_test p _),
    pair_add (h.target J m) (h'.target J m) p,mul_add,Finset.sum_add_distrib,h.test J m ψ p,h'.test J m ψ p]
  abel

theorem smul {U : Set (Z s)} (oU : IsOpen U) {u v : ExteriorDolbeault.Field s q}
    (h : HasWeakOn U u v) (c : ℂ) : HasWeakOn U (c • u) (c • v) :=
  multiply_holomorphic oU h (fun _ _ => c) (fun _ => differentiableOn_const _)

theorem sub {U : Set (Z s)} (oU : IsOpen U) {u v u' v' : ExteriorDolbeault.Field s q}
    (h : HasWeakOn U u v) (h' : HasWeakOn U u' v') : HasWeakOn U (u-u') (v-v') := by
  simpa [sub_eq_add_neg] using add h (smul oU h' (-1))

theorem pair_congr {U : Set (Z s)} {f g ψ : Scalar s}
    (he : ∀ᵐ z ∂volume, z∈U → f z = g z) (p : Test U ψ) : Pair f ψ = Pair g ψ := by
  apply integral_congr_ae
  filter_upwards [he] with z hz
  by_cases h : z∈U
  · rw [hz h]
  · simp [image_eq_zero_of_nmem_tsupport (fun ht => h (p.2.2 ht))]

private theorem loc_congr {U : Set (Z s)} (oU : IsOpen U) {u v : ExteriorDolbeault.Field s q}
    (h : Loc U u) (e : ∀ᵐ z ∂volume, z∈U → u z=v z) : Loc U v := by
  intro J m
  apply (locallyIntegrableOn_iff oU.isLocallyClosed).mpr
  intro K hK cK
  apply (h J m |>.integrableOn_compact_subset hK cK).congr
  filter_upwards [ae_restrict_of_ae e,ae_restrict_mem cK.measurableSet] with z hz hKz
  exact congrFun (congrFun (hz (hK hKz)) J) m

/-- The graph is independent of the representatives of the source and
target modulo equality almost everywhere on the given open set. -/
theorem congr_ae {U : Set (Z s)} (oU : IsOpen U) {u v u' v' : ExteriorDolbeault.Field s q}
    (h : HasWeakOn U u v) (eu : ∀ᵐ z ∂volume, z∈U → u z=u' z) (ev : ∀ᵐ z ∂volume, z∈U → v z=v' z) :
    HasWeakOn U u' v' := by
  refine ⟨loc_congr oU h.source eu,loc_congr oU h.target ev,?_⟩
  intro J m ψ p
  have a (i) := pair_congr (eu.mono (fun z he hx => congrFun (congrFun (he hx) (J.erase i)) m)) (derivative_test p i)
  have b := pair_congr (ev.mono (fun z he hx => congrFun (congrFun (he hx) J) m)) p
  rw [←b]; simpa only [←a] using h.test J m ψ p

theorem L_component (i : Fin s) (u : Form s q) (J : Face s) (m : Fin q) :
    L i u J m = incidence i J * u (J.erase i) m := by
  by_cases h : i∈J <;> simp [L,create,incidence,h]

/-- The maximal distributional Dolbeault graph is a complex. The proof
uses only the graph identity on differentiated compact tests, Schwarz
symmetry of those tests, and anticommutativity of exterior creation. -/
theorem square {U : Set (Z s)} {u v : ExteriorDolbeault.Field s q} (h : HasWeakOn U u v) :
    HasWeakOn U v 0 := by
  refine ⟨h.target,fun _ _ => locallyIntegrableOn_zero,?_⟩
  intro J m ψ p
  let B (i j : Fin s) : Form s q := fun K b =>
    Pair (fun z => u z K b) (wirtinger true j (wirtinger true i ψ))
  have sym (i j : Fin s) : B i j = B j i := by
    funext K b
    exact congrArg (Pair (fun z => u z K b)) (funext (KahlerChern.wirtinger_commute p.1 true true j i))
  have cancel := congrFun (congrFun (symmetric_zero B sym) J) m
  have cancel' : ∑ j, ∑ i, incidence j J * (incidence i (J.erase j) *
      Pair (fun z => u z ((J.erase j).erase i) m) (wirtinger true i (wirtinger true j ψ))) = 0 := by
    rw [Finset.sum_comm] at cancel
    simpa only [Finset.sum_apply,L_component,Pi.zero_apply,B] using cancel
  have transfer (j : Fin s) :
      Pair (fun z => v z (J.erase j) m) (wirtinger true j ψ) =
        -∑ i, incidence i (J.erase j) *
          Pair (fun z => u z ((J.erase j).erase i) m) (wirtinger true i (wirtinger true j ψ)) :=
    by rw [h.test (J.erase j) m (wirtinger true j ψ) (derivative_test p j),neg_neg]
  simp only [transfer,mul_neg,Finset.mul_sum,Finset.sum_neg_distrib,cancel',neg_zero]
  simp [Pair]

#print axioms congr_ae
#print axioms square
#print axioms matrix_holomorphic
#print axioms scalar_component
#print axioms of_smooth
#print axioms unique
end ADMath.WeakExteriorDolbeault
