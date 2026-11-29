import ADMath.FlatHilbertPair

/-! Evaluation of the true Hilbert adjoint on all compact smooth test
forms. Projection onto the source degree commutes with the corresponding
component of the distributional exterior derivative. -/
noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology ComplexConjugate
namespace ADMath.FlatAdjointTests
open ProjectiveCurvature ChartGreen MatrixBochner MatrixExteriorBochner
open ProjectiveFormGreen ProjectiveHilbertGauge ChernWeightedExhaustion FiberGaugeEnergy
open FlatGaugeMaximal FlatHilbertPair
variable {s q r p : ℕ}

def proj (p : ℕ) (f : Forms s q) : Forms s q := fun J => if J.card=p then f J else 0

theorem proj_smooth {f : Forms s q} (h : ∀ J, Test (f J)) (p : ℕ) (J) : Test (proj p f J) := by
  by_cases e : J.card=p
  · simpa only [proj,if_pos e] using h J
  · simp only [proj,if_neg e]; exact fun _ => contDiff_const

theorem differential_proj (f : Forms s q) (p : ℕ) :
    MatrixExteriorBochner.dbar (proj p f) = proj (p+1) (MatrixExteriorBochner.dbar f) := by
  funext J m z
  have cmp (u : Forms s q) : MatrixExteriorBochner.dbar u J m z = ∑ i,
      WeakExteriorDolbeault.incidence i J * wirtinger true i (u (J.erase i) m) z := by
    have e := congrFun (congrFun (congrFun (exterior_agrees u) z) J) m
    exact e.trans (WeakExteriorDolbeault.dbar_component _ J m z)
  rw [cmp]
  by_cases h : J.card=p+1
  · simp only [proj,if_pos h,cmp]
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : i∈J
    · have hi' : (J.erase i).card=p := by rw [Finset.card_erase_of_mem hi,h]; omega
      simp [hi']
    · simp [WeakExteriorDolbeault.incidence,hi]
  · simp only [proj,if_neg h,Pi.zero_apply]
    apply Finset.sum_eq_zero; intro i _
    by_cases hi : i∈J
    · have hi' : (J.erase i).card≠p := by have he := Finset.card_erase_add_one hi; omega
      simp only [if_neg hi',Pi.zero_apply]
      change _ * ((2:ℂ)⁻¹*(fderiv ℝ (fun _ : Z s => (0:ℂ)) z _ + _*fderiv ℝ (fun _ : Z s => (0:ℂ)) z _)) = 0
      simp
    · simp [WeakExteriorDolbeault.incidence,hi]

theorem differential_smooth {f : Forms s q} (hf : ∀ J, Test (f J)) (J m) :
    Smooth (MatrixExteriorBochner.dbar f J m) := by
  change Smooth (fun z => MatrixExteriorBochner.dbar f J m z)
  simp only [MatrixExteriorBochner.dbar,combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,antiDerivative,KahlerChern.nablaBar]
  exact ContDiff.sum fun i _ => contDiff_const.mul (w_smooth (hf _ _) true _)

theorem support_set {f : Forms s q} (cf : ∀ J, Compact (f J)) :
    ∃ K : Set (Z s), IsCompact K ∧ ∀ J m, tsupport (f J m) ⊆ K :=
  ⟨⋃ J, ⋃ m, tsupport (f J m),isCompact_iUnion (fun J => isCompact_iUnion (fun m => (cf J m).isCompact)),
   fun J m z hz => mem_iUnion.mpr ⟨J,mem_iUnion.mpr ⟨m,hz⟩⟩⟩

theorem differential_compact {f : Forms s q} (cf : ∀ J, Compact (f J)) (J m) :
    HasCompactSupport (MatrixExteriorBochner.dbar f J m) := by
  obtain ⟨K,hK,hf⟩ := support_set cf
  apply hK.of_isClosed_subset isClosed_closure (closure_minimal _ hK.isClosed)
  intro z hz; by_contra out
  apply hz
  have e := congrFun (congrFun (congrFun (exterior_agrees f) z) J) m
  rw [show MatrixExteriorBochner.dbar f J m z = _ from e,WeakExteriorDolbeault.dbar_component]
  exact Finset.sum_eq_zero (fun i _ => by
    change WeakExteriorDolbeault.incidence i J * wirtinger true i (f (J.erase i) m) z = 0
    rw [WeakExteriorDolbeault.w_off (fun h => out (hf (J.erase i) m h)) i,mul_zero])

def raw (p : ℕ) (f : Forms s q) (z : Z s) := AffineMaximalDensity.pack p (field f z)

theorem raw_cont (p : ℕ) {f : Forms s q} (hf : ∀ J, Test (f J)) : Continuous (raw p f) := by
  apply (EuclideanSpace.equiv _ ℂ).symm.continuous.comp
  exact continuous_pi fun i => (hf _ _).continuous

theorem raw_compact (p : ℕ) {f : Forms s q} (cf : ∀ J, Compact (f J)) : HasCompactSupport (raw p f) := by
  obtain ⟨K,hK,hf⟩ := support_set cf
  apply hK.of_isClosed_subset isClosed_closure (closure_minimal _ hK.isClosed)
  intro z hz; by_contra out
  apply hz; ext i
  change f ((enc s p q).symm i).1.val ((enc s p q).symm i).2 z = 0
  exact image_eq_zero_of_nmem_tsupport (fun h => out (hf _ _ h))

def test (M : Model s q r) (p : ℕ) (f : Forms s q) (hf : ∀ J, Test (f J)) (cf : ∀ J, Compact (f J)) : Space M p :=
  HilbertGauge.ofFunction volume (gauge M p).encode (raw p f)
    (GaugeDensity.mem_encode _ (continuous_lin.comp (block_cont M.continuous_G p)) _ (raw_cont p hf) (raw_compact p cf))

theorem forms_test (M : Model s q r) (p : ℕ) (f : Forms s q) (hf : ∀ J, Test (f J)) (cf : ∀ J, Compact (f J)) :
    ∀ᵐ z, ∀ J m, forms M (test M p f hf cf) J m z = proj p f J m z := by
  have e := HilbertGauge.decode_ofFunction volume (gauge M p).encode (gauge M p).inverse (gauge M p).left
    (raw p f) (GaugeDensity.mem_encode _ (continuous_lin.comp (block_cont M.continuous_G p)) _ (raw_cont p hf) (raw_compact p cf))
  filter_upwards [e] with z hz
  intro J m
  change ProjectiveMaximal.component p J m (HilbertGauge.decode volume (gauge M p).encode (gauge M p).inverse (test M p f hf cf) z) = _
  change HilbertGauge.decode volume (gauge M p).encode (gauge M p).inverse (test M p f hf cf) z = _ at hz
  rw [hz]
  by_cases h : J.card=p
  · simp only [ProjectiveMaximal.component,dif_pos h,proj,if_pos h]
    change f ((enc s p q).symm (enc s p q (⟨J,h⟩,m))).1.val _ z = _
    simp
  · simp [ProjectiveMaximal.component,h,proj]

theorem test_graph (M : Model s q r) (p : ℕ) (f : Forms s q) (hf : ∀ J, Test (f J)) (cf : ∀ J, Compact (f J)) :
    (test M p f hf cf,test M (p+1) (MatrixExteriorBochner.dbar f) (differential_smooth hf) (differential_compact cf)) ∈ (D M p).graph := by
  change (_,_) ∈ (WeakGaugeGraph.maximal _ _).graph
  rw [WeakGaugeGraph.maximal_graph]
  have h₁ := forms_test M p f hf cf
  have h₂ := forms_test M (p+1) _ (differential_smooth hf) (differential_compact cf)
  have ee : ExteriorDolbeault.dbar (field (proj p f)) = field (proj (p+1) (MatrixExteriorBochner.dbar f)) := by
    rw [←exterior_agrees,differential_proj]
  have h := WeakExteriorDolbeault.of_smooth (u := field (proj p f)) (proj_smooth hf p) univ
  rw [ee] at h
  exact WeakExteriorDolbeault.congr_ae isOpen_univ h (h₁.mono fun _ e _ => (funext fun J => funext fun m => (e J m).symm))
    (h₂.mono fun _ e _ => (funext fun J => funext fun m => (e J m).symm))

theorem pair_ae (H : KahlerChern.Metric s q) {f g : Forms s q} (u : Forms s q)
    (e : ∀ᵐ z, ∀ J m, f J m z=g J m z) :
    ChernAdjointDomain.totalPair H f u = ChernAdjointDomain.totalPair H g u := by
  apply Finset.sum_congr rfl; intro J _
  apply integral_congr_ae
  filter_upwards [e] with z hz
  simp only [point,hz]

theorem pair_proj (H : KahlerChern.Metric s q) (f u : Forms s q) (hp : PenalizedExteriorGap.homogeneous p u) :
    ChernAdjointDomain.totalPair H (proj p f) u = ChernAdjointDomain.totalPair H f u := by
  apply Finset.sum_congr rfl; intro J _
  by_cases h : J.card=p
  · simp only [proj,if_pos h]
  · simp [proj,h,hp J h,pairing,point]

set_option maxHeartbeats 1200000 in
theorem hilbert_adjoint_tests (M : Model s q r) {H : KahlerChern.Metric s q} (gram : Gram M.G H)
    (p : ℕ) (x : (D M p).adjoint.domain) :
    ChernAdjointDomain.fullAdjointTests H (forms M (x : Space M (p+1))) (forms M ((D M p).adjoint x)) := by
  intro f hf cf
  let v := test M p f hf cf
  let w := test M (p+1) (MatrixExteriorBochner.dbar f) (differential_smooth hf) (differential_compact cf)
  have rel : (v,w) ∈ (D M p).graph := test_graph M p f hf cf
  obtain ⟨a,ha,eqn⟩ := (LinearPMap.mem_graph_iff _).mp rel
  have id := ((D M p).adjoint_isFormalAdjoint (dense M p)).symm a x
  change inner (𝕜 := ℂ) ((D M p) a) (x : Space M (p+1)) =
    inner (𝕜 := ℂ) (a : Space M p) ((D M p).adjoint x) at id
  change (D M p) a = w at eqn
  change (a : Space M p) = v at ha
  rw [eqn,ha,inner_eq M gram,inner_eq M gram] at id
  have iw := pair_ae H (forms M (x : Space M (p+1))) (forms_test M (p+1) _ (differential_smooth hf) (differential_compact cf))
  have iv := pair_ae H (forms M ((D M p).adjoint x)) (forms_test M p f hf cf)
  change ChernAdjointDomain.totalPair H (forms M w) _ = _ at iw
  change ChernAdjointDomain.totalPair H (forms M v) _ = _ at iv
  rw [iw,iv,pair_proj H _ _ (pure M _),pair_proj H _ _ (pure M _)] at id
  exact id

#print axioms hilbert_adjoint_tests
end ADMath.FlatAdjointTests
