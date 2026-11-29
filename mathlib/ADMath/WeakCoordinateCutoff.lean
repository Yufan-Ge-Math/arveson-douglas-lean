import ADMath.FlatCutoffOutput

/-! The distributional Leibniz formula with projective pure-degree
coordinates for a compact cutoff of a flat maximal-domain primitive. -/
noncomputable section
open Set Filter MeasureTheory
namespace ADMath.WeakCoordinateCutoff
open ProjectiveCurvature ChartGreen ChartFormsGreen MatrixExteriorBochner
open ProjectiveFormGreen ProjectiveHilbertGauge FlatGaugeMaximal FlatHilbertPair FlatProjectiveInput FlatCutoffOutput
open ChernJointCore ChernWeightedExhaustion
variable {s q t p : ℕ}

theorem hasWeak_of_packed {u v : Forms s q} (h : WeakDbar u v) :
    WeakExteriorDolbeault.HasWeakOn univ (field u) (field v) := by
  refine ⟨fun J m => (locallyIntegrableOn_univ.mpr ?_),fun J m => (locallyIntegrableOn_univ.mpr ?_),?_⟩
  · simpa only [field,ChernJointCore.pack,Equiv.symm_apply_apply] using h.1 (coding s q (J,m))
  · simpa only [field,ChernJointCore.pack,Equiv.symm_apply_apply] using h.2.1 (coding s q (J,m))
  intro J m φ hφ
  have e := h.2.2 (coding s q (J,m)) φ hφ.1 hφ.2.1
  have lead (i) : (∑ k, ChernJointCore.lift (ChernJointCore.insertion s) i (coding s q (J,m)) k *
      ∫ z, ChernJointCore.pack u k z * wirtinger true i φ z) =
      WeakExteriorDolbeault.incidence i J * (∫ z, u (J.erase i) m z * wirtinger true i φ z) := by
    rw [← (coding s q).sum_comp]
    by_cases hi : i∈J <;>
      simp [ChernJointCore.lift,ChernJointCore.pack,Fintype.sum_prod_type,ite_mul,ChernJointCore.insertion,
        ExteriorIncidence.wedge,WeakExteriorDolbeault.incidence,hi]
  simp only [lead,AffineMollifierCore.zeroOrder,Pi.zero_apply,zero_mul,Finset.sum_const_zero,integral_zero,add_zero] at e
  simpa only [field,ChernJointCore.pack,Equiv.symm_apply_apply,WeakExteriorDolbeault.Pair] using e

theorem localized (M : Model s q t) {u : FlatGaugeMaximal.Space M p} {v : FlatGaugeMaximal.Space M (p+1)}
    (h : (u,v) ∈ (D M p).graph) {χ : Scalar s} (hχ : Smooth χ) :
    WeakExteriorDolbeault.HasWeakOn univ (field (multiply χ (forms M u)))
      (field (multiply χ (forms M v) + escape true (insertion s) χ (forms M u))) := by
  apply hasWeak_of_packed
  have h' := WeakSymbolCutoff.weak_times (weak M h) hχ
  rw [comm_pack] at h'
  exact h'

theorem escape_pure (χ : Scalar s) {u : Forms s q} (h : PenalizedExteriorGap.homogeneous p u) :
    PenalizedExteriorGap.homogeneous (p+1) (escape true (insertion s) χ u) := by
  intro J out; funext m z
  change (∑ i, ∑ K, insertion s i J K * (wirtinger true i χ z * u K m z)) = 0
  apply Finset.sum_eq_zero; intro i _
  by_cases hi : i∈J
  · have hp : (J.erase i).card≠p := by have := Finset.card_erase_add_one hi; omega
    simp [insertion,ExteriorIncidence.wedge,hi,ite_mul,h _ hp]
  · simp [insertion,ExteriorIncidence.wedge,hi]

theorem image_component (χ : Scalar s) (M : Model s q t) {p : ℕ} (u : FlatGaugeMaximal.Space M p)
    (z : Z s) (J : Faces s) (m : Fin q) :
    ProjectiveMaximal.component (p+1) J m (wedgeValue χ (coeffs (FlatGaugeMaximal.gauge M p) u) z) =
      escape true (insertion s) χ (forms M u) J m z := by
  by_cases h : J.card=p+1
  · let j := enc s (p+1) q (⟨J,h⟩,m)
    have e := congrFun (FixedCutoffResidual.image_escape χ (forms M u) z (p := p)) j
    have eq : FixedCutoffResidual.ordered p (forms M u) z = fun i => coeffs (FlatGaugeMaximal.gauge M p) u z i := by
      funext i; obtain ⟨⟨K,k⟩,rfl⟩ := (enc s p q).surjective i
      simp only [FixedCutoffResidual.ordered,Equiv.symm_apply_apply,forms,WeakGaugeGraph.read,
        FlatGaugeMaximal.gauge,ProjectiveMaximal.component,dif_pos K.property]; rfl
    rw [eq] at e
    simp only [FixedCutoffResidual.ordered,j,Equiv.symm_apply_apply] at e
    simp only [ProjectiveMaximal.component,dif_pos h]
    exact e.symm
  · simp [ProjectiveMaximal.component,h,escape_pure χ (pure M u) J h]

theorem smul_section {p k : ℕ} {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    {χ : Scalar s} (cχ : Continuous χ) (bound : ∀ z, ‖χ z‖≤1)
    (u : WeakGaugeGraph.Space (ProjectiveMaximal.actual p k hr hF)) :
    let A := ProjectiveMaximal.actual p k hr hF
    ∃ x : WeakGaugeGraph.Space A, coeffs A x =ᵐ[volume] fun z => χ z • coeffs A u z := by
  let A := ProjectiveMaximal.actual p k hr hF
  let f (z : Z s) := χ z • coeffs A u z
  have h : MemLp (fun z => A.encode z (coeffs A u z)) 2 volume :=
    (Lp.memLp u.val).ae_eq (HilbertGauge.realizes volume A.encode A.inverse A.left u).symm
  have h' : MemLp (fun z => χ z • A.encode z (coeffs A u z)) 2 volume :=
    h.of_le_mul (c := 1) (cχ.aestronglyMeasurable.smul h.1) (ae_of_all _ (fun z => by
      change ‖χ z • A.encode z (coeffs A u z)‖ ≤ 1*‖A.encode z (coeffs A u z)‖
      rw [norm_smul]; exact mul_le_mul_of_nonneg_right (bound z) (norm_nonneg _)))
  have hf : MemLp (fun z => A.encode z (f z)) 2 volume := by simpa only [f,map_smul] using h'
  exact ⟨HilbertGauge.ofFunction volume A.encode f hf,HilbertGauge.decode_ofFunction volume A.encode A.inverse A.left f hf⟩

theorem graph {k n p : ℕ} {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (χ : Scalar s) (hχ : Smooth χ)
    (u : FlatGaugeMaximal.Space (PenalizedFlatSolve.model k n hr hF) p)
    (v : FlatGaugeMaximal.Space (PenalizedFlatSolve.model k n hr hF) (p+1))
    (rel : (u,v) ∈ (D (PenalizedFlatSolve.model k n hr hF) p).graph)
    (f : WeakGaugeGraph.Space (ProjectiveMaximal.actual p k hr hF))
    (g e : WeakGaugeGraph.Space (ProjectiveMaximal.actual (p+1) k hr hF))
    (h₁ : coeffs (ProjectiveMaximal.actual p k hr hF) f =ᵐ[volume] fun z =>
      χ z • coeffs (FlatGaugeMaximal.gauge (PenalizedFlatSolve.model k n hr hF) p) u z)
    (h₂ : coeffs (ProjectiveMaximal.actual (p+1) k hr hF) g =ᵐ[volume] fun z =>
      χ z • coeffs (FlatGaugeMaximal.gauge (PenalizedFlatSolve.model k n hr hF) (p+1)) v z)
    (h₃ : coeffs (ProjectiveMaximal.actual (p+1) k hr hF) e =ᵐ[volume]
      wedgeValue χ (coeffs (FlatGaugeMaximal.gauge (PenalizedFlatSolve.model k n hr hF) p) u)) :
    (f,g+e) ∈ (ProjectiveMaximal.dbar p k hr hF).graph := by
  let M := PenalizedFlatSolve.model k n hr hF
  let P := ProjectiveMaximal.actual p k hr hF
  let Q := ProjectiveMaximal.actual (p+1) k hr hF
  change (_,_) ∈ (WeakGaugeGraph.maximal P Q).graph
  rw [WeakGaugeGraph.maximal_graph]
  apply WeakExteriorDolbeault.congr_ae isOpen_univ (localized M rel hχ)
  · filter_upwards [h₁] with z hz
    intro _; funext J m
    change χ z * ProjectiveMaximal.component p J m _ = ProjectiveMaximal.component p J m (coeffs P f z)
    rw [hz,map_smul,smul_eq_mul]
  · filter_upwards [WeakGaugeGraph.read_add Q g e,h₂,h₃] with z add hg he
    intro _; funext J m
    rw [add]
    change χ z * ProjectiveMaximal.component (p+1) J m _ + escape true (insertion s) χ (forms M u) J m z =
      ProjectiveMaximal.component (p+1) J m (coeffs Q g z) + ProjectiveMaximal.component (p+1) J m (coeffs Q e z)
    rw [hg,he,map_smul,smul_eq_mul,image_component]

#print axioms graph
end ADMath.WeakCoordinateCutoff
