import ADMath.FlatGaugeMaximal

/-! The decoded maximal affine exterior operator agrees with the usual
signed distribution differential. The Hilbert scalar product of two
sections equals the integral of the common variable fiber Gram. -/
noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology ComplexConjugate
namespace ADMath.FlatHilbertPair
open ProjectiveCurvature ChartGreen ChartFormsGreen MatrixBochner MatrixExteriorBochner
open ProjectiveFormGreen ProjectiveHilbertGauge ChernWeightedExhaustion FiberGaugeEnergy
open FlatGaugeMaximal
variable {s q r p : ℕ}

def field (u : Forms s q) : ExteriorDolbeault.Field s q := fun z J m => u J m z

private theorem incidence_sum (i : Fin s) (J : Faces s) (v : Faces s → ℂ) :
    (∑ K, ExteriorIncidence.wedge i J K * v K) = WeakExteriorDolbeault.incidence i J * v (J.erase i) := by
  by_cases hi : i∈J <;> simp [ExteriorIncidence.wedge,WeakExteriorDolbeault.incidence,hi,ite_mul]

theorem exterior_agrees (u : Forms s q) :
    field (MatrixExteriorBochner.dbar u) = ExteriorDolbeault.dbar (field u) := by
  funext z J m
  rw [WeakExteriorDolbeault.dbar_component]
  simp only [field,MatrixExteriorBochner.dbar,combine,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Fintype.sum_prod_type,antiDerivative,KahlerChern.nablaBar]
  exact Finset.sum_congr rfl (fun i _ => incidence_sum i J _)

theorem weak_of_exterior {u v : Forms s q} (h : WeakExteriorDolbeault.HasWeakOn univ (field u) (field v)) :
    ChernJointCore.WeakDbar u v := by
  refine ⟨fun k => locallyIntegrableOn_univ.mp (h.source _ _),fun k => locallyIntegrableOn_univ.mp (h.target _ _),?_⟩
  intro j φ hφ cφ
  obtain ⟨⟨J,m⟩,rfl⟩ := (coding s q).surjective j
  have e := h.test J m φ ⟨hφ,cφ,subset_univ _⟩
  have lead (i) : (∑ k, ChernJointCore.lift (ChernJointCore.insertion s) i (coding s q (J,m)) k *
      ∫ z, ChernJointCore.pack u k z * wirtinger true i φ z) =
      WeakExteriorDolbeault.incidence i J * (∫ z, u (J.erase i) m z * wirtinger true i φ z) := by
    rw [← (coding s q).sum_comp]
    simp [ChernJointCore.lift,ChernJointCore.pack,Fintype.sum_prod_type,ite_mul,ChernJointCore.insertion,
      incidence_sum]
  simp only [lead,AffineMollifierCore.zeroOrder,Pi.zero_apply,zero_mul,Finset.sum_const_zero,integral_zero,add_zero]
  simpa only [field,ChernJointCore.pack,Equiv.symm_apply_apply,WeakExteriorDolbeault.Pair] using e

theorem weak (M : Model s q r) {u : Space M p} {v : Space M (p+1)}
    (h : (u,v) ∈ (D M p).graph) : ChernJointCore.WeakDbar (forms M u) (forms M v) := by
  apply weak_of_exterior
  change (_,_) ∈ (WeakGaugeGraph.maximal _ _).graph at h
  rwa [WeakGaugeGraph.maximal_graph] at h

theorem sum_faces (f : Faces s → ℂ) (p : ℕ) (h : ∀ J : Faces s, J.card≠p → f J=0) :
    (∑ J, f J) = ∑ J : AlternatingGram.Face s p, f J.val := by
  have e := Fintype.sum_subtype_add_sum_subtype (fun J : Faces s => J.card=p) f
  have zero : (∑ J : {J : Faces s // ¬ J.card=p}, f J.val) = 0 :=
    Finset.sum_eq_zero fun J _ => h J.val J.property
  rw [zero,add_zero] at e
  exact e.symm

theorem pair_integrable {G : ChernWeightedExhaustion.Gauge s q r} {H : KahlerChern.Metric s q}
    (gram : Gram G H) {u v : Forms s q} (hu : L2 G u) (hv : L2 G v) (J : Faces s) :
    Integrable (point H (u J) (v J)) := by
  simp_rw [show point H (u J) (v J) = fun z => ∑ k, conj (ChernWeightedExhaustion.read G u J k z) *
      ChernWeightedExhaustion.read G v J k z from funext (point_gram gram u v J)]
  apply integrable_finset_sum _; intro k _
  have hconj := Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hu J k)
  exact hconj.integrable_mul (hv J k)

theorem inner_eq (M : Model s q r) {H : KahlerChern.Metric s q} (gram : Gram M.G H)
    (u v : Space M p) :
    inner (𝕜 := ℂ) u v = ChernAdjointDomain.totalPair H (forms M u) (forms M v) := by
  change inner (𝕜 := ℂ) u.val v.val = _
  rw [MeasureTheory.L2.inner_def]
  unfold ChernAdjointDomain.totalPair pairing
  rw [←integral_finset_sum _ (fun J _ => pair_integrable gram (weighted M u) (weighted M v) J)]
  apply integral_congr_ae
  filter_upwards [field_encoded M u,field_encoded M v] with z hU hV
  rw [sum_faces _ p (fun J out => by simp [pure M u J out,point])]
  change (∑ j, inner (𝕜 := ℂ) (u.val z j) (v.val z j)) = _
  rw [← (enc s p r).sum_comp]
  simp only [Fintype.sum_prod_type,point_gram gram,hU,hV,RCLike.inner_apply,Complex.star_def,mul_comm]

theorem norm_eq (M : Model s q r) {H : KahlerChern.Metric s q} (gram : Gram M.G H)
    (u : Space M p) : ‖u‖^2 = (normSquare H (forms M u)).re := by
  have e := congrArg Complex.re (inner_eq M gram u u)
  rw [inner_self_eq_norm_sq_to_K] at e
  calc
    ‖u‖^2 = ((‖u‖^2 : ℝ) : ℂ).re := rfl
    _ = _ := by rw [Complex.ofReal_pow]; exact e

end ADMath.FlatHilbertPair
