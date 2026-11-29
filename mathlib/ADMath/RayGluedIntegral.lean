import ADMath.CenteredGluing

/-! Actual global L² bounds for the glued projective ray tower. -/
noncomputable section
open Set Metric Filter MeasureTheory MvPolynomial
open scoped Topology NNReal ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayGluedIntegral
open CenteredFrames CenteredCutoffs CenteredGluing ProjectiveCochainSections ProjectiveCochainTower
open ProjectiveCutoffs ProjectiveChordal ProjectiveMeasure ProjectiveAtlas ProjectiveInvariance ProjectiveCurvature
open ExteriorDolbeault GluedDolbeault MovingTensorNorm SphereMoments SphereLift ShrinkingCochains
open RayResolution RayCochainTower RayUniformRadii ProjectiveGluingEstimate ProjectiveDescentMass ResolutionEmbedding
variable {s : ℕ}

theorem centered_forms_measurable {F : Finset (Base s)} [Inhabited F] {ε t : ℝ} {a : ℕ → ℝ}
    (n : ℕ → ℕ) (k : ∀ j, Fin (n j) → ℕ)
    (D : ∀ j, Base s → (Fin (n (j+1)) → ℂ) →ₗ[ℂ] (Fin (n j) → ℂ))
    (v : (j : ℕ) → List F → Base s → Fin (n j) → ℂ)
    {j : ℕ} (layer : GeometricLayer (ε:=ε) (a:=a) n k D v j) (ht : 0<t)
    (cover : ∀ x : Base s, ∃ i∈F, dist x i<t) (sep : 2*(2*t) ≤ ε) (small : 2*t≤a j)
    (J : KahlerForm.Face s) (m : Fin (n (j+1))) :
    Measurable (fun z : Z s => forms (t:=t) n k v j (unitary z) 0 J m) := by
  classical
  let c := fun l : List F => ShrinkingCochains.center (fun i : F => i.val) l
  let B := fun l : List F => ball (c l) (a j)
  let good := fun l : List F => Near (fun i : F => i.val) ε l
  let u := fun (z : Z s) (l : List F) => localize (k (j+1)) (unitary z) (v (j+1) l)
  let w := fun (z : Z s) (l : List F) (_ : Z s) (m : Fin (n (j+1))) =>
    if good l then (affine ⁻¹' B l).indicator (fun y => u y l 0 m) z else 0
  have wm (l : List F) (len : l.length=j+1) (m : Fin (n (j+1))) : Measurable (fun z => w z l 0 m) := by
    by_cases g : good l
    · simpa only [w,if_pos g] using clipped (B:=B l) isOpen_ball _ _ ((layer l len g).1 (standard s)) m
    · simp [w,g]
  let ρ := fun (z : Z s) => cutIn (actual F t) (unitary z)
  have me := glued_measurable ρ (fun _ => 0) j (fun i => measurable_rho ht cover i 0)
    (measurable_gradient ht cover) w wm J m
  convert me using 1
  funext z
  change glued (ρ z) j (u z) 0 J m = glued (ρ z) j (w z) 0 J m
  apply congrArg (fun f : Form s (n (j+1)) => f J m)
  let S := Finset.univ.filter (fun i : F => affine z∈ball i.val (2*t))
  apply glued_congr _ _ _ _ _ S
  · intro i hi
    by_contra hz
    apply hi
    have h := active_inside ht (unitary z) 0 i hz
    rw [show point (unitary z) 0=affine z from (center_chart_zero _).trans (center_affine z)] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  · intro l len hS
    have yn (i : F) (hi : i∈l) : affine z∈ball i.val (2*t) := (Finset.mem_filter.mp (hS i hi)).2
    have g : good l := near_of_common_ball _ ε (2*t) sep yn
    have head : l.headD default∈l := by cases l with
                                        | nil => simp at len
                                        | cons i l => simp
    have here : z∈affine ⁻¹' B l := ball_subset_ball small (yn _ head)
    ext b
    simp [w,g,here]

theorem measurable_tensor {D : ℕ} (r : ℝ) (u : Z s → TensorMetric.Tensor (s+1) D)
    (hm : ∀ w, Measurable (fun z => u z w)) :
    Measurable (fun z => tensorEnergy r (u z) (affine z)) := by
  have hv (i : Fin (s+1)) : Measurable (fun z : Z s => (affineUnit z : Space s) i) :=
    ((PiLp.proj (p:=2) (𝕜:=ℂ) (β:=fun _ : Fin (s+1) => ℂ) i).continuous.comp continuous_unit).measurable
  have mat (i j : Fin (s+1)) :
      Measurable (fun z : Z s => TensorMetric.transverse (fun k => (affineUnit z : Space s) k) r i j) := by
    exact measurable_const.add ((measurable_const.mul (Complex.continuous_conj.measurable.comp (hv i))).mul (hv j))
  simp only [affine,tensorEnergy_hopf,atUnit,energy,TensorMetric.power]
  exact Finset.measurable_sum _ fun a _ => (Finset.measurable_sum _ fun b _ => (hm b).mul
    (Finset.measurable_prod _ fun k _ => mat (a k) (b k))).norm.pow_const 2

theorem measurable_mass (M : Model s) (rad : Radii s) (F : Mesh s)
    {v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j} {j : ℕ} (hj : j≤s)
    (cov : ∀ x : Base s, ∃ i∈F.points, dist x i<rad.η*M.r)
    (layer : GeometricLayer (ε:=rad.ε*M.r) (a:=fun j => rad.inner j*M.r) M.rank M.twist M.rawD (Raw M F v) j) :
    AEStronglyMeasurable (gluedMass M rad F v j centered) (projectiveVolume s) := by
  let mass := gluedMass M rad F v j centered
  have η := rad.eta_pos; have hr := M.positive
  have sep : 2*(2*(rad.η*M.r)) ≤ rad.ε*M.r := by
    rw [show 2*(2*(rad.η*M.r))=(4*rad.η)*M.r by ring]
    exact mul_le_mul_of_nonneg_right rad.sep hr.le
  have small : 2*(rad.η*M.r) ≤ rad.inner j*M.r := by
    rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (rad.inside _ hj) hr.le
  let f := fun (z : Z s) => forms (t:=rad.η*M.r) M.rank M.twist (Raw M F v) j (unitary z) 0
  have mf (J : KahlerForm.Face s) (m : Fin (M.rank (j+1))) : Measurable (fun z => f z J m) :=
    centered_forms_measurable _ _ _ _ layer (mul_pos η hr) cov sep small J m
  have eq (z : Z s) : mass (affine z) = ∑ J,
      tensorEnergy M.r (assemble (embed M.B j) (f z J)) (affine z) := by
    simp only [mass,gluedMass,centered_affine,formSq,physicalMap_sq,f]
  have meas : Measurable (fun z : Z s => mass (affine z)) := by
    simp only [eq]
    exact Finset.measurable_sum _ fun J _ => measurable_tensor _ _
      (fun w => Finset.measurable_sum _ fun l _ => (mf J l).mul_const _)
  have aed : ∀ᵐ y ∂projectiveVolume s, y∈HopfCoordinates.domain s := by
    rw [ae_iff]; exact hyperplane_null s
  apply ((meas.comp (HopfCoordinates.measurable_coords s)).aestronglyMeasurable).congr
  filter_upwards [aed] with y hy
  exact congrArg mass (affine_coords hy)

/-- All estimates refer to the same selected, smooth chartwise form. -/
def IntegralLayer (M : Model s) (rad : Radii s) (N : ℕ) (L : ℝ≥0) (R : ℝ) (F : Mesh s)
    (h : Poly (s+1)) (v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j) (j : ℕ) : Prop :=
  let mass := gluedMass M rad F v j centered
  Integrable mass (projectiveVolume s) ∧
  (∫ y, mass y ∂projectiveVolume s) ≤
    (cochainConstant s N j L rad.η (nextBound rad.cost j)/M.r^(2*j) *
      meanConstant s (1+2*rad.η) R) * ∫ y, descend (SphereLift.valueSq h) y ∂projectiveVolume s

/-- Uniform local lifting, signed descent, smooth gluing and global physical
squared-mass estimates, with a single degree threshold for the whole family.
The cover is fixed before choosing the homogeneous polynomial. -/
theorem uniform_integral_at (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) {R : ℝ} (hR : 0<R) :
    ∃ (rad : Radii s) (N : ℕ) (L : ℝ≥0) (n₀ : ℕ),
      ∀ M : Model s, Eligible M (FixedResolutionLift.selection m H bound) H R → n₀≤M.n → ∃ F : Mesh s,
      (∀ x : Base s, ∃ p∈F.points, dist x p<rad.η*M.r) ∧
      (∀ x : Base s, (active F.points (rad.η*M.r) x).card≤N) ∧
      ∀ h : Poly (s+1), h∈M.I → h.IsHomogeneous M.n →
      ∃ v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j, v 0=(fun _ => M.datum h) ∧
        ∀ j≤s, PhysicalLayer M rad F h v j ∧
          GeometricLayer (ε:=rad.ε*M.r) (a:=fun j => rad.inner j*M.r) M.rank M.twist M.rawD (Raw M F v) j ∧
          IntegralLayer M rad N L R F h v j := by
  let D := FixedResolutionLift.selection m H bound
  obtain ⟨rad,N,all⟩ := uniform_tower_at m H bound hR
  obtain ⟨L,lip⟩ := model_lipschitz s
  let P : ℝ := 1+2*rad.η+2*((s:ℝ)+1)
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt ((P*R)^2)
  refine ⟨rad,N,L,n₀,?_⟩
  intro M eligible hn
  obtain ⟨F,_,cov,ov,exist⟩ := all M eligible
  refine ⟨F,cov,ov,?_⟩
  intro h hi hom
  obtain ⟨v,hv,lay⟩ := exist h hi hom
  refine ⟨v,hv,?_⟩
  intro j hj
  obtain ⟨phys,geo,pointwise⟩ := lay j hj
  refine ⟨phys,geo,?_⟩
  obtain ⟨_,_,_,_,npos,hr,r1⟩ := eligible
  have npos' : 0<(M.n:ℝ) := by exact_mod_cast npos
  have sqrtpos := Real.sqrt_pos.mpr npos'
  have sqrtSq := Real.sq_sqrt npos'.le
  have big : (P*R)^2 ≤ (M.n:ℝ) := hn₀.le.trans (by exact_mod_cast hn)
  have radius : P*M.r≤1 := by
    rw [hr,←mul_div_assoc,div_le_one sqrtpos]
    nlinarith only [big,sqrtSq,sqrtpos]
  have scale : (M.n:ℝ)*M.r^2 ≤ R^2 := by
    rw [hr,div_pow,sqrtSq]
    exact le_of_eq (by field_simp)
  have cost (i : ℕ) : 0≤nextBound rad.cost i := by
    induction i with
    | zero => exact rad.cost_nonneg 0
    | succ i ih => exact mul_nonneg (rad.cost_nonneg _) (mul_nonneg (by positivity) ih)
  exact global_bound hom (measurable_mass M rad F hj cov geo) M.positive r1 rad.eta_pos zero_lt_one
    (cost j) scale radius lip cov ov M.B j (pointwise centered centered_at)

theorem uniform_integral (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) {R : ℝ} (hR : 0<R) :
    ∃ D : ℕ, 1≤D ∧ ∃ (rad : Radii s) (N : ℕ) (L : ℝ≥0) (n₀ : ℕ),
      ∀ M : Model s, Eligible M D H R → n₀≤M.n → ∃ F : Mesh s,
      (∀ x : Base s, ∃ p∈F.points, dist x p<rad.η*M.r) ∧
      (∀ x : Base s, (active F.points (rad.η*M.r) x).card≤N) ∧
      ∀ h : Poly (s+1), h∈M.I → h.IsHomogeneous M.n →
      ∃ v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j, v 0=(fun _ => M.datum h) ∧
        ∀ j≤s, PhysicalLayer M rad F h v j ∧
          GeometricLayer (ε:=rad.ε*M.r) (a:=fun j => rad.inner j*M.r) M.rank M.twist M.rawD (Raw M F v) j ∧
          IntegralLayer M rad N L R F h v j :=
  ⟨FixedResolutionLift.selection m H bound, FixedResolutionLift.selection_positive m H bound,
    uniform_integral_at m H bound hR⟩

#print axioms uniform_integral
#print axioms measurable_mass
#print axioms centered_forms_measurable
end ADMath.RayGluedIntegral
