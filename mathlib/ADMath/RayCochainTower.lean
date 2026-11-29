import ADMath.RayUniformRadii
import ADMath.ProjectiveCochainTower
import ADMath.ProjectiveDescentMass

/-! Constructing a single cochain tower on projective rays for an entire
homogeneous input; the same tower obeys the geometric signed face equations
and the physical bounds entering Dolbeault gluing. -/
noncomputable section
open Set Metric MeasureTheory MvPolynomial
open scoped ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayCochainTower
open ProjectiveMeasure ProjectiveInvariance ProjectiveChordal ProjectiveCutoffs
open ProjectiveLocalIntegral ProjectiveDescentMass ProjectiveGluingEstimate RayResolution
open RayUniformRadii ShrinkingCochains ProjectiveCochainSections ProjectiveCochainTower
open ProjectiveCurvature UnitaryResolution
variable {s : ℕ}

structure Mesh (s : ℕ) where
  points : Finset (Base s)
  first : points

instance (F : Mesh s) : Inhabited F.points := ⟨F.first⟩

def Height (M : Model s) (F : Mesh s) (h : Poly (s+1)) (i : F.points) :=
  Real.sqrt (localSup (descend (SphereLift.valueSq h)) M.r i.val)

def Raw (M : Model s) (F : Mesh s) (v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j)
    (j : ℕ) (l : List F.points) (y : Base s) := M.underlying (v j l y)

def PhysicalLayer (M : Model s) (rad : Radii s) (F : Mesh s) (h : Poly (s+1))
    (v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j) (j : ℕ) :=
  Layer (fun p : F.points => p.val) (rad.ε*M.r) (Height M F h) (fun j => rad.inner j*M.r)
    rad.cost M.holOps M.delta j (v j) (v (j+1))

theorem construct (M : Model s) (rad : Radii s)
    (solve : ∀ j, Solve M (rad.outer j) (rad.inner j) (rad.cost j)) (F : Mesh s)
    {h : Poly (s+1)} (hi : h∈M.I) (hom : h.IsHomogeneous M.n) :
    ∃ v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j, v 0=(fun _ => M.datum h) ∧
      ∀ j≤s, PhysicalLayer M rad F h v j := by
  apply exists_tower (fun p:F.points => p.val) (rad.ε*M.r) (Height M F h) (fun j => rad.inner j*M.r)
    (fun j => rad.outer j*M.r) rad.cost M.holOps M.delta s (M.datum h) (fun _ => Real.sqrt_nonneg _) rad.cost_nonneg
  · intro i g A hA hg size comp
    exact solve 0 i.val 0 (Nat.zero_le _) g hA hg comp size
  · intro i
    simpa only [rad.outer_zero,one_mul,Height] using M.datum_on_ball hi hom i.val M.positive
  · intro j hj
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (rad.next j hj) M.positive.le
  · intro j hj i g A hA hg bd
    exact solve (j+1) i.val (j+1) (by omega) g hA hg (fun y hy => (bd y hy).2) (fun y hy => (bd y hy).1)

theorem geometric (M : Model s) (rad : Radii s) (F : Mesh s) {h : Poly (s+1)}
    {v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j} {j : ℕ} (lay : PhysicalLayer M rad F h v j) :
    GeometricLayer (ε:=rad.ε*M.r) (a:=fun j => rad.inner j*M.r) M.rank M.twist M.rawD (Raw M F v) j := by
  intro l hl hn
  have data := lay l hl hn
  refine ⟨M.analytic_section isOpen_ball data.1,?_⟩
  intro y hy
  exact (data.2 y hy).1

def gluedMass (M : Model s) (rad : Radii s) (F : Mesh s) (v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j)
    (j : ℕ) (charts : Base s → Unitary s) (y : Base s) :=
  formSq M.B j M.r y (forms (t:=rad.η*M.r) M.rank M.twist (Raw M F v) j (charts y) 0)

theorem presented (M : Model s) (rad : Radii s) (F : Mesh s) {h : Poly (s+1)}
    {v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j} {j : ℕ} (hj : j≤s)
    (lay : PhysicalLayer M rad F h v j) (charts : Base s → Unitary s)
    (centered : ∀ y, ProjectiveChordal.center (charts y)=y) (x : Base s) :
    PresentedAt F.points M.B j M.n M.r 1 rad.η (nextBound rad.cost j)
      (descend (SphereLift.valueSq h)) (gluedMass M rad F v j charts) x := by
  let U := charts x
  refine ⟨U,centered x,(fun l => localize (M.twist (j+1)) U ((Raw M F v) (j+1) l)),rfl,?_⟩
  intro l len near
  have small : 2*(rad.η*M.r) ≤ rad.inner j*M.r := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (rad.inside j hj) M.positive.le
  have sep : 2*(2*(rad.η*M.r)) ≤ rad.ε*M.r := by
    have eq : 2*(2*(rad.η*M.r))=4*rad.η*M.r := by ring
    rw [eq]; exact mul_le_mul_of_nonneg_right rad.sep M.positive.le
  have yn (i : F.points) (hi : i∈l) : x∈ball i.val (2*(rad.η*M.r)) := near i hi
  have hn := near_of_common_ball (fun p:F.points => p.val) (rad.ε*M.r) (2*(rad.η*M.r)) sep yn
  have head : l.headD default∈l := by cases l with
                                      | nil => simp at len
                                      | cons i l => simp
  have here := ball_subset_ball small (yn _ head)
  have bound := ((lay l len hn).2 x here).2
  have ev := M.value_localize (j+1) (by omega) U (v (j+1) l) 0
  rw [smul_zero] at ev
  have ctr : point U 0=x := (center_chart_zero U).trans (centered x)
  rw [ctr] at ev
  refine ev.trans_le ?_
  simp only [one_mul,Height] at bound ⊢
  exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans bound)).mpr bound

/-- The family data and each cover are chosen before the polynomial input.
For each homogeneous input, the *same* cochains satisfy all local face
equations, analytic gluing hypotheses and pointwise squared-energy bounds. -/
theorem uniform_tower_at (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) {R : ℝ} (hR : 0<R) :
    ∃ (rad : Radii s) (N : ℕ), ∀ M : Model s, Eligible M (FixedResolutionLift.selection m H bound) H R →
      ∃ F : Mesh s, (F.points : Set (Base s)).Pairwise (fun x y => rad.η*M.r≤dist x y) ∧
      (∀ x : Base s, ∃ p∈F.points, dist x p<rad.η*M.r) ∧
      (∀ x : Base s, (active F.points (rad.η*M.r) x).card≤N) ∧
      ∀ h : Poly (s+1), h∈M.I → h.IsHomogeneous M.n →
      ∃ v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j, v 0=(fun _ => M.datum h) ∧
        ∀ j≤s, PhysicalLayer M rad F h v j ∧
          GeometricLayer (ε:=rad.ε*M.r) (a:=fun j => rad.inner j*M.r) M.rank M.twist M.rawD (Raw M F v) j ∧
          ∀ charts : Base s → Unitary s, (∀ y, ProjectiveChordal.center (charts y)=y) → ∀ x,
            PresentedAt F.points M.B j M.n M.r 1 rad.η (nextBound rad.cost j) (descend (SphereLift.valueSq h))
              (gluedMass M rad F v j charts) x := by
  let D := FixedResolutionLift.selection m H bound
  obtain ⟨rad,all⟩ := uniform_radii_at m H bound hR
  obtain ⟨N,pack⟩ := ProjectivePacking.projective_net s rad.eta_pos (2*rad.η)
  refine ⟨rad,N,?_⟩
  intro M matchM
  obtain ⟨A,sep,cov,ov⟩ := pack M.positive
  obtain ⟨p,hp,_⟩ := cov (hopf (MovingTensorNorm.north s))
  let F : Mesh s := ⟨A,⟨p,hp⟩⟩
  refine ⟨F,sep,cov,fun x => ?_,?_⟩
  · simpa only [active,mul_assoc,F] using ov x
  · intro h hi hom
    obtain ⟨v,start,layers⟩ := construct M rad (all M matchM) F hi hom
    exact ⟨v,start,fun j hj => ⟨layers j hj,geometric M rad F (layers j hj),
      presented M rad F hj (layers j hj)⟩⟩

theorem uniform_tower (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) {R : ℝ} (hR : 0<R) :
    ∃ D : ℕ, 1≤D ∧ ∃ (rad : Radii s) (N : ℕ), ∀ M : Model s, Eligible M D H R →
      ∃ F : Mesh s, (F.points : Set (Base s)).Pairwise (fun x y => rad.η*M.r≤dist x y) ∧
      (∀ x : Base s, ∃ p∈F.points, dist x p<rad.η*M.r) ∧
      (∀ x : Base s, (active F.points (rad.η*M.r) x).card≤N) ∧
      ∀ h : Poly (s+1), h∈M.I → h.IsHomogeneous M.n →
      ∃ v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j, v 0=(fun _ => M.datum h) ∧
        ∀ j≤s, PhysicalLayer M rad F h v j ∧
          GeometricLayer (ε:=rad.ε*M.r) (a:=fun j => rad.inner j*M.r) M.rank M.twist M.rawD (Raw M F v) j ∧
          ∀ charts : Base s → Unitary s, (∀ y, ProjectiveChordal.center (charts y)=y) → ∀ x,
            PresentedAt F.points M.B j M.n M.r 1 rad.η (nextBound rad.cost j) (descend (SphereLift.valueSq h))
              (gluedMass M rad F v j charts) x :=
  ⟨FixedResolutionLift.selection m H bound, FixedResolutionLift.selection_positive m H bound,
    uniform_tower_at m H bound hR⟩

#print axioms uniform_tower
#print axioms construct
#print axioms geometric
#print axioms presented
end ADMath.RayCochainTower
