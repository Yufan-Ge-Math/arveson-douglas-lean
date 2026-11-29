import ADMath.RayPolynomialData

/-! One family of shrinking radii for the full ray-valued resolution
tower, uniformly over the ideals, prescribed resolutions and high degrees. -/
noncomputable section
open Set Metric MvPolynomial
open scoped ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayUniformRadii
open ProjectiveMeasure ProjectiveInvariance ProjectiveChordal ChordalDivision
open RayResolution ShrinkingCochains
variable {s : ℕ}

def Eligible (M : Model s) (D : ℕ) (H : ℕ → ℕ) (R : ℝ) : Prop :=
  M.D=D ∧ M.H=H ∧ GradedIdeal M.I ∧ (∀ k, IdealLimits.hilbertValue M.I k=M.H k) ∧
  0<M.n ∧ M.r=R/Real.sqrt M.n ∧ M.r≤1

def Solve (M : Model s) (b a C : ℝ) : Prop :=
  ∀ x : Base s, ∀ j≤s+1, ∀ g : Section M.Fiber j, ∀ {A : ℝ}, 0≤A →
    M.holOps.hol j (ball x (b*M.r)) g → M.Compatible (ball x (b*M.r)) j g →
    (∀ y∈ball x (b*M.r), ‖g y‖≤A) →
    ∃ v : Section M.Fiber (j+1), M.holOps.hol (j+1) (ball x (a*M.r)) v ∧
      ∀ y∈ball x (a*M.r), M.delta j y (v y)=g y ∧ ‖v y‖≤C*A

theorem compatible_mono (M : Model s) {S T : Set (Base s)} (inc : S⊆T) (j : ℕ)
    {g : Section M.Fiber j} (h : M.Compatible T j g) : M.Compatible S j g := by
  cases j with
  | zero =>
    obtain ⟨v,hv,he⟩ := h
    exact ⟨v,M.holOps.mono 1 inc hv,fun y hy => he y (inc hy)⟩
  | succ j => exact fun y hy => h y (inc hy)

private theorem min_radius (a : ℕ → ℝ) (hp : ∀ j, 0<a j) (k : ℕ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ j≤k, δ≤a j := by
  induction k with
  | zero => exact ⟨a 0,hp _,fun j hj => by simpa using (Nat.le_zero.mp hj) ▸ (le_rfl : a 0 ≤ a 0)⟩
  | succ k ih =>
    obtain ⟨δ,hδ,h⟩ := ih
    refine ⟨min δ (a (k+1)),lt_min hδ (hp _),?_⟩
    intro j hj
    by_cases he : j=k+1
    · subst j; exact min_le_right .. 
    · exact (min_le_left ..).trans (h j (by omega))

/-- All geometric choices preceding the cover, with the first input
radius normalized to one. -/
structure Radii (s : ℕ) where
  outer : ℕ → ℝ
  inner : ℕ → ℝ
  cost : ℕ → ℝ
  ε : ℝ
  η : ℝ
  outer_zero : outer 0=1
  positive : ∀ j, 0 < inner j
  shrink : ∀ j, inner j<outer j
  cost_nonneg : ∀ j, 0≤cost j
  eta_pos : 0<η
  sep : 4*η≤ε
  inside : ∀ j≤s, 2*η ≤ inner j
  next : ∀ j<s, outer (j+1)+ε ≤ inner j

theorem uniform_radii_at (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) {R : ℝ} (hR : 0<R) :
    ∃ rad : Radii s, ∀ M : Model s, Eligible M (FixedResolutionLift.selection m H bound) H R →
      ∀ j, Solve M (rad.outer j) (rad.inner j) (rad.cost j) := by
  let D := FixedResolutionLift.selection m H bound
  let P := fun (_ : ℕ) (t a C : ℝ) => ∀ M : Model s, Eligible M D H R → Solve M t a C
  have per (j : ℕ) (t : ℝ) (ht : 0<t) : ∃ a C : ℝ, 0<a ∧ a<t ∧ 0≤C ∧ P j t a C := by
    let b := min t 1
    have hb : 0<b := lt_min ht zero_lt_one
    obtain ⟨a,K,ha,hab,hK,charts,hc,lifts⟩ := fixed_on_balls_at m H bound hb hR
    refine ⟨a,Real.sqrt K,ha,hab.trans_le (min_le_left ..),Real.sqrt_nonneg _,?_⟩
    intro M eligible x l hl g A hA hg cmp size
    obtain ⟨eD,eH,hI,hilb,hn,er,hr⟩ := eligible
    change M.D = FixedResolutionLift.selection m H bound at eD
    rw [←eD] at lifts
    subst H
    have loc : Local (charts x) M.B M.r M.n b a K := by
      rw [er]
      exact lifts M.I hI hilb M.B M.resolves M.n M.high hn (er ▸ hr) x
    have sub : ball x (b*M.r) ⊆ ball x (t*M.r) :=
      ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left ..) M.positive.le)
    have small : a*M.r≤1 := mul_le_one₀ (hab.le.trans (min_le_right ..)) M.positive.le hr
    have h := M.ray_lift small hK loc hl g hA
    rw [hc x] at h
    exact h (M.holOps.mono l sub hg) (compatible_mono M sub l cmp) (fun y hy => size y (sub hy))
  obtain ⟨a,b,C,b0,bounds,ε,hε,hn⟩ := choose_radii P per s 1 zero_lt_one
  obtain ⟨δ,hδ,hfloor⟩ := min_radius a (fun j => (bounds j).1) s
  let η := (min ε δ)/8
  have Hη : 0<η := div_pos (lt_min hε hδ) (by norm_num)
  have sep : 4*η≤ε := by dsimp [η]; linarith [min_le_left ε δ]
  have small (j) (hj : j≤s) : 2*η ≤ a j := by dsimp [η]; linarith [min_le_right ε δ,hfloor j hj]
  refine ⟨⟨b,a,C,ε,η,b0,fun j => (bounds j).1,fun j => (bounds j).2.1,
    fun j => (bounds j).2.2.1,Hη,sep,small,hn⟩,fun M hM j => (bounds j).2.2.2 M hM⟩

theorem uniform_radii (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) {R : ℝ} (hR : 0<R) :
    ∃ D : ℕ, 1≤D ∧ ∃ rad : Radii s, ∀ M : Model s, Eligible M D H R →
      ∀ j, Solve M (rad.outer j) (rad.inner j) (rad.cost j) :=
  ⟨FixedResolutionLift.selection m H bound, FixedResolutionLift.selection_positive m H bound,
    uniform_radii_at m H bound hR⟩

#print axioms uniform_radii
end ADMath.RayUniformRadii
