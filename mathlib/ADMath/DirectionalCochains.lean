import ADMath.GluedDolbeault
import ADMath.ProjectiveCutoffs
import ADMath.ProjectiveLineTransition

/-! Unitary-chart compatibility of Čech forms. Testing the same finite
exterior sum on arbitrary tangent directions makes the change of complex
coordinates explicit. Holomorphic changes transport each antiholomorphic
differential by their actual tangent map. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ADMath.DirectionalCochains
open ExteriorDolbeault GluedDolbeault ProjectiveCurvature
variable {s t d q q' : ℕ} {ι : Type*} [Fintype ι]

/-- Antiholomorphic part of the real differential, on an arbitrary tangent vector. -/
def antiDir (f : Scalar s) (z v : Z s) : ℂ :=
  (2:ℂ)⁻¹ * (fderiv ℝ f z v + Complex.I * fderiv ℝ f z (Complex.I • v))

theorem antiDir_congr {f g : Scalar s} {z : Z s} (h : f =ᶠ[𝓝 z] g) (v : Z s) :
    antiDir f z v = antiDir g z v := by simp only [antiDir,h.fderiv_eq]

theorem antiDir_basis (f : Scalar s) (z : Z s) (i : Fin s) :
    antiDir f z (Pi.single i 1) = gradient f z i := by
  have e : Complex.I • (Pi.single i 1 : Z s) = Pi.single i Complex.I := by
    ext j; by_cases h : i=j <;> simp [Pi.single_apply,h]
  unfold antiDir; rw [e]; rfl

theorem antiDir_comp {f : Scalar t} {T : Z s → Z t} {z : Z s}
    (hf : DifferentiableAt ℝ f (T z)) (hT : DifferentiableAt ℂ T z) (v : Z s) :
    antiDir (fun y => f (T y)) z v = antiDir f (T z) (fderiv ℂ T z v) := by
  unfold antiDir
  change (2:ℂ)⁻¹ * (fderiv ℝ (f ∘ T) z v + Complex.I * fderiv ℝ (f ∘ T) z (Complex.I • v)) = _
  rw [fderiv_comp z hf (hT.restrictScalars ℝ),hT.fderiv_restrictScalars ℝ]
  simp [map_smul]

def multiply (c : ℂ) : Form d q →+ Form d q :=
  (c • LinearMap.id (R := ℂ) (M := Form d q)).toAddMonoidHom

/-- A directional array represents evaluation in the coordinate directions
of an arbitrary parameter space. Taking the identity frame recovers the
specific components used by the Dolbeault operator. -/
def tested (ρ : ι → Scalar s) (j : ℕ) (u : List ι → Z s → Fin q → ℂ) (z : Z s) (V : Fin d → Z s) :
    Form d q := Cech.evaluate
      ((fun i => multiply (ρ i z)) :: List.replicate j
        (fun i => (wedge (fun k => antiDir (ρ i) z (V k))).toAddMonoidHom))
      (fun l => zeroForm (u l z))

theorem tested_basis (ρ : ι → Scalar s) (j : ℕ) (u : List ι → Z s → Fin q → ℂ) (z : Z s) :
    tested ρ j u z (fun i : Fin s => Pi.single i 1) = glued ρ j u z := by
  simp only [tested,antiDir_basis]; rfl

private theorem sum_map (A : (Fin q → ℂ) →ₗ[ℂ] (Fin q' → ℂ)) (W : List (ι → Form d q →+ Form d q))
    (W' : List (ι → Form d q' →+ Form d q')) (u : List ι → Form d q)
    (h : List.Forall₂ (fun w w' => ∀ i v, fiber A (w i v) = w' i (fiber A v)) W W') :
    fiber A (Cech.evaluate W u) = Cech.evaluate W' (fun l => fiber A (u l)) := by
  induction h generalizing u with
  | nil => rfl
  | cons he h ih =>
    simp only [Cech.evaluate,map_sum]
    exact Finset.sum_congr rfl fun i _ => (he i _).trans (congrArg _ (ih (fun l => u (i::l))))

/-- Finite exterior sums commute with changes of coefficient frame, even
when the equality of the local values holds only for active ordered tuples. -/
theorem compare_weights (j : ℕ) (c : ι → ℂ) (a : ι → Fin d → ℂ)
    (A : (Fin q → ℂ) →ₗ[ℂ] (Fin q' → ℂ)) (u : List ι → Fin q → ℂ) (v : List ι → Fin q' → ℂ)
    (S : Finset ι) (off : ∀ i∉S, c i=0 ∧ a i=0)
    (rep : ∀ l, l.length=j+1 → (∀ i∈l, i∈S) → A (u l) = v l) :
    let W (b : ℕ) := (fun i => multiply (q := b) (d := d) (c i)) ::
      List.replicate j (fun i => (wedge (q := b) (a i)).toAddMonoidHom)
    fiber A (Cech.evaluate (W q) (fun l => zeroForm (u l))) =
      Cech.evaluate (W q') (fun l => zeroForm (v l)) := by
  dsimp only
  have row (k : ℕ) : List.Forall₂
      (fun (w : ι → Form d q →+ Form d q) (w' : ι → Form d q' →+ Form d q') =>
        ∀ i v, fiber A (w i v) = w' i (fiber A v))
      (List.replicate k (fun i => (wedge (a i)).toAddMonoidHom))
      (List.replicate k (fun i => (wedge (a i)).toAddMonoidHom)) := by
    induction k with
    | zero => exact .nil
    | succ k ih => exact .cons (fun i v => fiber_wedge A _ v) ih
  let W := (fun i => multiply (q := q') (d := d) (c i)) ::
    List.replicate j (fun i => (wedge (q := q') (a i)).toAddMonoidHom)
  rw [sum_map A _ W _ (.cons (fun i v => (fiber A).map_smul (c i) v) (row j))]
  have outside : ∀ w∈W, ∀ i∉S, w i=0 := by
    intro w hw i hi
    rcases List.mem_cons.mp hw with e|e
    · rw [e]; ext h J m; simp [multiply,(off i hi).1]
    · rw [List.eq_of_mem_replicate e]; ext h J m; simp [wedge,(off i hi).2]
  change Cech.evaluate W _ = Cech.evaluate W _
  rw [on_active S _ _ outside,on_active S W _ outside]
  apply eval_congr
  intro l hl
  rw [fiber_zeroForm,rep (l.map Subtype.val) (by simpa [W] using hl)]
  intro i hi
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
  exact k.property

/-- The transformation law is derived from the ordinary chain rule.
Only the local coefficient vectors need to satisfy their bundle transition
law, and only at tuples of cutoffs active at the given point. -/
theorem change (j : ℕ) (ρ : ι → Scalar t) (σ : ι → Scalar s)
    (u : List ι → Z t → Fin q → ℂ) (v : List ι → Z s → Fin q' → ℂ)
    (T : Z s → Z t) (z : Z s) (V : Fin d → Z s) (A : (Fin q → ℂ) →ₗ[ℂ] (Fin q' → ℂ))
    (ht : DifferentiableAt ℂ T z) (hρ : ∀ i, DifferentiableAt ℝ (ρ i) (T z))
    (cut : ∀ i, σ i =ᶠ[𝓝 z] fun y => ρ i (T y))
    (rep : ∀ l, l.length=j+1 → (∀ i∈l, z∈tsupport (σ i)) → A (u l (T z)) = v l z) :
    fiber A (tested ρ j u (T z) (fun k => fderiv ℂ T z (V k))) = tested σ j v z V := by
  classical
  let S := Finset.univ.filter (fun i => z ∈ tsupport (σ i))
  have ea i k : antiDir (ρ i) (T z) (fderiv ℂ T z (V k)) = antiDir (σ i) z (V k) :=
    (antiDir_comp (hρ i) ht _).symm.trans (antiDir_congr (cut i).symm _)
  have ec i : ρ i (T z) = σ i z := (cut i).eq_of_nhds.symm
  simp only [tested,ea,ec]
  apply compare_weights j (fun i => σ i z) (fun i k => antiDir (σ i) z (V k)) A _ _ S
  · intro i hi
    have hz : z ∉ tsupport (σ i) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact ⟨(not_mem_tsupport_iff_eventuallyEq.mp hz).eq_of_nhds,funext (fun k => by
      simp [antiDir,fderiv_of_not_mem_tsupport (𝕜 := ℝ) hz])⟩
  · exact fun l hl h => rep l hl (fun i hi => (Finset.mem_filter.mp (h i hi)).2)

#print axioms change
end ADMath.DirectionalCochains
