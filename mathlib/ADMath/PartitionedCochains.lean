import ADMath.ShrinkingCochains
import ADMath.ProjectiveCurvature

/-! At a point only cutoffs whose balls contain that point can contribute.
Restriction of the sums to those indices makes each local Čech face
equation available. The surviving sum is the derivative-cutoff term. -/
noncomputable section
open Set Metric ADMath.ShrinkingCochains
namespace ADMath.PartitionedCochains
variable {ι E F : Type*} [Fintype ι] [AddCommGroup E] [AddCommGroup F]

private theorem sum_active (S : Finset ι) (f : ι → F) (h : ∀ i ∉ S, f i = 0) :
    ∑ i, f i = ∑ i : S, f i := by
  rw [← Finset.sum_subtype S (fun _ => Iff.rfl)]
  exact (Finset.sum_subset (Finset.subset_univ S) (fun i _ hn => h i hn)).symm

private theorem eval_active (S : Finset ι) (W : List (ι → E →+ E)) (f : List ι → E)
    (off : ∀ w ∈ W, ∀ i ∉ S, w i = 0) :
    Cech.evaluate W f =
      Cech.evaluate (W.map (fun w (i : S) => w i.val)) (fun l => f (l.map Subtype.val)) := by
  induction W generalizing f with
  | nil => rfl
  | cons w W ih =>
    simp only [List.map_cons,Cech.evaluate]
    rw [sum_active S _ (fun i hi => by rw [off w (by simp) i hi]; rfl)]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (w i.val) (ih (fun l => f (i.val::l)) (fun w hw => off w (by simp [hw])))

private theorem sum_map {κ : Type*} [Fintype κ] (A : E →+ F) (W : List (κ → E →+ E))
    (V : List (κ → F →+ F)) (f : List κ → E)
    (h : List.Forall₂ (fun (e : κ → E →+ E) (v : κ → F →+ F) => ∀ (i : κ) u, A (e i u) = v i (A u)) W V) :
    A (Cech.evaluate W f) = Cech.evaluate V (fun l => A (f l)) := by
  induction h generalizing f with
  | nil => rfl
  | cons he h ih =>
    simp only [Cech.evaluate,map_sum]
    exact Finset.sum_congr rfl fun i _ => (he i _).trans (congrArg _ (ih (fun l => f (i::l))))

private theorem eval_eq {κ : Type*} [Fintype κ] (W : List (κ → F →+ F)) (f g : List κ → F)
    (h : ∀ l, l.length = W.length → f l = g l) : Cech.evaluate W f = Cech.evaluate W g := by
  induction W generalizing f g with
  | nil => exact h [] rfl
  | cons w W ih =>
    simp only [Cech.evaluate]
    exact Finset.sum_congr rfl (fun i _ => congrArg _ (ih _ _ (fun l hl => h (i::l) (by simp [hl]))))

omit [Fintype ι] in
private theorem faces_reindex {κ : Type*} (q : κ → ι) (f : List ι → F) (l : List κ) :
    Cech.faces f (l.map q) = Cech.faces (fun t => f (t.map q)) l := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,Cech.faces,ih]

theorem partition_active (S : Finset ι) (A : E →+ F) (r e : ι → E →+ E) (ρ η : ι → F →+ F)
    (commρ : ∀ i u, A (r i u) = ρ i (A u)) (commη : ∀ i u, A (e i u) = η i (A u))
    (hr : ∀ i ∉ S, r i=0) (he : ∀ i ∉ S, e i=0)
    (hρoff : ∀ i ∉ S, ρ i=0) (hηoff : ∀ i ∉ S, η i=0)
    (unit : ∀ u, ∑ i, ρ i u = u) (zero : ∀ u, ∑ i, η i u = 0)
    (n : ℕ) (u : List ι → E) (v : List ι → F)
    (eqn : ∀ l : List S, l.length=n+2 → A (u (l.map Subtype.val)) = Cech.faces v (l.map Subtype.val)) :
    A (Cech.evaluate (r :: List.replicate (n+1) e) u) = Cech.evaluate (List.replicate (n+1) η) v := by
  have keep (g : ι → F →+ F) (hg : ∀ i ∉ S, g i=0) (u : F) :
      ∑ i, g i u = ∑ i : S, g i u := sum_active S _ (by intro i hi; rw [hg i hi]; rfl)
  rw [eval_active S (r :: List.replicate (n+1) e) u (by
    intro w hw; rcases List.mem_cons.mp hw with h|h
    · exact h ▸ hr
    · exact (List.eq_of_mem_replicate h) ▸ he)]
  rw [eval_active S (List.replicate (n+1) η) v (by
    intro w hw; exact (List.eq_of_mem_replicate hw) ▸ hηoff)]
  simp only [List.map_cons,List.map_replicate]
  have rep (k : ℕ) : List.Forall₂
      (fun (e : S → E →+ E) (v : S → F →+ F) => ∀ (i : S) u, A (e i u) = v i (A u))
      (List.replicate k (fun i : S => e i.val)) (List.replicate k (fun i : S => η i.val)) := by
    induction k with
    | zero => exact List.Forall₂.nil
    | succ k ih => exact List.Forall₂.cons (fun i v => commη _ _) ih
  rw [sum_map A _ _ _ (.cons (fun (i : S) t => commρ i.val t) (rep (n+1)))]
  apply Eq.trans _ (Cech.partition_faces (fun i : S => ρ i.val) (fun i : S => η i.val)
    (fun t => (keep ρ hρoff t).symm.trans (unit t)) (fun t => (keep η hηoff t).symm.trans (zero t))
    (n+1) (fun l => v (l.map Subtype.val)))
  apply eval_eq
  intro l hl
  exact (eqn l (by simpa only [List.length_cons,List.length_replicate] using hl)).trans
    (faces_reindex Subtype.val v l)

section Local
variable {X : Type*} [PseudoMetricSpace X] [Inhabited ι]
variable {V : ℕ → X → Type*} [∀ j z, NormedAddCommGroup (V j z)]
variable (x : ι → X) {ε : ℝ} {M : ι → ℝ} {a C : ℕ → ℝ}
variable {H : HolomorphicOps V} {D : ∀ j z, V (j+1) z →+ V j z}

/-- The surviving derivative-cutoff sum on the active part of an actual
cover. The signed lift equations are obtained from the local layer on its
own output balls, even though there need be no such equations on arbitrary
global tuples. -/
theorem partition_layer (n : ℕ) {u : Cochain (ι := ι) V (n+2)} {v : Cochain (ι := ι) V (n+1)}
    (layer : Layer x ε M a C H D (n+1) v u)
    (z : X) (S : Finset ι) {t : ℝ} (active : ∀ i ∈ S, z ∈ ball (x i) t)
    (ht : 2*t ≤ ε) (small : t ≤ a (n+1))
    (r e : ι → V (n+2) z →+ V (n+2) z) (ρ η : ι → V (n+1) z →+ V (n+1) z)
    (commρ : ∀ i w, D (n+1) z (r i w) = ρ i (D (n+1) z w))
    (commη : ∀ i w, D (n+1) z (e i w) = η i (D (n+1) z w))
    (hr : ∀ i ∉ S, r i=0) (he : ∀ i ∉ S, e i=0)
    (hρoff : ∀ i ∉ S, ρ i=0) (hηoff : ∀ i ∉ S, η i=0)
    (unit : ∀ w, ∑ i, ρ i w = w) (zero : ∀ w, ∑ i, η i w = 0) :
    D (n+1) z (Cech.evaluate (r :: List.replicate (n+1) e) (fun l => u l z)) =
      Cech.evaluate (List.replicate (n+1) η) (fun l => v l z) := by
  apply partition_active S _ r e ρ η commρ commη hr he hρoff hηoff unit zero
  intro l hl
  have all_active (i : ι) (hi : i ∈ l.map Subtype.val) : z ∈ ball (x i) t := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact active j.val j.property
  have hn := near_of_common_ball x ε t ht all_active
  have length : (l.map Subtype.val).length = n+2 := by simpa using hl
  have contains : z ∈ ball (center x (l.map Subtype.val)) (a (n+1)) := by
    cases l with
    | nil => simp at hl
    | cons i l =>
      apply ball_subset_ball small
      exact active i.val i.property
  exact ((layer _ length hn).2 z contains).1

end Local

#print axioms partition_layer
section Derivative
open ProjectiveCurvature
variable {s : ℕ}

theorem dbar_hol {f : Z s → ℂ} {z : Z s} (h : DifferentiableAt ℂ f z) (i : Fin s) :
    wirtinger true i f z = 0 := by
  change (2:ℂ)⁻¹ * (fderiv ℝ f z (Pi.single i 1) + Complex.I * fderiv ℝ f z (Pi.single i Complex.I)) = 0
  rw [h.fderiv_restrictScalars ℝ]
  have vector : (Pi.single i Complex.I : Z s) = Complex.I • (Pi.single i 1 : Z s) := by
    funext j
    by_cases e : i=j <;> simp [Pi.single_apply,e]
  simp only [vector,ContinuousLinearMap.coe_restrictScalars',map_smul,smul_eq_mul]
  rw [←mul_assoc,Complex.I_mul_I,neg_one_mul,add_neg_cancel,mul_zero]

private theorem off_support {f : Z s → ℂ} {z : Z s} (h : z ∉ tsupport f) (i : Fin s) :
    wirtinger true i f z = 0 := by
  change (2:ℂ)⁻¹ * (fderiv ℝ f z (Pi.single i 1) + Complex.I * fderiv ℝ f z (Pi.single i Complex.I)) = 0
  simp [fderiv_of_not_mem_tsupport (𝕜 := ℝ) h]

/-- The genuine (0,1) derivative of the bottom glued coefficients.
The primitive need only be differentiable where its cutoff has support. -/
theorem dbar_cutoff_sum (ρ f : ι → Z s → ℂ) (z : Z s) (i : Fin s)
    (hρ : ∀ k, DifferentiableAt ℝ (ρ k) z)
    (hf : ∀ k, z ∈ tsupport (ρ k) → DifferentiableAt ℂ (f k) z) :
    wirtinger true i (fun y => ∑ k, ρ k y * f k y) z =
      ∑ k, wirtinger true i (ρ k) z * f k z := by
  have hzero (k : ι) (hk : z ∉ tsupport (ρ k)) : z ∉ tsupport (fun y => ρ k y*f k y) := by
    rw [not_mem_tsupport_iff_eventuallyEq] at hk ⊢
    filter_upwards [hk] with y hy
    change ρ k y = 0 at hy
    simp [hy]
  have diff (k : ι) : DifferentiableAt ℝ (fun y => ρ k y*f k y) z := by
    by_cases hk : z ∈ tsupport (ρ k)
    · exact (hρ k).mul ((hf k hk).restrictScalars ℝ)
    · exact (HasFDerivAt.of_nmem_tsupport ℝ (hzero k hk)).differentiableAt
  rw [w_sum diff]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : z ∈ tsupport (ρ k)
  · rw [w_prod (hρ k) ((hf k hk).restrictScalars ℝ), dbar_hol (hf k hk),mul_zero,zero_add,mul_comm]
  · rw [off_support (hzero k hk),off_support hk,zero_mul]

/-- First Dolbeault overlap in scalar output coordinates. Values of the
second cochain are only constrained at pairs of active indices. -/
theorem first_overlap {W : Type*} [AddCommGroup W] [Module ℂ W]
    (A : W →ₗ[ℂ] ℂ) (ρ f : ι → Z s → ℂ) (z : Z s) (i : Fin s) (u : ι → ι → W)
    (hρ : ∀ k, DifferentiableAt ℝ (ρ k) z) (unit : ∀ y, ∑ k, ρ k y = 1)
    (hf : ∀ k, z ∈ tsupport (ρ k) → DifferentiableAt ℂ (f k) z)
    (face : ∀ j k, z ∈ tsupport (ρ j) → z ∈ tsupport (ρ k) → A (u j k) = f k z-f j z) :
    A (∑ j, ∑ k, (ρ j z * wirtinger true i (ρ k) z) • u j k) =
      wirtinger true i (fun y => ∑ k, ρ k y * f k y) z := by
  classical
  let η := fun k => wirtinger true i (ρ k) z
  have total : ∑ k, η k = 0 := by
    change ∑ k, wirtinger true i (ρ k) z = 0
    rw [← w_sum hρ,show (fun y => ∑ k, ρ k y) = (fun _ => (1:ℂ)) from funext unit]
    exact dbar_hol (differentiableAt_const _) i
  have per (j k : ι) : (ρ j z * η k)*A (u j k) =
      ρ j z * (η k * f k z) - (ρ j z * f j z) * η k := by
    by_cases hj : z ∈ tsupport (ρ j)
    · by_cases hk : z ∈ tsupport (ρ k)
      · rw [face j k hj hk]; ring
      · simp [η,off_support hk]
    · have zero : ρ j z = 0 := (not_mem_tsupport_iff_eventuallyEq.mp hj).eq_of_nhds
      simp [zero]
  rw [dbar_cutoff_sum ρ f z i hρ hf]
  simp only [map_sum,map_smul,smul_eq_mul]
  change (∑ j, ∑ k, (ρ j z * η k)*A (u j k)) = ∑ k, η k*f k z
  simp only [per,Finset.sum_sub_distrib,←Finset.mul_sum,total,mul_zero,sub_zero]
  rw [←Finset.sum_mul,unit,one_mul]

end Derivative

/-- First overlap for the two actual adjacent local layers on a coordinate
chart. The derivative of the glued bottom coefficient and both occurrences
of the resolution matrix are computed componentwise. -/
theorem first_overlap_of_layers {s : ℕ} (n : ℕ → ℕ) [Inhabited ι]
    (x : ι → ProjectiveCurvature.Z s) {ε t : ℝ} {M : ι → ℝ} {a C : ℕ → ℝ}
    (D : ∀ j, ProjectiveCurvature.Z s → (Fin (n (j+1)) → ℂ) →ₗ[ℂ] (Fin (n j) → ℂ))
    (v : (j : ℕ) → List ι → ProjectiveCurvature.Z s → Fin (n j) → ℂ)
    (h : ∀ j ≤ 1, Layer x ε M a C (differentiableOps (fun j => Fin (n j) → ℂ))
      (fun j y => (D j y).toAddMonoidHom) j (v j) (v (j+1)))
    (ρ : ι → ProjectiveCurvature.Z s → ℂ) (support : ∀ j, tsupport (ρ j) ⊆ ball (x j) t)
    (ht : 2*t ≤ ε) (sm : ∀ j ≤ 1, t ≤ a j)
    (unit : ∀ y, ∑ j, ρ j y = 1) (z : ProjectiveCurvature.Z s)
    (hρ : ∀ j, DifferentiableAt ℝ (ρ j) z) (i : Fin s) (m : Fin (n 1)) :
    D 1 z (∑ j, ∑ k, (ρ j z * ProjectiveCurvature.wirtinger true i (ρ k) z) • v 2 [j,k] z) m =
      ProjectiveCurvature.wirtinger true i (fun y => ∑ j, ρ j y * v 1 [j] y m) z := by
  let A := (LinearMap.proj m : (Fin (n 1) → ℂ) →ₗ[ℂ] ℂ).comp (D 1 z)
  apply first_overlap A ρ (fun k y => v 1 [k] y m) z i (fun j k => v 2 [j,k] z) hρ unit
  · intro k hk
    have here := support k hk
    have hn : Near x ε [k] := near_of_common_ball x ε t ht (by simpa using here)
    have hd := (h 0 (by omega) [k] rfl hn).1
    have openball : z ∈ ball (center x [k]) (a 0) := ball_subset_ball (sm 0 (by omega)) here
    have dv : DifferentiableAt ℂ (v 1 [k]) z := hd.differentiableAt (isOpen_ball.mem_nhds openball)
    exact (differentiableAt_pi.mp dv) m
  · intro j k hj hk
    have hj' := support j hj
    have hk' := support k hk
    have hn : Near x ε [j,k] := near_of_common_ball x ε t ht (by simpa using And.intro hj' hk')
    have openball : z ∈ ball (center x [j,k]) (a 1) := ball_subset_ball (sm 1 (by omega)) hj'
    have eqn := congrFun (((h 1 le_rfl [j,k] rfl hn).2 z openball).1) m
    simpa [A,Cech.faces] using eqn

#print axioms dbar_cutoff_sum
#print axioms first_overlap
#print axioms first_overlap_of_layers
end ADMath.PartitionedCochains
