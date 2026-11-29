import ADMath.ExteriorDolbeault
import ADMath.TerminalClosure

/-! Higher Čech–Dolbeault overlap identities for the local polynomial
resolution, using the actual exterior and Wirtinger operators. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ADMath.GluedDolbeault
open ExteriorDolbeault ProjectiveCurvature ShrinkingCochains
variable {s q t : ℕ} {ι : Type*} [Fintype ι]

def zeroForm : (Fin q → ℂ) →ₗ[ℂ] Form s q where
  toFun v := fun J => if J=∅ then v else 0
  map_add' v w := by ext J m; by_cases h : J=∅ <;> simp [h]
  map_smul' c v := by ext J m; by_cases h : J=∅ <;> simp [h]

def fiber (A : (Fin q → ℂ) →ₗ[ℂ] (Fin t → ℂ)) : Form s q →ₗ[ℂ] Form s t where
  toFun v := fun J => A (v J)
  map_add' v w := by ext J m; exact congrFun (A.map_add (v J) (w J)) m
  map_smul' c v := by ext J m; exact congrFun (A.map_smul c (v J)) m

theorem fiber_zeroForm (A : (Fin q → ℂ) →ₗ[ℂ] (Fin t → ℂ)) (v : Fin q → ℂ) :
    fiber (s := s) A (zeroForm v) = zeroForm (A v) := by
  funext J; by_cases h : J=∅ <;> simp [fiber,zeroForm,h]

theorem fiber_L (A : (Fin q → ℂ) →ₗ[ℂ] (Fin t → ℂ)) (i : Fin s) (v : Form s q) :
    fiber A (L i v) = L i (fiber A v) := by
  funext J
  by_cases h : i∈J
  · change A (fun m => KahlerForm.create i (fun K => v K m) J) = _
    simp only [KahlerForm.create,h,if_true]
    simpa only [L,fiber,LinearMap.coe_mk,AddHom.coe_mk,KahlerForm.create,h,if_true,Pi.smul_apply,smul_eq_mul] using A.map_smul (KahlerForm.sign (J.erase i) i) (v (J.erase i))
  · simp only [fiber,L,LinearMap.coe_mk,AddHom.coe_mk,KahlerForm.create,h,if_false]
    exact A.map_zero

theorem fiber_wedge (A : (Fin q → ℂ) →ₗ[ℂ] (Fin t → ℂ)) (a : Fin s → ℂ) (v : Form s q) :
    fiber A (wedge a v) = wedge a (fiber A v) := by
  simp [wedge_apply,fiber_L]

def rhoOp (ρ : ι → Scalar s) (z : Z s) (i : ι) : Form s q →+ Form s q :=
  (ρ i z • LinearMap.id (R := ℂ) (M := Form s q)).toAddMonoidHom

def etaOp (ρ : ι → Scalar s) (z : Z s) (i : ι) : Form s q →+ Form s q :=
  (wedge (gradient (ρ i) z)).toAddMonoidHom

def tails (ρ : ι → Scalar s) (j : ℕ) (v : List ι → Z s → Fin q → ℂ) (z : Z s) : Form s q :=
  Cech.evaluate (List.replicate j (etaOp ρ z)) (fun l => zeroForm (v l z))

def glued (ρ : ι → Scalar s) (j : ℕ) (v : List ι → Z s → Fin q → ℂ) (z : Z s) : Form s q :=
  Cech.evaluate (rhoOp ρ z :: List.replicate j (etaOp ρ z)) (fun l => zeroForm (v l z))

private theorem gradient_off (g : Scalar s) {z : Z s} (h : z ∉ tsupport g) :
    gradient g z = 0 := by
  funext i
  change (2:ℂ)⁻¹ * (fderiv ℝ g z (Pi.single i 1) + Complex.I*fderiv ℝ g z (Pi.single i Complex.I)) = 0
  simp [fderiv_of_not_mem_tsupport (𝕜 := ℝ) h]

omit [Fintype ι] in
private theorem rho_off (ρ : ι → Scalar s) (i : ι) {z : Z s} (h : z ∉ tsupport (ρ i)) :
    rhoOp (q := q) ρ z i = 0 := by
  have e : ρ i z = 0 := (not_mem_tsupport_iff_eventuallyEq.mp h).eq_of_nhds
  ext v J m; simp [rhoOp,e]

omit [Fintype ι] in
private theorem eta_off (ρ : ι → Scalar s) (i : ι) {z : Z s} (h : z ∉ tsupport (ρ i)) :
    etaOp (q := q) ρ z i = 0 := by
  ext v J m; simp [etaOp,gradient_off _ h,wedge]

private def active (ρ : ι → Scalar s) (z : Z s) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => z ∈ tsupport (ρ i))

private theorem mem_active (ρ : ι → Scalar s) (z : Z s) (i : ι) :
    i ∈ active ρ z ↔ z ∈ tsupport (ρ i) := by
  classical
  simp [active]

private theorem active_nhds (ρ : ι → Scalar s) (z : Z s) :
    ∀ᶠ y in 𝓝 z, ∀ i ∉ active ρ z, y ∉ tsupport (ρ i) := by
  apply eventually_all.mpr
  intro i
  by_cases h : i ∈ active ρ z
  · exact .of_forall fun _ hi => False.elim (hi h)
  · have hy : ∀ᶠ y in 𝓝 z, y ∉ tsupport (ρ i) :=
      (isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds (fun he => h ((mem_active ρ z i).mpr he))
    exact hy.mono fun _ hy _ => hy

theorem on_active {E : Type*} [AddCommGroup E] (S : Finset ι)
    (W : List (ι → E →+ E)) (f : List ι → E) (off : ∀ w ∈ W, ∀ i ∉ S, w i = 0) :
    Cech.evaluate W f = Cech.evaluate (W.map (fun w (i : S) => w i.val))
      (fun l => f (l.map Subtype.val)) := by
  induction W generalizing f with
  | nil => rfl
  | cons w W ih =>
    simp only [List.map_cons,Cech.evaluate]
    have keep (g : ι → E) (hg : ∀ i ∉ S, g i = 0) : ∑ i, g i = ∑ i : S, g i := by
      rw [← Finset.sum_subtype S (fun _ => Iff.rfl)]
      exact (Finset.sum_subset (Finset.subset_univ S) (fun i _ hn => hg i hn)).symm
    rw [keep _ (by intro i hi; rw [off w (by simp) i hi]; rfl)]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (w i.val) (ih (fun l => f (i.val::l)) (fun e he => off e (by simp [he])))

private theorem tails_on (ρ : ι → Scalar s) (S : Finset ι) (j : ℕ) (v : List ι → Z s → Fin q → ℂ)
    (y : Z s) (hy : ∀ i ∉ S, y ∉ tsupport (ρ i)) :
    tails ρ j v y = tails (fun i : S => ρ i) j (fun l => v (l.map Subtype.val)) y := by
  unfold tails
  rw [on_active S _ _ (by intro e he i hi; rw [List.eq_of_mem_replicate he]; exact eta_off ρ i (hy i hi))]
  simp only [List.map_replicate]; rfl

private theorem glued_on (ρ : ι → Scalar s) (S : Finset ι) (j : ℕ) (v : List ι → Z s → Fin q → ℂ)
    (y : Z s) (hy : ∀ i ∉ S, y ∉ tsupport (ρ i)) :
    glued ρ j v y = glued (fun i : S => ρ i) j (fun l => v (l.map Subtype.val)) y := by
  unfold glued
  rw [on_active S _ _ (by
    intro e he i hi
    rcases List.mem_cons.mp he with hh|hh
    · rw [hh]; exact rho_off ρ i (hy i hi)
    · rw [List.eq_of_mem_replicate hh]; exact eta_off ρ i (hy i hi))]
  simp only [List.map_cons,List.map_replicate]; rfl

private theorem dzero (v : Z s → Fin q → ℂ) {z : Z s} (hv : DifferentiableAt ℂ v z) :
    Diff (fun y => zeroForm (v y)) z ∧ dbar (fun y => zeroForm (v y)) z = 0 := by
  constructor
  · intro J m
    by_cases h : J=∅
    · simpa [zeroForm,h] using ((differentiableAt_pi.mp hv) m).restrictScalars ℝ
    · simp [zeroForm,h]
  · apply Finset.sum_eq_zero
    intro i _
    have eq : componentD i (fun y => zeroForm (v y)) z = 0 := by
      ext J m
      by_cases h : J=∅
      · simpa [zeroForm,componentD,h] using PartitionedCochains.dbar_hol ((differentiableAt_pi.mp hv) m) i
      · simpa [zeroForm,componentD,h] using
          (PartitionedCochains.dbar_hol (differentiableAt_const (0:ℂ)) i (z := z))
    rw [eq,map_zero]

private theorem tails_closed (ρ : ι → Scalar s) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (j : ℕ)
    (v : List ι → Z s → Fin q → ℂ) {z : Z s}
    (hv : ∀ l, l.length=j → DifferentiableAt ℂ (v l) z) :
    Diff (tails ρ j v) z ∧ dbar (tails ρ j v) z = 0 := by
  induction j generalizing v with
  | zero => exact dzero _ (hv [] rfl)
  | succ j ih =>
    have h (k : ι) := ih (fun l => v (k::l)) (fun l hl => hv (k::l) (by simp [hl]))
    let f (k : ι) := tails ρ j (fun l => v (k::l))
    have eq : tails ρ (j+1) v = fun y => ∑ k, wedge (gradient (ρ k) y) (f k y) := by
      funext y; simp [tails,List.replicate_succ,Cech.evaluate,etaOp,f]
    rw [eq]
    have df k := diff_wedge_gradient (ρ k) (hρ k) (h k).1
    refine ⟨diff_sum _ df,?_⟩
    rw [dbar_sum _ df]
    apply Finset.sum_eq_zero
    intro k _
    rw [dbar_wedge_gradient _ (hρ k) (h k).1,show dbar (f k) z = 0 from (h k).2,map_zero,neg_zero]

private theorem dbar_glued_all (ρ : ι → Scalar s) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (j : ℕ)
    (v : List ι → Z s → Fin q → ℂ) {z : Z s}
    (hv : ∀ l, l.length=j+1 → DifferentiableAt ℂ (v l) z) :
    dbar (glued ρ j v) z = tails ρ (j+1) v z := by
  let f (k : ι) := tails ρ j (fun l => v (k::l))
  have h k := tails_closed ρ hρ j (fun l => v (k::l)) (fun l hl => hv (k::l) (by simp [hl]))
  have df k : Diff (fun y => ρ k y • f k y) z :=
    diff_scale ((hρ k).differentiable (by simp) z) (h k).1
  change dbar (fun y => ∑ k, ρ k y • f k y) z = _
  rw [dbar_sum _ df]
  simp only [tails,List.replicate_succ,Cech.evaluate]
  apply Finset.sum_congr rfl
  intro k _
  rw [dbar_scale _ _ ((hρ k).differentiable (by simp) z) (h k).1,
    show dbar (f k) z = 0 from (h k).2,smul_zero,add_zero]
  rfl

theorem dbar_glued (ρ : ι → Scalar s) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (j : ℕ)
    (v : List ι → Z s → Fin q → ℂ) {z : Z s}
    (hv : ∀ l, l.length=j+1 → (∀ i∈l, z∈tsupport (ρ i)) → DifferentiableAt ℂ (v l) z) :
    dbar (glued ρ j v) z = tails ρ (j+1) v z := by
  let S := active ρ z
  let w := fun l : List S => v (l.map Subtype.val)
  let r := fun i : S => ρ i.val
  have he : glued ρ j v =ᶠ[𝓝 z] glued r j w :=
    (active_nhds ρ z).mono (fun y hy => glued_on ρ S j v y hy)
  have eq : dbar (glued ρ j v) z = dbar (glued r j w) z := by
    unfold dbar
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ext J m
    have ec := he.fun_comp (fun f : Form s q => f J m)
    change (2:ℂ)⁻¹ * (fderiv ℝ _ z _ + Complex.I * fderiv ℝ _ z _) = _
    change (fun y => glued ρ j v y J m) =ᶠ[𝓝 z] (fun y => glued r j w y J m) at ec
    rw [ec.fderiv_eq]
    rfl
  rw [eq,dbar_glued_all r (fun i => hρ i.val) j w]
  · exact (tails_on ρ S (j+1) v z (fun i hi hz => hi ((mem_active ρ z i).mpr hz))).symm
  · intro l hl
    apply hv (l.map Subtype.val) (by simpa using hl)
    intro i hi
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    exact (mem_active ρ z k.val).mp k.property


omit [Fintype ι] in
private theorem faces_map {E F : Type*} [AddCommGroup E] [AddCommGroup F] (A : E →+ F)
    (f : List ι → E) (l : List ι) :
    A (Cech.faces f l) = Cech.faces (fun k => A (f k)) l := by
  induction l generalizing f with
  | nil => exact map_zero _
  | cons i l ih => simp only [Cech.faces,map_sub,ih]

private theorem total_rho (ρ : ι → Scalar s) (z : Z s) (hρ : ∑ i, ρ i z = 1) (v : Form s q) :
    ∑ i, rhoOp ρ z i v = v := by
  change ∑ i, ρ i z • v = v
  rw [←Finset.sum_smul,hρ,one_smul]

private theorem total_eta (ρ : ι → Scalar s) (z : Z s)
    (hρ : ∀ i, DifferentiableAt ℝ (ρ i) z) (unit : (fun y => ∑ i, ρ i y) =ᶠ[𝓝 z] (fun _ => 1)) (v : Form s q) :
    ∑ i, etaOp ρ z i v = 0 := by
  have h (j : Fin s) : ∑ i, gradient (ρ i) z j = 0 := by
    change ∑ i, wirtinger true j (ρ i) z = _
    rw [←w_sum hρ,wirtinger_congr unit]
    exact PartitionedCochains.dbar_hol (differentiableAt_const 1) j
  simp only [etaOp,LinearMap.toAddMonoidHom_coe,wedge_apply]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_smul,h,zero_smul,Finset.sum_const_zero]

omit [Fintype ι] in
private theorem image_face (A : (Fin q → ℂ) →ₗ[ℂ] (Fin t → ℂ)) (v : List ι → Fin t → ℂ)
    (l : List ι) (u : Fin q → ℂ) (hu : A u = Cech.faces v l) :
    fiber A (zeroForm (s := s) u) = Cech.faces (fun l => zeroForm (v l)) l := by
  rw [fiber_zeroForm,hu]; exact faces_map zeroForm.toAddMonoidHom _ _

/-- Horizontal image of the next glued form equals the actual Dolbeault
derivative of the preceding glued form. Holomorphy and the face equations
are required only for active tuples at the point. -/
theorem overlap (ρ : ι → Scalar s) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i))
    (j : ℕ) (u : List ι → Z s → Fin q → ℂ) (v : List ι → Z s → Fin t → ℂ) (z : Z s)
    (A : (Fin q → ℂ) →ₗ[ℂ] (Fin t → ℂ))
    (unit : (fun y => ∑ i, ρ i y) =ᶠ[𝓝 z] (fun _ => 1))
    (hv : ∀ l, l.length=j+1 → (∀ i∈l, z∈tsupport (ρ i)) → DifferentiableAt ℂ (v l) z)
    (hu : ∀ l, l.length=j+2 → (∀ i∈l, z∈tsupport (ρ i)) → A (u l z) = Cech.faces (fun k => v k z) l) :
    fiber A (glued ρ (j+1) u z) = dbar (glued ρ j v) z := by
  rw [dbar_glued ρ hρ j v hv]
  apply PartitionedCochains.partition_active (active ρ z) (fiber A).toAddMonoidHom
    (rhoOp ρ z) (etaOp ρ z) (rhoOp ρ z) (etaOp ρ z) (fun i v => (fiber A).map_smul (ρ i z) v)
    (fun i v => fiber_wedge A _ v)
    (fun i h => rho_off ρ i (fun hm => h ((mem_active ρ z i).mpr hm)))
    (fun i h => eta_off ρ i (fun hm => h ((mem_active ρ z i).mpr hm)))
    (fun i h => rho_off ρ i (fun hm => h ((mem_active ρ z i).mpr hm)))
    (fun i h => eta_off ρ i (fun hm => h ((mem_active ρ z i).mpr hm)))
    (total_rho ρ z unit.eq_of_nhds) (total_eta ρ z (fun i => (hρ i).differentiable (by simp) z) unit)
    j (fun l => zeroForm (u l z)) (fun l => zeroForm (v l z))
  intro l hl
  apply image_face A _ _ _ (hu _ (by simpa using hl) ?_)
  intro i hi
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
  exact (mem_active ρ z k.val).mp k.property


theorem eval_congr {E : Type*} [AddCommGroup E] (W : List (ι → E →+ E)) (f g : List ι → E)
    (he : ∀ l, l.length = W.length → f l = g l) : Cech.evaluate W f = Cech.evaluate W g := by
  induction W generalizing f g with
  | nil => exact he [] rfl
  | cons w W ih =>
    simp only [Cech.evaluate]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (ih _ _ (fun l hl => he (i::l) (by simp [hl])))

omit [Fintype ι] in
private theorem faces_reindex {κ E : Type*} [AddCommGroup E] (e : κ → ι)
    (v : List ι → E) (l : List κ) :
    Cech.faces v (l.map e) = Cech.faces (fun t => v (t.map e)) l := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,Cech.faces,ih]

private theorem map_tails (ρ : ι → Scalar s) (A : (Fin q → ℂ) →ₗ[ℂ] (Fin t → ℂ)) (j : ℕ)
    (v : List ι → Z s → Fin q → ℂ) (z : Z s) :
    fiber A (tails ρ j v z) = tails ρ j (fun l y => A (v l y)) z := by
  induction j generalizing v with
  | zero => exact fiber_zeroForm A _
  | succ j ih =>
    simp only [tails,List.replicate_succ,Cech.evaluate,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact (fiber_wedge A _ _).trans (congrArg _ (ih (fun l => v (i::l))))

private theorem at_active_unit (ρ : ι → Scalar s) {z : Z s}
    (unit : (fun y => ∑ i, ρ i y) =ᶠ[𝓝 z] (fun _ => 1)) :
    (fun y => ∑ i : active ρ z, ρ i.val y) =ᶠ[𝓝 z] (fun _ => 1) := by
  filter_upwards [unit,active_nhds ρ z] with y hy ht
  rw [←Finset.sum_subtype (active ρ z) (fun _ => Iff.rfl) (fun i => ρ i y)]
  refine (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)).trans hy
  exact (not_mem_tsupport_iff_eventuallyEq.mp (ht i hi)).eq_of_nhds

/-- The horizontal matrix annihilates the all-derivative sum at the terminal
stage. Every face cancels after summing over its omitted cutoff. This argument
also covers a resolution of length zero. -/
theorem tails_cycle (ρ : ι → Scalar s) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (j : ℕ)
    (u : List ι → Z s → Fin q → ℂ) (v : List ι → Z s → Fin t → ℂ) (z : Z s)
    (A : (Fin q → ℂ) →ₗ[ℂ] (Fin t → ℂ)) (unit : (fun y => ∑ i, ρ i y) =ᶠ[𝓝 z] (fun _ => 1))
    (hu : ∀ l, l.length=j+1 → (∀ i∈l, z∈tsupport (ρ i)) → A (u l z) = Cech.faces (fun k => v k z) l) :
    fiber A (tails ρ (j+1) u z) = 0 := by
  let S := active ρ z
  let r := fun i : S => ρ i.val
  let w := fun l : List S => u (l.map Subtype.val)
  let b := fun l : List S => zeroForm (s := s) (v (l.map Subtype.val) z)
  rw [tails_on ρ S (j+1) u z (fun i hi hz => hi ((mem_active ρ z i).mpr hz)),map_tails]
  refine Eq.trans ?_ (Cech.derivative_weights_faces (etaOp (q := t) r z)
    (total_eta r z (fun i => (hρ i.val).differentiable (by simp) z) (at_active_unit ρ unit)) (j+1) b)
  apply eval_congr
  intro l hl
  have eq := hu (l.map Subtype.val) (by simpa using hl) (by
    intro i hi
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    exact (mem_active ρ z k.val).mp k.property)
  change zeroForm (A (u (l.map Subtype.val) z)) = Cech.faces b l
  rw [eq]
  exact (faces_map zeroForm.toAddMonoidHom _ _).trans (faces_reindex Subtype.val _ _)

theorem continuousAt_tails (ρ : ι → Scalar s) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (j : ℕ)
    (v : List ι → Z s → Fin q → ℂ) {z : Z s}
    (hv : ∀ l, l.length=j → (∀ i∈l, z∈tsupport (ρ i)) → DifferentiableAt ℂ (v l) z) :
    ContinuousAt (tails ρ j v) z := by
  let S := active ρ z
  let w := fun l : List S => v (l.map Subtype.val)
  let r := fun i : S => ρ i.val
  have he : tails ρ j v =ᶠ[𝓝 z] tails r j w :=
    (active_nhds ρ z).mono (fun y hy => tails_on ρ S j v y hy)
  have df := (tails_closed r (fun i => hρ i.val) j w (z := z) (by
    intro l hl
    apply hv (l.map Subtype.val) (by simpa using hl)
    intro i hi
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    exact (mem_active ρ z k.val).mp k.property)).1
  apply ContinuousAt.congr _ he.symm
  exact continuousAt_pi.mpr (fun J => continuousAt_pi.mpr (fun m => (df J m).continuousAt))

/-- Closedness of the highest geometric cochain follows on an open chart
from polynomial injectivity of its last resolution matrix, even where
that matrix drops rank pointwise. -/
theorem terminal_matrix (ρ : ι → Scalar s) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (j : ℕ)
    (u : List ι → Z s → Fin q → ℂ) (v : List ι → Z s → Fin t → ℂ)
    (A : Z s → (Fin q → ℂ) →ₗ[ℂ] (Fin t → ℂ)) (U : Set (Z s)) (hU : IsOpen U)
    (B : Fin q → ResolutionStep.Rows s t) (injective : Function.Injective (ResolutionStep.act B))
    (matrix : ∀ z∈U, ∀ a m, A z a m = ∑ k, MvPolynomial.eval z (B k m)*a k)
    (unit : ∀ z∈U, (fun y => ∑ i, ρ i y) =ᶠ[𝓝 z] (fun _ => 1))
    (hu : ∀ z∈U, ∀ l, l.length=j+1 → (∀ i∈l, z∈tsupport (ρ i)) →
      DifferentiableAt ℂ (u l) z ∧ A z (u l z) = Cech.faces (fun k => v k z) l) :
    ∀ z∈U, dbar (glued ρ j u) z = 0 := by
  let f := tails ρ (j+1) u
  have fc (z) (hz : z∈U) : ContinuousAt f z :=
    continuousAt_tails ρ hρ (j+1) u (fun l hl h => (hu z hz l hl h).1)
  have zero (z) (hz : z∈U) : fiber (A z) (f z) = 0 :=
    tails_cycle ρ hρ j u v z (A z) (unit z hz) (fun l hl h => (hu z hz l hl h).2)
  intro z hz
  rw [dbar_glued ρ hρ j u (fun l hl h => (hu z hz l hl h).1)]
  funext J
  let g := fun y : U => f y.val J
  have cont : Continuous g := continuous_iff_continuousAt.mpr (fun y =>
    ((continuousAt_pi.mp (fc y.val y.property)) J).comp continuousAt_subtype_val)
  have allzero : g = 0 := TerminalClosure.continuous_sections B injective hU cont continuous_const
    (by intro y i
        have e := congrFun (congrFun (zero y.val y.property) J) i
        change A y.val (f y.val J) i = 0 at e
        rw [matrix y.val y.property _ _] at e
        simpa [g] using e)
  exact congrFun allzero ⟨z,hz⟩

def Pure (j : ℕ) (f : Form s q) : Prop := ∀ J, J.card≠j → f J=0

private theorem wedge_pure {j : ℕ} (a : Fin s → ℂ) (f : Form s q) (h : Pure j f) :
    Pure (j+1) (wedge a f) := by
  intro J hn
  funext m
  rw [wedge_apply,Finset.sum_apply,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i∈J
  · have ne : (J.erase i).card ≠ j := fun he => hn ((Finset.card_erase_add_one hi).symm.trans (by rw [he]))
    simp [L,KahlerForm.create,hi,h _ ne]
  · simp [L,KahlerForm.create,hi]

theorem tails_pure (ρ : ι → Scalar s) (j : ℕ) (v : List ι → Z s → Fin q → ℂ) (z : Z s) :
    Pure j (tails ρ j v z) := by
  induction j generalizing v with
  | zero =>
    intro J h; have ne : J≠∅ := fun he => h (by simp [he])
    simp [tails,Cech.evaluate,zeroForm,ne]
  | succ j ih =>
    intro J h
    change (∑ k, wedge (gradient (ρ k) z) (tails ρ j (fun t => v (k::t)) z)) J = _
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun k _ => wedge_pure _ _ (ih _) J h

/-- The alternative terminal case, form degree equal to projective dimension. -/
theorem terminal_dimension (ρ : ι → Scalar s) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i))
    (v : List ι → Z s → Fin q → ℂ) {z : Z s}
    (hv : ∀ l, l.length=s+1 → (∀ i∈l, z∈tsupport (ρ i)) → DifferentiableAt ℂ (v l) z) :
    dbar (glued ρ s v) z = 0 := by
  rw [dbar_glued ρ hρ s v hv]
  funext J
  apply tails_pure ρ (s+1) v z J
  have bd : J.card ≤ s := by simpa using J.card_le_univ
  omega

#print axioms terminal_matrix
#print axioms terminal_dimension


private def SmoothHere (f : Field s q) (z : Z s) : Prop := ∀ J m, ContDiffAt ℝ ∞ (fun y => f y J m) z

private theorem smooth_wedge (g : Scalar s) (hg : ContDiff ℝ ∞ g) {f : Field s q} {z : Z s}
    (hf : SmoothHere f z) : SmoothHere (fun y => wedge (gradient g y) (f y)) z := by
  intro J m
  simp only [wedge_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply ContDiffAt.sum
  intro i _
  apply (w_smooth hg true i).contDiffAt.mul
  by_cases hi : i∈J
  · simpa [L,KahlerForm.create,hi] using (contDiffAt_const (c := KahlerForm.sign (J.erase i) i)).mul (hf _ m)
  · simpa [L,KahlerForm.create,hi] using (contDiffAt_const (𝕜 := ℝ) (n := ∞) (c := (0 : ℂ)) (x := z))

private theorem tails_smooth_all (ρ : ι → Scalar s) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (j : ℕ)
    (v : List ι → Z s → Fin q → ℂ) {z : Z s} (hv : ∀ l, l.length=j → ContDiffAt ℝ ∞ (v l) z) :
    SmoothHere (tails ρ j v) z := by
  induction j generalizing v with
  | zero =>
    intro J m
    change ContDiffAt ℝ ∞ (fun y => zeroForm (v [] y) J m) z
    by_cases h : J=∅
    · simpa [zeroForm,h] using (contDiffAt_pi.mp (hv [] rfl) m)
    · simpa [zeroForm,h] using (contDiffAt_const (𝕜 := ℝ) (n := ∞) (c := (0 : ℂ)) (x := z))
  | succ j ih =>
    intro J m
    change ContDiffAt ℝ ∞ (fun y => (∑ k, wedge (gradient (ρ k) y) (tails ρ j (fun l => v (k::l)) y)) J m) z
    simp only [Finset.sum_apply]
    exact ContDiffAt.sum (fun i _ => smooth_wedge (ρ i) (hρ i) (ih _ (fun l hl => hv (i::l) (by simp [hl]))) J m)

/-- The cutoff expression extends smoothly across every inactive cochain
domain. Only germwise smoothness at active tuples enters this assertion. -/
theorem smooth_glued (ρ : ι → Scalar s) (hρ : ∀ i, ContDiff ℝ ∞ (ρ i)) (j : ℕ)
    (v : List ι → Z s → Fin q → ℂ) {z : Z s}
    (hv : ∀ l, l.length=j+1 → (∀ i∈l, z∈tsupport (ρ i)) → ContDiffAt ℝ ∞ (v l) z)
    (J : KahlerForm.Face s) (m : Fin q) : ContDiffAt ℝ ∞ (fun y => glued ρ j v y J m) z := by
  let S := active ρ z
  let w := fun l : List S => v (l.map Subtype.val)
  let r := fun i : S => ρ i.val
  have he : glued ρ j v =ᶠ[𝓝 z] glued r j w :=
    (active_nhds ρ z).mono (fun y hy => glued_on ρ S j v y hy)
  have hd (l : List S) (h : l.length=j+1) : ContDiffAt ℝ ∞ (w l) z := by
    apply hv _ (by simpa using h)
    intro i hi
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    exact (mem_active ρ z k.val).mp k.property
  have localSmooth : SmoothHere (glued r j w) z := by
    intro K m
    change ContDiffAt ℝ ∞ (fun y => (∑ i : S, r i y • tails r j (fun l => w (i::l)) y) K m) z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact ContDiffAt.sum (fun i _ => (hρ i.val).contDiffAt.mul
      (tails_smooth_all r (fun i => hρ i.val) j _ (fun l hl => hd (i::l) (by simp [hl])) K m))
  exact (localSmooth J m).congr_of_eventuallyEq (he.fun_comp (fun a : Form s q => a J m))

#print axioms smooth_glued
section Layers
variable [Inhabited ι] (n : ℕ → ℕ) (x : ι → Z s) {ε b : ℝ} {M : ι → ℝ} {a C : ℕ → ℝ}
variable (D : ∀ j, Z s → (Fin (n (j+1)) → ℂ) →ₗ[ℂ] (Fin (n j) → ℂ))
variable (v : (j : ℕ) → List ι → Z s → Fin (n j) → ℂ)
variable (ρ : ι → Scalar s) {z : Z s} (support : ∀ i, z ∈ tsupport (ρ i) → z ∈ ball (x i) b) (hb : 2*b ≤ ε)
include support hb

omit [Fintype ι] in
private theorem layer_at {j : ℕ}
    (layer : Layer x ε M a C (differentiableOps (fun j => Fin (n j) → ℂ))
      (fun j z => (D j z).toAddMonoidHom) j (v j) (v (j+1))) (small : b ≤ a j)
    {l : List ι} (hl : l.length=j+1) (h : ∀ i∈l, z ∈ tsupport (ρ i)) :
    DifferentiableAt ℂ (v (j+1) l) z ∧ D j z (v (j+1) l z) = Cech.faces (fun k => v j k z) l := by
  have inside (i : ι) (hi : i∈l) := support i (h i hi)
  have near := near_of_common_ball x ε b hb inside
  have head : l.headD default ∈ l := by cases l with
                                        | nil => simp at hl
                                        | cons k l => simp
  have here := ball_subset_ball small (inside _ head)
  have data := layer l hl near
  exact ⟨data.1.differentiableAt (isOpen_ball.mem_nhds here), (data.2 z here).1⟩

/-- Every adjacent pair of actual shrinking-ball holomorphic cochain
layers satisfies the geometric overlap equation in every degree. -/
theorem overlap_of_layers (hρ : ∀ i, ContDiff ℝ ∞ (ρ i))
    (unit : (fun y => ∑ i, ρ i y) =ᶠ[𝓝 z] (fun _ => 1))
    (j : ℕ) (layers : ∀ k ≤ j+1, Layer x ε M a C (differentiableOps (fun j => Fin (n j) → ℂ))
      (fun j z => (D j z).toAddMonoidHom) k (v k) (v (k+1)))
    (small : ∀ k ≤ j+1, b ≤ a k) :
    fiber (D (j+1) z) (glued ρ (j+1) (v (j+2)) z) = dbar (glued ρ j (v (j+1))) z := by
  apply overlap ρ hρ j _ _ z _ unit
  · exact fun l hl h => (layer_at n x D v ρ support hb (layers j (by omega)) (small j (by omega)) hl h).1
  · exact fun l hl h => (layer_at n x D v ρ support hb (layers (j+1) le_rfl) (small (j+1) le_rfl) hl h).2

/-- The bottom finite cutoff sum has the prescribed augmentation. -/
theorem augmentation_of_layer (unit : ∑ i, ρ i z = 1)
    (layer : Layer x ε M a C (differentiableOps (fun j => Fin (n j) → ℂ))
      (fun j z => (D j z).toAddMonoidHom) 0 (v 0) (v 1)) (small : b ≤ a 0) :
    fiber (D 0 z) (glued ρ 0 (v 1) z) = zeroForm (v 0 [] z) := by
  change fiber (D 0 z) (∑ i : ι, ρ i z • zeroForm (v 1 [i] z)) = _
  rw [map_sum]
  have e (i : ι) : fiber (s := s) (D 0 z) (ρ i z • zeroForm (v 1 [i] z)) = ρ i z • zeroForm (v 0 [] z) := by
    by_cases hi : z∈tsupport (ρ i)
    · have eqn := (layer_at n x D v ρ support hb layer small (l := [i]) rfl (by simpa using hi)).2
      simp only [Cech.faces,sub_zero] at eqn
      rw [map_smul,fiber_zeroForm,eqn]
    · have zero : ρ i z=0 := (not_mem_tsupport_iff_eventuallyEq.mp hi).eq_of_nhds
      simp [zero]
  simp only [e,←Finset.sum_smul,unit,one_smul]

end Layers

#print axioms dbar_glued
#print axioms overlap_of_layers
#print axioms augmentation_of_layer
end ADMath.GluedDolbeault
