import ADMath.Cech
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Construction of Čech primitives on shrinking balls. The holomorphic
section operations below allow varying fibers and local trivializations.
All tuples are retained, including repeated indices; the signed boundary
squares to zero on this full ordered complex. -/
noncomputable section
open Set Metric
namespace ADMath.ShrinkingCochains

variable {ι X : Type*}

def Face (k l : List ι) : Prop := k.Sublist l ∧ k.length + 1 = l.length

private theorem tail_face (i : ι) (l : List ι) : Face l (i::l) :=
  ⟨(List.Sublist.refl l).cons i,rfl⟩

private theorem cons_face (i : ι) {k l : List ι} (h : Face k l) : Face (i::k) (i::l) :=
  ⟨h.1.cons₂ i,by simpa only [List.length_cons,Nat.succ_inj] using h.2⟩

private theorem faces_map {E F : Type*} [AddCommGroup E] [AddCommGroup F] (A : E →+ F)
    (f : List ι → E) (l : List ι) : A (Cech.faces f l) = Cech.faces (fun t => A (f t)) l := by
  induction l generalizing f with
  | nil => exact map_zero A
  | cons i l ih => simp only [Cech.faces,map_sub,ih]

private theorem faces_congr {E : Type*} [AddCommGroup E] {f g : List ι → E} (l : List ι)
    (h : ∀ t, Face t l → f t = g t) : Cech.faces f l = Cech.faces g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    simp only [Cech.faces,h l (tail_face i l)]
    exact congrArg (_ - ·) (ih (fun t ht => h (i::t) (cons_face i ht)))

private theorem faces_property {E : Type*} [AddCommGroup E] (P : E → Prop) (zero : P 0)
    (sub : ∀ x y, P x → P y → P (x-y)) (f : List ι → E) (l : List ι)
    (h : ∀ t, Face t l → P (f t)) : P (Cech.faces f l) := by
  induction l generalizing f with
  | nil => exact zero
  | cons i l ih =>
    exact sub _ _ (h l (tail_face i l))
      (ih (fun t => f (i::t)) (fun t ht => h _ (cons_face i ht)))

private theorem faces_bound {E : Type*} [NormedAddCommGroup E] (f : List ι → E) (l : List ι)
    (b : ℝ) (h : ∀ t, Face t l → ‖f t‖ ≤ b) : ‖Cech.faces f l‖ ≤ l.length * b := by
  induction l generalizing f with
  | nil => simp [Cech.faces]
  | cons i l ih =>
    apply (norm_sub_le _ _).trans
    have h₂ := ih (fun t => f (i::t)) (fun t ht => h _ (cons_face i ht))
    have h₁ := h l (tail_face i l)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

def maximum (M : ι → ℝ) : List ι → ℝ
  | [] => 0
  | a::l => max (M a) (maximum M l)

private theorem maximum_nonneg (M : ι → ℝ) (l : List ι) : 0 ≤ maximum M l := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ih.trans (le_max_right ..)

private theorem maximum_mono (M : ι → ℝ) {l t : List ι} (h : l.Sublist t) :
    maximum M l ≤ maximum M t := by
  induction h with
  | slnil => rfl
  | cons _ _ ih => exact ih.trans (le_max_right ..)
  | cons₂ _ _ ih => exact max_le_max_left _ ih

variable [PseudoMetricSpace X] [Inhabited ι]
def center (x : ι → X) (l : List ι) := x (l.headD default)

def Near (x : ι → X) (ε : ℝ) (l : List ι) := ∀ a ∈ l, ∀ b ∈ l, dist (x a) (x b) ≤ ε

omit [Inhabited ι] in
private theorem near_sub {x : ι → X} {ε : ℝ} {k l : List ι} (h : Near x ε l)
    (sub : k.Sublist l) : Near x ε k := fun a ha b hb => h a (sub.subset ha) b (sub.subset hb)

private theorem head_mem {l : List ι} (h : 0 < l.length) : l.headD default ∈ l := by
  cases l with
  | nil => simp at h
  | cons a l => simp

private theorem nested_balls {x : ι → X} {ε b a : ℝ} {l t : List ι} (h : Near x ε l)
    (sub : t.Sublist l) (ht : 0 < t.length) (step : b+ε ≤ a) :
    ball (center x l) b ⊆ ball (center x t) a := by
  intro z hz
  have pos := lt_of_lt_of_le ht sub.length_le
  apply (dist_triangle z (center x l) (center x t)).trans_lt
  exact (add_lt_add_of_lt_of_le hz (h _ (head_mem pos) _ (sub.subset (head_mem ht)))).trans_le step

variable (E : ℕ → X → Type*) [∀ j z, NormedAddCommGroup (E j z)]

abbrev Section (j : ℕ) := (z : X) → E j z
abbrev Cochain (j : ℕ) := List ι → Section E j

/-- Locality and additivity of the holomorphic sections.  Pointwise
differentiable functions in coordinates have precisely these properties. -/
structure HolomorphicOps where
  hol : ∀ j, Set X → Section E j → Prop
  mono : ∀ j {U V} {f}, U ⊆ V → hol j V f → hol j U f
  zero : ∀ j U, hol j U 0
  sub : ∀ j U f g, hol j U f → hol j U g → hol j U (f-g)

variable {E}
def nextBound (C : ℕ → ℝ) : ℕ → ℝ
  | 0 => C 0
  | j+1 => C (j+1)*((j+2)*nextBound C j)

private theorem bound_nonneg {C : ℕ → ℝ} (hC : ∀ j, 0 ≤ C j) (j : ℕ) :
    0 ≤ nextBound C j := by
  induction j with
  | zero => exact hC 0
  | succ j ih => exact mul_nonneg (hC _) (mul_nonneg (by positivity) ih)

variable (x : ι → X) (ε : ℝ) (M : ι → ℝ) (a b C : ℕ → ℝ)
variable (H : HolomorphicOps E) (D : ∀ j z, E (j+1) z →+ E j z)

def Layer (j : ℕ) (v : Cochain (ι := ι) E j) (u : Cochain (ι := ι) E (j+1)) : Prop :=
  ∀ l : List ι, l.length = j+1 → Near x ε l →
    H.hol (j+1) (ball (center x l) (a j)) (u l) ∧
      ∀ z ∈ ball (center x l) (a j),
        D j z (u l z) = Cech.faces (fun t => v t z) l ∧
        ‖u l z‖ ≤ nextBound C j * maximum M l

/-- Division on one input ball is only asked to solve cycles in positive
resolution degree. -/
def DivideCycles (j : ℕ) : Prop :=
  ∀ (i : ι) (g : Section E (j+1)) (L : ℝ), 0 ≤ L →
    H.hol (j+1) (ball (x i) (b (j+1))) g →
    (∀ z ∈ ball (x i) (b (j+1)), ‖g z‖ ≤ L ∧ D j z (g z) = 0) →
    ∃ u : Section E (j+2), H.hol (j+2) (ball (x i) (a (j+1))) u ∧
      ∀ z ∈ ball (x i) (a (j+1)), D (j+1) z (u z) = g z ∧ ‖u z‖ ≤ C (j+1)*L

theorem lift_faces {j : ℕ} {v : Cochain (ι := ι) E j} {u : Cochain (ι := ι) E (j+1)}
    (prev : Layer x ε M a C H D j v u) (step : b (j+1)+ε ≤ a j)
    (hC : ∀ n, 0 ≤ C n) (solve : DivideCycles x a b C H D j) :
    ∃ w : Cochain (ι := ι) E (j+2), Layer x ε M a C H D (j+1) u w := by
  classical
  have each (l : List ι) (hl : l.length = j+2) (hn : Near x ε l) :
      ∃ w : Section E (j+2), H.hol (j+2) (ball (center x l) (a (j+1))) w ∧
        ∀ z ∈ ball (center x l) (a (j+1)),
          D (j+1) z (w z) = Cech.faces (fun t => u t z) l ∧
          ‖w z‖ ≤ nextBound C (j+1)*maximum M l := by
    let U := ball (center x l) (b (j+1))
    have len {t : List ι} (h : Face t l) : t.length = j+1 := by have := h.2; omega
    have incl {t : List ι} (h : Face t l) : U ⊆ ball (center x t) (a j) :=
      nested_balls hn h.1 (by rw [len h]; omega) step
    have face {t : List ι} (h : Face t l) := prev t (len h) (near_sub hn h.1)
    let g : Section E (j+1) := Cech.faces u l
    have evalG (z : X) : g z = Cech.faces (fun t => u t z) l :=
      faces_map (Pi.evalAddMonoidHom _ z) u l
    have hol : H.hol (j+1) U g := faces_property _ (H.zero _ _) (H.sub _ _) u l
      (fun t ht => H.mono _ (incl ht) (face ht).1)
    let L := (j+2:ℝ)*(nextBound C j*maximum M l)
    have L0 : 0 ≤ L := mul_nonneg (by positivity) (mul_nonneg (bound_nonneg hC _) (maximum_nonneg ..))
    have compat (z : X) (hz : z ∈ U) : ‖g z‖ ≤ L ∧ D j z (g z) = 0 := by
      rw [evalG]
      constructor
      · have bd := faces_bound (fun t => u t z) l (nextBound C j*maximum M l) (fun t ht =>
          ((face ht).2 z (incl ht hz)).2.trans (mul_le_mul_of_nonneg_left
            (maximum_mono M ht.1) (bound_nonneg hC _)))
        simpa only [hl,Nat.cast_add,Nat.cast_ofNat,L] using bd
      · rw [faces_map]
        exact (faces_congr l (fun t ht => ((face ht).2 z (incl ht hz)).1)).trans
          (Cech.faces_faces (fun t => v t z) l)
    obtain ⟨w,hw,hd⟩ := solve (l.headD default) g L L0 hol compat
    refine ⟨w,hw,fun z hz => ⟨((hd z hz).1).trans (evalG z),?_⟩⟩
    apply ((hd z hz).2).trans_eq
    dsimp only [L,nextBound]
    ring
  let chooseW (l : List ι) : Section E (j+2) := if P : l.length = j+2 ∧ Near x ε l then
    (each l P.1 P.2).choose else 0
  refine ⟨chooseW,fun l hl hn => ?_⟩
  simpa only [chooseW,dif_pos (show l.length = j+2 ∧ Near x ε l from ⟨hl,hn⟩)] using
    (each l hl hn).choose_spec
/-- At the bottom an input must admit a holomorphic lift on the whole
input ball. No norm bound on that preliminary lift enters the output. -/
def DivideImage : Prop :=
  ∀ (i : ι) (g : Section E 0) (L : ℝ), 0 ≤ L →
    H.hol 0 (ball (x i) (b 0)) g → (∀ z ∈ ball (x i) (b 0), ‖g z‖ ≤ L) →
    (∃ v : Section E 1, H.hol 1 (ball (x i) (b 0)) v ∧
      ∀ z ∈ ball (x i) (b 0), D 0 z (v z) = g z) →
    ∃ u : Section E 1, H.hol 1 (ball (x i) (a 0)) u ∧
      ∀ z ∈ ball (x i) (a 0), D 0 z (u z) = g z ∧ ‖u z‖ ≤ C 0*L

/-- From a single bottom datum and local division on shrinking balls to
all simultaneous signed overlap equations. The source norm is the maximum
of its bounds on the input balls associated to the tuple. -/
theorem exists_tower (N : ℕ) (h : Section E 0) (hM : ∀ i, 0 ≤ M i) (hC : ∀ j, 0 ≤ C j)
    (bottom : DivideImage x a b C H D)
    (datum : ∀ i, H.hol 0 (ball (x i) (b 0)) h ∧
      (∀ z ∈ ball (x i) (b 0), ‖h z‖ ≤ M i) ∧
      (∃ v : Section E 1, H.hol 1 (ball (x i) (b 0)) v ∧
        ∀ z ∈ ball (x i) (b 0), D 0 z (v z) = h z))
    (radii : ∀ j < N, b (j+1)+ε ≤ a j)
    (cycles : ∀ j < N, DivideCycles x a b C H D j) :
    ∃ u : (j : ℕ) → Cochain (ι := ι) E j, u 0 = (fun _ => h) ∧
      ∀ j ≤ N, Layer x ε M a C H D j (u j) (u (j+1)) := by
  classical
  induction N with
  | zero =>
    choose lifts hol bounds using fun i => bottom i h (M i) (hM i)
      (datum i).1 (datum i).2.1 (datum i).2.2
    let u : (j : ℕ) → Cochain (ι := ι) E j
      | 0 => fun _ => h
      | 1 => fun l => lifts (l.headD default)
      | _+2 => 0
    refine ⟨u,rfl,?_⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    intro l hl _
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp hl
    refine ⟨hol i,fun z hz => ?_⟩
    simpa [u,center,maximum,Cech.faces,nextBound,max_eq_left (hM i)] using bounds i z hz
  | succ n ih =>
    obtain ⟨u,base,prev⟩ := ih (fun j hj => radii j (by omega)) (fun j hj => cycles j (by omega))
    obtain ⟨w,hw⟩ := lift_faces x ε M a b C H D (prev n le_rfl) (radii n (by omega))
      hC (cycles n (by omega))
    let v := Function.update u (n+2) w
    have preserve (k : ℕ) (hk : k ≤ n+1) : v k = u k :=
      Function.update_of_ne (by omega) ..
    refine ⟨v,(preserve 0 (by omega)).trans base,?_⟩
    intro j hj
    by_cases last : j=n+1
    · subst j
      change Layer x ε M a C H D _ (v (n+1)) (v (n+2))
      rw [preserve _ le_rfl,show v (n+2) = w from Function.update_self ..]
      exact hw
    · rw [preserve j (by omega),preserve (j+1) (by omega)]
      exact prev j (by omega)

omit [Inhabited ι] in
/-- Cochains on intersecting radius-ρ balls satisfy the pairwise
separation condition whenever 2ρ ≤ ε. -/
theorem near_of_common_ball (ρ : ℝ) {l : List ι} (hρε : 2*ρ ≤ ε)
    {z : X} (hz : ∀ i ∈ l, z ∈ ball (x i) ρ) : Near x ε l := by
  intro i hi j hj
  have i_near := mem_ball.mp (hz i hi)
  have j_near := mem_ball.mp (hz j hj)
  rw [dist_comm] at i_near
  linarith [dist_triangle (x i) z (x j)]

section Coordinates
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable (F : ℕ → Type*) [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℂ (F j)]

def differentiableOps : HolomorphicOps (fun j (_ : V) => F j) where
  hol := fun _ U f => DifferentiableOn ℂ f U
  mono := by intro j U W f sub hf; exact hf.mono sub
  zero := fun _ _ => differentiableOn_const _
  sub := fun _ _ _ _ hf hg => hf.sub hg

end Coordinates

private theorem finite_positive_lower_bound (f : ℕ → ℝ) (hf : ∀ j, 0 < f j) (N : ℕ) :
    ∃ ε > (0 : ℝ), ∀ j ≤ N, ε ≤ f j := by
  induction N with
  | zero => exact ⟨f 0,hf 0,fun j hj => (Nat.eq_zero_of_le_zero hj) ▸ le_rfl⟩
  | succ n ih =>
    obtain ⟨δ,hδ,lower⟩ := ih
    refine ⟨min δ (f (n+1)),lt_min hδ (hf _),?_⟩
    intro j hj
    by_cases he : j = n+1
    · subst j; exact min_le_right .. 
    · exact (min_le_left ..).trans (lower j (by omega))

/-- Uniform local division for every input radius determines a compatible
sequence of input/output radii. For each finite height there is one
separation tolerance; the first input radius can be chosen in advance. -/
theorem choose_radii (P : ℕ → ℝ → ℝ → ℝ → Prop)
    (localDivision : ∀ j (t : ℝ), 0 < t →
      ∃ a C : ℝ, 0 < a ∧ a < t ∧ 0 ≤ C ∧ P j t a C)
    (N : ℕ) (t₀ : ℝ) (ht : 0 < t₀) :
    ∃ a b C : ℕ → ℝ, b 0 = t₀ ∧ (∀ j, 0 < a j ∧ a j < b j ∧ 0 ≤ C j ∧ P j (b j) (a j) (C j)) ∧
      ∃ ε > (0 : ℝ), ∀ j < N, b (j+1)+ε ≤ a j := by
  classical
  choose out cost hpos hlt hc hp using fun j (t : {v : ℝ // 0 < v}) =>
    localDivision j t.val t.property
  let radius : ℕ → {v : ℝ // 0 < v} := Nat.rec ⟨t₀,ht⟩ (fun j t =>
    ⟨out j t/2,half_pos (hpos j t)⟩)
  let a := fun j => out j (radius j)
  let b := fun j => (radius j).val
  let C := fun j => cost j (radius j)
  obtain ⟨ε,hε,small⟩ := finite_positive_lower_bound (fun j => a j/2)
    (fun j => half_pos (hpos ..)) N
  refine ⟨a,b,C,rfl,fun j => ⟨hpos .., hlt .., hc .., hp ..⟩,ε,hε,?_⟩
  intro j hj
  change a j/2+ε ≤ a j
  linarith [small j hj.le]

#print axioms lift_faces
#print axioms exists_tower
#print axioms near_of_common_ball
#print axioms choose_radii
end ADMath.ShrinkingCochains
