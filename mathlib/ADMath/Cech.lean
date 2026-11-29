import Mathlib.Analysis.Complex.Basic

/-!
# The partition-of-unity identity for projective Čech descent

Lists enumerate full ordered tuples, including repetitions. Cochains on
overlaps may be evaluated in this algebraic identity after passing to
germs at the point under consideration. The two families of additive
operators are multiplication by a cutoff and left exterior multiplication
by its differential. Working on the direct sum of form degrees allows both
operators to have the same codomain. The assertions concern finite sums;
construction of the geometric cutoff functions is a separate matter.
-/
namespace ADMath.Cech

variable {ι E F : Type*} [Fintype ι] [AddCommGroup E] [AddCommGroup F]

/-- Delete each argument in turn, with signs +, −, +, ... . -/
def faces (c : List ι → E) : List ι → E
  | [] => 0
  | i :: l => c l - faces (fun t => c (i :: t)) l

/-- A sum over ordered tuples of the prescribed length. The first
operator acts on the outside. An empty tuple contributes its own value. -/
def evaluate : List (ι → E →+ E) → (List ι → E) → E
  | [], c => c []
  | w :: tail, c => ∑ i, w i (evaluate tail (fun l => c (i :: l)))

private theorem evaluate_sub (W : List (ι → E →+ E)) (a b : List ι → E) :
    evaluate W (fun l => a l - b l) = evaluate W a - evaluate W b := by
  induction W generalizing a b with
  | nil => rfl
  | cons w tail ih =>
    simp only [evaluate, ih, map_sub, Finset.sum_sub_distrib]

private theorem evaluate_congr (W : List (ι → E →+ E)) (a b : List ι → E)
    (h : ∀ l, l.length = W.length → a l = b l) : evaluate W a = evaluate W b := by
  induction W generalizing a b with
  | nil => exact h [] rfl
  | cons w tail ih =>
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (w i)
    apply ih
    intro l hl
    exact h (i :: l) (by simpa using hl)

omit [Fintype ι] in
/-- The coboundary squares to zero, also on tuples containing repeated indices. -/
theorem faces_faces (c : List ι → E) (l : List ι) : faces (faces c) l = 0 := by
  have sub (a b : List ι → E) (t : List ι) :
      faces (fun s => a s - b s) t = faces a t - faces b t := by
    induction t generalizing a b with
    | nil => simp [faces]
    | cons k t ih =>
      simp only [faces, ih]
      abel
  induction l generalizing c with
  | nil => rfl
  | cons i t ih =>
    change faces c t - faces (fun l => c l - faces (fun s => c (i :: s)) l) t = 0
    rw [sub, ih, sub_zero, sub_self]

/-- If the operator weights sum to zero, every face in the full sum vanishes. -/
theorem derivative_weights_faces (η : ι → E →+ E) (hη : ∀ x, ∑ i, η i x = 0)
    (n : ℕ) (c : List ι → E) :
    evaluate (List.replicate n η) (faces c) = 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, evaluate]
    change (∑ i, η i (evaluate (List.replicate n η)
      (fun l => c l - faces (fun s => c (i :: s)) l))) = 0
    simp only [evaluate_sub, ih, sub_zero, hη]

/-- The leading, positive face survives the cutoff sum. Every other face
vanishes after summing over its omitted derivative index. This is valid
in every degree and includes the augmentation when n = 0. -/
theorem partition_faces (ρ η : ι → E →+ E)
    (hρ : ∀ x, ∑ i, ρ i x = x) (hη : ∀ x, ∑ i, η i x = 0) (n : ℕ) (c : List ι → E) :
    evaluate (ρ :: List.replicate n η) (faces c) = evaluate (List.replicate n η) c := by
  rw [evaluate]
  change (∑ i, ρ i (evaluate (List.replicate n η)
    (fun l => c l - faces (fun s => c (i :: s)) l))) = _
  simp only [evaluate_sub, derivative_weights_faces η hη, sub_zero, hρ]

/-- The degree-zero lift has its prescribed augmentation. -/
theorem augmentation (ρ : ι → E →+ E) (σ : ι → F →+ F) (A : E →+ F) (h : F)
    (comm : ∀ i x, A (ρ i x) = σ i (A x)) (unitSum : ∀ x, ∑ i, σ i x = x)
    (c : List ι → E) (hc : ∀ i, A (c [i]) = h) :
    A (evaluate [ρ] c) = h := by
  simp only [evaluate, map_sum, comm, hc, unitSum]

private theorem closed_replicate (D : E →+ E) (η : ι → E →+ E)
    (hDη : ∀ i x, D (η i x) = -(η i (D x)))
    (n : ℕ) (c : List ι → E) (closed : ∀ l, l.length = n → D (c l) = 0) :
    D (evaluate (List.replicate n η) c) = 0 := by
  induction n generalizing c with
  | zero => exact closed [] rfl
  | succ n ih =>
    rw [List.replicate_succ, evaluate, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [hDη, ih (fun l => c (i :: l)) (fun l hl => closed (i :: l) (by simpa using hl)),
      map_zero, neg_zero]

/-- Differentiating the leading cutoff yields the all-derivative sum.
The remaining terms vanish by the graded product rule and closedness of
the input coefficients in the indicated degree. -/
theorem differentiate_cutoffs (D : E →+ E) (ρ η : ι → E →+ E)
    (hDρ : ∀ i x, D (ρ i x) = η i x + ρ i (D x))
    (hDη : ∀ i x, D (η i x) = -(η i (D x)))
    (n : ℕ) (c : List ι → E) (closed : ∀ l, l.length = n+1 → D (c l) = 0) :
    D (evaluate (ρ :: List.replicate n η) c) = evaluate (List.replicate (n+1) η) c := by
  rw [List.replicate_succ, evaluate, map_sum, evaluate]
  apply Finset.sum_congr rfl
  intro i _
  rw [hDρ, closed_replicate D η hDη n (fun l => c (i :: l))
    (fun l hl => closed (i :: l) (by simpa using hl)), map_zero, add_zero]

private theorem map_replicate (A : E →+ F) (η : ι → E →+ E) (θ : ι → F →+ F)
    (comm : ∀ i x, A (η i x) = θ i (A x)) (n : ℕ) (c : List ι → E) :
    A (evaluate (List.replicate n η) c) =
      evaluate (List.replicate n θ) (fun l => A (c l)) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, evaluate, map_sum, comm, ih]

/-- A Čech lift of the signed faces produces the next diagonal overlap
equation after gluing. The spaces of the two resolution terms may differ. -/
theorem glued_overlap (A : E →+ F) (D : F →+ F) (r e : ι → E →+ E) (ρ η : ι → F →+ F)
    (commρ : ∀ i x, A (r i x) = ρ i (A x)) (commη : ∀ i x, A (e i x) = η i (A x))
    (hρ : ∀ x, ∑ i, ρ i x = x) (hη : ∀ x, ∑ i, η i x = 0)
    (hDρ : ∀ i x, D (ρ i x) = η i x + ρ i (D x))
    (hDη : ∀ i x, D (η i x) = -(η i (D x)))
    (n : ℕ) (u : List ι → E) (v : List ι → F)
    (lift : ∀ l, l.length = n+2 → A (u l) = faces v l)
    (closed : ∀ l, l.length = n+1 → D (v l) = 0) :
    A (evaluate (r :: List.replicate (n+1) e) u) =
      D (evaluate (ρ :: List.replicate n η) v) := by
  have transfer : A (evaluate (r :: List.replicate (n+1) e) u) =
      evaluate (ρ :: List.replicate (n+1) η) (fun l => A (u l)) := by
    simp only [evaluate, map_sum, commρ, map_replicate A e η commη]
  rw [transfer, differentiate_cutoffs D ρ η hDρ hDη n v closed]
  calc
    _ = evaluate (ρ :: List.replicate (n+1) η) (faces v) := by
      apply evaluate_congr
      simpa using lift
    _ = _ := partition_faces ρ η hρ hη (n+1) v

end ADMath.Cech

#print axioms ADMath.Cech.faces_faces
#print axioms ADMath.Cech.augmentation
#print axioms ADMath.Cech.partition_faces
#print axioms ADMath.Cech.differentiate_cutoffs
#print axioms ADMath.Cech.glued_overlap
