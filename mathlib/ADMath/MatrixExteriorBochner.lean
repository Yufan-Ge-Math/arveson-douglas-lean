import ADMath.MatrixOneBochner
import ADMath.ExteriorIncidence

/-! Integrated Morrey–Kohn–Hörmander identity in all exterior degrees.
The exterior matrices are signed insertion and contraction in the
increasing-subset basis. The fiber Gram can vary in all base coordinates. -/
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate ContDiff
namespace ADMath.MatrixExteriorBochner
open ProjectiveCurvature ChartGreen KahlerChern MatrixBochner MatrixOneBochner ChartMetricGreen
open ExteriorIncidence
variable {s q t : ℕ} {ι : Type*} [Fintype ι]

abbrev Array (s q : ℕ) (ι : Type*) := ι → Section s q
abbrev Fields (s q : ℕ) (ι : Type*) := Fin s → Array s q ι
abbrev Kernel (s : ℕ) (ι : Type*) := Fin s → Fin s → Matrix ι ι ℂ

def combine (M : Fin s → Matrix ι ι ℂ) (U : Fields s q ι) (a : ι) : Section s q :=
  ∑ p : Fin s × ι, M p.1 a p.2 • U p.1 p.2

def normSquare (H : Metric s q) (U : Array s q ι) : ℂ := ∑ J, pairing H (U J) (U J)

def bracket (C B : Kernel s ι) : ℂ := ∑ i, ∑ j, ∑ J, ∑ K, C i j J K * B i j J K

def symbolGram (M : Fin s → Matrix ι ι ℂ) : Kernel s ι := fun i j => (M i).conjTranspose * M j

def ipKernel (H : Metric s q) (U : Fields s q ι) : Kernel s ι := fun i j J K =>
  pairing H (U i J) (U j K)

theorem scaled_pair (H : Metric s q) (a b : ℂ) (u v : Section s q) :
    pairing H (a • u) (b • v) = (conj a*b) * pairing H u v := by
  unfold pairing
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [point,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem symbol_energy (H : Metric s q) (hH : Regular H) (M : Fin s → Matrix ι ι ℂ)
    (U : Fields s q ι) (hu : ∀ i J, Test (U i J)) (cu : ∀ i J, Compact (U i J)) :
    normSquare H (combine M U) = bracket (symbolGram M) (ipKernel H U) := by
  let A (p : Fin s × ι) (a : ι) := M p.1 a p.2
  let B (p v : Fin s × ι) := pairing H (U p.1 p.2) (U v.1 v.2)
  have e (a : ι) : pairing H (combine M U a) (combine M U a) =
      ∑ p : Fin s × ι, ∑ v : Fin s × ι, (conj (A p a) * A v a) * B p v := by
    have h (p : Fin s × ι) : Test (A p a • U p.1 p.2) := fun k => contDiff_const.mul (hu _ _ _)
    have c (p : Fin s × ι) : Compact (A p a • U p.1 p.2) := fun k => (cu _ _ _).mul_left
    rw [combine,pairing_sum H hH _ _ h c h]
    exact Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun v _ => scaled_pair H _ _ _ _))
  unfold normSquare
  simp_rw [e]
  rw [Finset.sum_comm]
  have inner (p : Fin s × ι) :
      (∑ a : ι, ∑ v : Fin s × ι, conj (A p a)*A v a * B p v) =
      ∑ v : Fin s × ι, (symbolGram M p.1 v.1 p.2 v.2)*B p v := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [←Finset.sum_mul]
    rfl
  simp_rw [inner]
  unfold bracket
  simp only [Fintype.sum_prod_type,B,ipKernel]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

def swap (A : Kernel s ι) : Kernel s ι := fun i j => A j i

theorem bracket_swap (C B : Kernel s ι) : bracket C (swap B) = bracket (swap C) B := by
  unfold bracket swap
  exact Finset.sum_comm

theorem bracket_add_left (C D B : Kernel s ι) : bracket (C+D) B = bracket C B + bracket D B := by
  simp only [bracket,Pi.add_apply,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

theorem bracket_add_right (C D B : Kernel s ι) : bracket C (D+B) = bracket C D + bracket C B := by
  simp only [bracket,Pi.add_apply,Matrix.add_apply,mul_add,Finset.sum_add_distrib]

theorem bracket_diag [DecidableEq ι] (B : Kernel s ι) :
    bracket (fun i j : Fin s => if i=j then 1 else 0) B = ∑ i, ∑ J, B i i J J := by
  unfold bracket
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [Matrix.one_apply,ite_mul]
  · intro j _ hn; simp [hn.symm]
  · simp

abbrev Faces (s : ℕ) := KahlerForm.Face s
abbrev Forms (s q : ℕ) := Array s q (Faces s)

def antiDerivative (u : Forms s q) : Fields s q (Faces s) := fun i J => nablaBar i (u J)
def holDerivative (H : Metric s q) (u : Forms s q) : Fields s q (Faces s) := fun i J => nabla H i (u J)
def dbar (u : Forms s q) : Forms s q := combine wedge (antiDerivative u)
def dbarStar (H : Metric s q) (u : Forms s q) : Forms s q :=
  -combine (fun i => (wedge i).conjTranspose) (holDerivative H u)

def curvKernel (H : Metric s q) (u : Forms s q) : Kernel s (Faces s) :=
  fun i j J K => pairing H (u J) (curvature H j i (u K))

def rough (H : Metric s q) (u : Forms s q) : ℂ := ∑ i, ∑ J, pairing H (nablaBar i (u J)) (nablaBar i (u J))

def curv (H : Metric s q) (u : Forms s q) : ℂ :=
  bracket (symbolGram (fun i => (wedge i).conjTranspose)) (curvKernel H u)

theorem euclidean_bkn (H : Metric s q) (hH : Regular H) (nd : Nonsingular H) (hs : Hermitian H)
    (u : Forms s q) (hu : ∀ J, Test (u J)) (cu : ∀ J, Compact (u J)) :
    normSquare H (dbar u) + normSquare H (dbarStar H u) = rough H u + curv H u := by
  let W := @wedge s
  let C (i : Fin s) := (W i).conjTranspose
  let B := ipKernel H (antiDerivative u)
  have bar (i J) := bar_smooth i (hu J)
  have cb (i : Fin s) (J) : Compact (nablaBar i (u J)) := fun k => compact_w (cu J k) true i
  have co (i J) := nabla_smooth H hH nd i (hu J)
  have cc (i : Fin s) (J) := nabla_compact H i (cu J)
  have D : normSquare H (dbar u) = bracket (symbolGram W) B := symbol_energy H hH W _ bar cb
  have S : normSquare H (dbarStar H u) = bracket (symbolGram C) (ipKernel H (holDerivative H u)) := by
    unfold dbarStar normSquare
    simp only [Pi.neg_apply,paired_neg]
    exact symbol_energy H hH C _ co cc
  have mixed : ipKernel H (holDerivative H u) = swap B + curvKernel H u := by
    funext i j J K
    exact polarized H hH nd hs i j (hu J) (cu J) (hu K) (cu K)
  have diag : symbolGram W + swap (symbolGram C) = fun i j : Fin s => if i=j then 1 else 0 := by
    funext i j
    simp only [symbolGram,swap,Pi.add_apply,C,W,Matrix.conjTranspose_conjTranspose]
    exact car i j
  rw [D,S,mixed,bracket_add_right,bracket_swap,←add_assoc,←bracket_add_left,diag,bracket_diag]
  rfl

theorem twisted_euclidean_bkn (k : ℕ) {r : ℝ} (hr : 0<r) {F : Frame s t q} (hF : IsOrthonormalFrame F)
    (u : Forms s q) (hu : ∀ J, Test (u J)) (cu : ∀ J, Compact (u J)) :
    let H := twistedGram k r F
    normSquare H (dbar u) + normSquare H (dbarStar H u) = rough H u + curv H u :=
  euclidean_bkn _ (twistedGram_smooth k hr F) (twisted_det k hr hF) (twisted_hermitian k r F) u hu cu

#print axioms twisted_euclidean_bkn
end ADMath.MatrixExteriorBochner
