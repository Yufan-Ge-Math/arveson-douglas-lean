import ADMath.WienerFormal
import ADMath.WienerContinuity
import ADMath.Perturbation
import Mathlib.Analysis.NormedSpace.OperatorNorm.Bilinear

/-! Passing from a split formal complex at one parameter to uniform lifts nearby.
The cycle coordinates and right inverses are constructed from the fixed split
complex. All neighboring complexes act on the same Banach spaces. -/

noncomputable section
open Filter Topology
namespace ADMath.WienerPerturbation

variable {X Y Z T : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [TopologicalSpace T]

def PairLifts (b : Y →L[ℂ] X) (d : X →L[ℂ] Z) (C : ℝ) : Prop :=
  (∀ x, d x = 0 → ∃ y, b y = x ∧ ‖y‖ ≤ C*‖x‖) ∧
  (∀ x, ∃ y, d y = d x ∧ ‖y‖ ≤ C*‖d x‖)

private theorem eventually_norm_error {V : Type*} [NormedAddCommGroup V] (f : T → V)
    (t₀ : T) (hf : ContinuousAt f t₀) (M : ℝ) :
    ∀ᶠ t in 𝓝 t₀, M * ‖f t₀ - f t‖ ≤ (1:ℝ)/2 := by
  have hc : ContinuousAt (fun t => M * ‖f t₀ - f t‖) t₀ :=
    continuousAt_const.mul (continuousAt_const.sub hf).norm
  exact (hc.tendsto.eventually_lt_const (by simp : M * ‖f t₀ - f t₀‖ < (1:ℝ)/2)).mono fun _ h => h.le

set_option maxHeartbeats 850000 in
theorem local_pair_lifts (b : T → Y →L[ℂ] X) (d : T → X →L[ℂ] Z) (t₀ : T)
    (hb : ContinuousAt b t₀) (hd : ContinuousAt d t₀)
    (complex : ∀ t y, d t (b t y) = 0)
    (sb : X →L[ℂ] Y) (sd : Z →L[ℂ] X)
    (rightB : ∀ x, d t₀ x = 0 → b t₀ (sb x) = x)
    (rightD : ∀ x, d t₀ (sd (d t₀ x)) = d t₀ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 t₀, PairLifts (b t) (d t) C := by
  let K : Submodule ℂ X := LinearMap.ker (d t₀).toLinearMap
  letI : CompleteSpace K := (ContinuousLinearMap.isClosed_ker (d t₀)).completeSpace_coe
  let Q := ContinuousLinearMap.id ℂ X - sd.comp (d t₀)
  have inK (x) : Q x ∈ K := by
    change d t₀ (x - sd (d t₀ x)) = 0
    rw [map_sub, rightD, sub_self]
  let π := Q.codRestrict K inK
  let sK := sb.comp K.subtypeL
  let g := fun t => (b t).comp sK
  let idK := ContinuousLinearEquiv.refl ℂ K
  have old : (idK : K →L[ℂ] K) = π.comp (g t₀) := by
    ext x
    change (x : X) = b t₀ (sb x) - sd (d t₀ (b t₀ (sb x)))
    rw [rightB _ x.property, show d t₀ (x : X) = 0 from x.property, map_zero, sub_zero]
  have cg : ContinuousAt g t₀ := by
    exact ((ContinuousLinearMap.compL ℂ K Y X).flip sK).continuous.continuousAt.comp hb
  have cp : ContinuousAt (fun t => π.comp (g t)) t₀ :=
    ((ContinuousLinearMap.compL ℂ K X K) π).continuous.continuousAt.comp cg
  have scale : 0 < (1 + ‖sd‖)⁻¹ := inv_pos.mpr (by positivity)
  let c := (1 + ‖sd‖)⁻¹
  have oldLower (x : X) (hz : π x = 0) : c * ‖x‖ ≤ ‖d t₀ x‖ := by
    have he : x - sd (d t₀ x) = 0 := congrArg Subtype.val hz
    have hx : ‖x‖ ≤ ‖sd‖ * ‖d t₀ x‖ := by
      calc
        ‖x‖ = ‖sd (d t₀ x)‖ := congrArg norm (sub_eq_zero.mp he)
        _ ≤ _ := sd.le_opNorm _
    change (1 + ‖sd‖)⁻¹ * ‖x‖ ≤ _
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [norm_nonneg (d t₀ x)]
  have small : ∀ᶠ t in 𝓝 t₀, ‖(idK.symm : K →L[ℂ] K)‖ *
      ‖(idK : K →L[ℂ] K) - π.comp (g t)‖ ≤ (1:ℝ)/2 := by
    rw [old]
    exact eventually_norm_error (V := K →L[ℂ] K) (fun t => π.comp (g t)) t₀ cp ‖(idK.symm : K →L[ℂ] K)‖
  have close : ∀ᶠ t in 𝓝 t₀, ‖d t - d t₀‖ ≤ c/2 := by
    exact ((hd.sub continuousAt_const).norm.tendsto.eventually_lt_const
      (by rw [sub_self, norm_zero]; exact half_pos scale : ‖d t₀ - d t₀‖ < c/2)).mono fun _ h => h.le
  let L := ‖sK‖ * (2 * (‖(idK.symm : K →L[ℂ] K)‖ * ‖π‖))
  refine ⟨max L (2/c), le_max_of_le_right (by positivity), ?_⟩
  filter_upwards [small,close] with t hs hc
  obtain ⟨cycles, images⟩ := ArvesonDouglas.Perturbation.split_complex_lifting_of_norm
    idK π (g t) (d t₀) (d t) (fun y => complex t (sK y)) hs scale oldLower hc
  constructor
  · intro x hx
    obtain ⟨y, hy, hn⟩ := cycles x hx
    refine ⟨sK y, hy, ?_⟩
    calc
      _ ≤ ‖sK‖ * ‖y‖ := sK.le_opNorm _
      _ ≤ ‖sK‖ * (2 * (‖(idK.symm : K →L[ℂ] K)‖ * (‖π‖ * ‖x‖))) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg sK)
      _ = L * ‖x‖ := by dsimp [L]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)
  · intro x
    obtain ⟨y,he,h⟩ := images x
    exact ⟨y,he,h.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))⟩

omit [CompleteSpace X] in
theorem local_injective_bound (d : T → X →L[ℂ] Z) (t₀ : T) (hd : ContinuousAt d t₀)
    (S : Z →L[ℂ] X) (left : ∀ x, S (d t₀ x) = x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 t₀, ∀ x, ‖x‖ ≤ C * ‖d t x‖ := by
  let c := (1 + ‖S‖)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have old (x : X) : c * ‖x‖ ≤ ‖d t₀ x‖ := by
    have h := S.le_opNorm (d t₀ x)
    rw [left] at h
    change (1 + ‖S‖)⁻¹ * ‖x‖ ≤ _
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [norm_nonneg (d t₀ x)]
  have close : ∀ᶠ t in 𝓝 t₀, ‖d t - d t₀‖ ≤ c/2 := by
    exact ((hd.sub continuousAt_const).norm.tendsto.eventually_lt_const
      (by rw [sub_self, norm_zero]; exact half_pos hc : ‖d t₀ - d t₀‖ < c/2)).mono fun _ h => h.le
  refine ⟨2/c, by positivity, ?_⟩
  filter_upwards [close] with t small
  intro x
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  have h := ArvesonDouglas.Perturbation.lowerBoundAt (d t₀) (d t) x (old x)
  nlinarith only [h, mul_le_mul_of_nonneg_right small (norm_nonneg x)]

open WienerFormal

theorem continuous_matrixMap {s r c D : ℕ} {ρ : Fin s → ℝ} {κ : Fin r → ℝ} {τ : Fin c → ℝ}
    (hρ : ∀ l, 0 < ρ l) (hκ : ∀ i, 0 < κ i) (hτ : ∀ j, 0 < τ j)
    (B : T → Fin r → Fin c → Poly s)
    (deg : ∀ t i j, (B t i j).totalDegree ≤ D)
    (cont : ∀ i j a, Continuous (fun t => MvPolynomial.coeff a (B t i j))) :
    Continuous (fun t => matrixMap hρ hκ hτ (B t)) := by
  classical
  let E := (Finsupp.finite_of_degree_le (σ := Fin s) D).toFinset
  let S := Finset.univ.biUnion fun i : Fin r => E.image (fun a => (expEquiv s a,i))
  apply WienerContinuity.continuous_polynomialMap _ _ _ _ (fun _ => S)
  · intro t j b hb
    have hn := Finsupp.mem_support_iff.mp hb
    rw [encode_apply] at hn
    have h := MvPolynomial.mem_support_iff.mpr hn
    refine Finset.mem_biUnion.mpr ⟨b.2, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(expEquiv s).symm b.1, ?_, by simp⟩⟩
    exact ((Finsupp.finite_of_degree_le (σ := Fin s) D).mem_toFinset).mpr
      ((MvPolynomial.le_totalDegree h).trans (deg ..))
  · intro j b _
    exact cont b.2 j ((expEquiv s).symm b.1)

omit [CompleteSpace X] in
theorem PairLifts.mono {b : Y →L[ℂ] X} {d : X →L[ℂ] Z} {C C' : ℝ}
    (H : PairLifts b d C) (le : C ≤ C') : PairLifts b d C' := by
  constructor
  · intro x hx
    obtain ⟨y,hy,hn⟩ := H.1 x hx
    exact ⟨y,hy,hn.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩
  · intro x
    obtain ⟨y,hy,hn⟩ := H.2 x
    exact ⟨y,hy,hn.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

set_option maxHeartbeats 1200000 in
/-- Common local bounds for a finite family complex, including the bottom image
and the injective top differential. The polyradius can be taken arbitrarily small. -/
theorem family_wiener_lifts {s : ℕ} (N : ℕ) (dims : ℕ → ℕ)
    (B : (j : ℕ) → T → Fin (dims j) → Fin (dims (j+1)) → Poly s)
    (t₀ : T) (D : ℕ → ℕ)
    (deg : ∀ j ≤ N, ∀ t i k, (B j t i k).totalDegree ≤ D j)
    (cont : ∀ j ≤ N, ∀ i k a, Continuous (fun t => MvPolynomial.coeff a (B j t i k)))
    (exactFormal : ∀ t j, j < N → LinearMap.range (formalAction (B (j+1) t)) =
      LinearMap.ker (formalAction (B j t)))
    (top : Function.Injective (formalAction (B N t₀))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : Fin s → ℝ) (κ : (k : ℕ) → Fin k → ℝ)
      (hρ : ∀ l, 0 < ρ l) (hκ : ∀ k i, 0 < κ k i) (C : ℝ),
      (∀ l, ρ l < ε) ∧ 0 ≤ C ∧
      let A := fun j t => matrixMap hρ (hκ (dims j)) (hκ (dims (j+1))) (B j t)
      ∀ᶠ t in 𝓝 t₀, (∀ j < N, PairLifts (A (j+1) t) (A j t) C) ∧
        (∀ x, ‖x‖ ≤ C * ‖A N t x‖) := by
  classical
  obtain ⟨ρ,κ,hρ,hκ,small,split,ex,hinj⟩ := split_exact_complex N dims
    (fun j => B j t₀) (exactFormal t₀) top hε
  let A := fun j t => matrixMap hρ (hκ (dims j)) (hκ (dims (j+1))) (B j t)
  have hc (j) (hj : j ≤ N) : Continuous (A j) :=
    continuous_matrixMap _ _ _ _ (deg j hj) (cont j hj)
  have right (j) (hj : j ≤ N) : ∃ S : WienerCones.One (WienerCones.Index s (dims j))
      →L[ℂ] WienerCones.One (WienerCones.Index s (dims (j+1))),
      ∀ x ∈ LinearMap.range (A j t₀).toLinearMap, A j t₀ (S x) = x := by
    obtain ⟨S,hS,_⟩ := split j hj
    exact ⟨S,fun x hx => hS x ((range_eq_formal (split j hj)) ▸ hx)⟩
  have complexes (j) (hj : j < N) (t) (y) : A j t (A (j+1) t y) = 0 := by
    apply embed_injective hρ (hκ (dims j))
    dsimp only [A,matrixMap]
    rw [polynomialMap_formal, polynomialMap_formal, map_zero]
    exact (show formalAction (B (j+1) t) _ ∈ LinearMap.ker (formalAction (B j t)) from
      (exactFormal t j hj) ▸ ⟨_, rfl⟩)
  have pair (j : Fin N) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ t in 𝓝 t₀, PairLifts (A (j.val+1) t) (A j.val t) C := by
    obtain ⟨sb,hsb⟩ := right (j.val+1) j.isLt
    obtain ⟨sd,hsd⟩ := right j.val j.isLt.le
    apply local_pair_lifts _ _ _ (hc _ j.isLt).continuousAt (hc _ j.isLt.le).continuousAt
      (complexes _ j.isLt) sb sd
    · intro x hx
      apply hsb
      rw [show LinearMap.range (A (j.val+1) t₀).toLinearMap = LinearMap.ker (A j.val t₀).toLinearMap
        from ex j.val j.isLt]
      exact hx
    · exact fun x => hsd _ ⟨x,rfl⟩
  choose C pos good using pair
  obtain ⟨S,hS⟩ := right N (le_refl _)
  obtain ⟨Ct,hCt,htop⟩ := local_injective_bound (A N) t₀ (hc N (le_refl _)).continuousAt
    S (fun x => hinj (hS _ ⟨x,rfl⟩))
  let total := Ct + ∑ j, C j
  have ht : Ct ≤ total := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => pos j)
  have hC (j : Fin N) : C j ≤ total :=
    (Finset.single_le_sum (fun i _ => pos i) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left hCt)
  refine ⟨ρ,κ,hρ,hκ,total,small,hCt.trans ht,?_⟩
  filter_upwards [eventually_all.mpr good,htop] with t hp hi
  refine ⟨fun j hj => (hp ⟨j,hj⟩).mono (hC _),fun x => ?_⟩
  exact (hi x).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

#print axioms local_pair_lifts
#print axioms continuous_matrixMap
#print axioms family_wiener_lifts
end ADMath.WienerPerturbation
