import ADMath.ProjectiveCutoffs
import ADMath.ProjectiveLocalIntegral
import ADMath.GluedDolbeault

/-! Critical-scale estimates for the actual cutoff operators and the
finite exterior-algebra sum in Dolbeault descent. -/
noncomputable section
open Set Metric Filter MeasureTheory
open scoped ADMath.ProjectiveMeasure ADMath.ProjectiveChordal ContDiff Topology NNReal
namespace ADMath.ProjectiveGluingEstimate
open ProjectiveMeasure ProjectiveChordal ProjectiveInvariance MovingTensorNorm ProjectiveCutoffs
open WienerBallDivision ExteriorDolbeault GluedDolbeault ProjectiveCurvature
variable {s q : ℕ}

def chartCut (F : Finset (Base s)) (t : ℝ) (U : Unitary s) (p : Base s) : Scalar s :=
  fun z => (partition F t p (chart U z) : ℂ)

theorem chartCut_smooth {F : Finset (Base s)} {t : ℝ} (ht : 0<t)
    (cov : ∀ x : Base s, ∃ p∈F, dist x p<t) (U : Unitary s) (p : Base s) :
    ContDiff ℝ ∞ (chartCut F t U p) := Complex.ofRealCLM.contDiff.comp (partition_smooth ht cov p U)

theorem chartCut_derivative {L : ℝ≥0} (hL : LipschitzWith L (model s))
    (F : Finset (Base s)) {N : ℕ} {t : ℝ} (ht : 0<t)
    (cov : ∀ x : Base s, ∃ p∈F, dist x p<t) (ov : ∀ x, (active F t x).card ≤ N)
    (p : Base s) (U : Unitary s) :
    ‖fderiv ℝ (chartCut F t U p) 0‖ ≤ 2*((s:ℝ)+1)*(1+2*(N:ℝ))*(L:ℝ)/t := by
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  apply Filter.Eventually.of_forall
  intro z
  have d := chart_center_lip U z
  rw [MovingFrame.hilb_norm] at d
  have bound := EuclideanDivision.euclidean_le_sup z
  push_cast at bound
  have h := partition_lip hL F ht cov ov p (chart U z) (center U)
  change ‖(partition F t p (chart U z):ℂ) - (partition F t p (chart U 0):ℂ)‖ ≤ _
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,center_chart_zero,sub_zero]
  exact h.trans ((mul_le_mul_of_nonneg_left (d.trans (mul_le_mul_of_nonneg_left bound (by norm_num))) (by positivity)).trans_eq (by ring))

theorem gradient_bound {f : Scalar s} {G : ℝ} {z : Z s} (bound : ‖fderiv ℝ f z‖ ≤ G) (i : Fin s) :
    ‖gradient f z i‖ ≤ G := by
  let T := fderiv ℝ f z
  have D (c : ℂ) (hc : ‖c‖=1) : ‖T (Pi.single i c)‖≤G := by
    have h : ‖(Pi.single i c : Z s)‖ = 1 := by rw [Pi.norm_single,hc]
    exact (T.le_opNorm _).trans (by rwa [h,mul_one])
  change ‖(2:ℂ)⁻¹*(T (Pi.single i 1)+Complex.I*T (Pi.single i Complex.I))‖ ≤ _
  rw [norm_mul,norm_inv,show ‖(2:ℂ)‖=2 by norm_num]
  have one := D 1 norm_one
  have imag := D Complex.I Complex.norm_I
  have sum := norm_add_le (T (Pi.single i 1)) (Complex.I*T (Pi.single i Complex.I))
  rw [norm_mul,Complex.norm_I,one_mul] at sum
  linarith

theorem chartCut_off {F : Finset (Base s)} {t : ℝ} (ht : 0<t) (p : Base s) (U : Unitary s)
    {z : Z s} (h : 3/2*t < dist (chart U z) p) : z ∉ tsupport (chartCut F t U p) := by
  apply not_mem_tsupport_iff_eventuallyEq.mpr
  have c : Continuous (chart U) := (continuous_rotateBase U).comp ProjectiveAtlas.continuous_affine
  have hh : ∀ᶠ y in 𝓝 z, 3/2*t < dist (chart U y) p :=
    (isOpen_lt continuous_const (c.dist continuous_const)).mem_nhds h
  filter_upwards [hh] with y hy
  simp only [chartCut,partition,cut_zero ht hy.le,zero_div,Complex.ofReal_zero,Pi.zero_apply]

section Algebra
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (T : Vec q →ₗ[ℂ] E)

theorem creation_bound (i : Fin s) (v : Form s q) {B : ℝ} (hB : 0≤B)
    (h : ∀ J, ‖T (v J)‖ ≤ B) (J : KahlerForm.Face s) : ‖T ((L i v) J)‖ ≤ B := by
  by_cases hi : i∈J
  · have eq : (L i v) J = KahlerForm.sign (J.erase i) i • v (J.erase i) := by
      funext k; simp [L,KahlerForm.create,hi]
    rw [eq,map_smul,norm_smul]
    simpa [KahlerForm.sign] using h (J.erase i)
  · have eq : (L i v) J = 0 := by funext k; simp [L,KahlerForm.create,hi]
    simpa [eq] using hB

theorem exterior_bound (a : Fin s → ℂ) (v : Form s q) {B G : ℝ} (hB : 0≤B)
    (h : ∀ J, ‖T (v J)‖ ≤ B) (ha : ∀ i, ‖a i‖ ≤ G) (J : KahlerForm.Face s) :
    ‖T ((wedge a v) J)‖ ≤ (s:ℝ)*G*B := by
  simp only [wedge_apply,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul]
  calc
    _ ≤ ∑ i, ‖a i • T ((L i v) J)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin s, G*B := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (ha i) (creation_bound T i v hB h J) (norm_nonneg _) ((norm_nonneg _).trans (ha i))
    _ = _ := by simp [mul_assoc]

theorem tail_bound (ρ : ι → Scalar s) (z : Z s) {G : ℝ} (hG : 0≤G)
    (grad : ∀ i k, ‖gradient (ρ i) z k‖ ≤ G) (j : ℕ)
    (v : List ι → Z s → Vec q) {M : ℝ} (hM : 0≤M) (h : ∀ l, l.length=j → ‖T (v l z)‖ ≤ M)
    (J : KahlerForm.Face s) :
    ‖T (tails ρ j v z J)‖ ≤ ((Fintype.card ι : ℝ)*s*G)^j*M := by
  induction j generalizing v J with
  | zero =>
    change ‖T (if J=∅ then v [] z else 0)‖ ≤ _
    by_cases e : J=∅ <;> simp [e,h,hM]
  | succ j ih =>
    change ‖T ((Cech.evaluate (List.replicate (j+1) (etaOp ρ z)) _) J)‖ ≤ _
    simp only [List.replicate_succ,Cech.evaluate,Finset.sum_apply,map_sum]
    calc
      _ ≤ ∑ i : ι, ‖T (wedge (gradient (ρ i) z) (tails ρ j (fun l => v (i::l)) z) J)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, (s:ℝ)*G*(((Fintype.card ι : ℝ)*s*G)^j*M) := by
        apply Finset.sum_le_sum
        intro i _
        exact exterior_bound T _ _ (by positivity) (fun K => ih _ (fun l hl => h (i::l) (by simp [hl])) K)
          (grad i) J
      _ = _ := by simp [pow_succ]; ring

theorem glued_all (ρ : ι → Scalar s) (z : Z s) {G : ℝ} (hG : 0≤G)
    (grad : ∀ i k, ‖gradient (ρ i) z k‖≤G) (small : ∀ i, ‖ρ i z‖≤1)
    (j : ℕ) (v : List ι → Z s → Vec q) {M : ℝ} (hM : 0≤M)
    (h : ∀ l, l.length=j+1 → ‖T (v l z)‖ ≤ M) (J : KahlerForm.Face s) :
    ‖T (glued ρ j v z J)‖ ≤ (Fintype.card ι : ℝ)*(((Fintype.card ι : ℝ)*s*G)^j*M) := by
  change ‖T ((∑ i:ι, ρ i z • tails ρ j (fun l => v (i::l)) z) J)‖ ≤ _
  simp only [Finset.sum_apply,Pi.smul_apply,map_sum,map_smul]
  calc
    _ ≤ ∑ i:ι, ‖ρ i z • T (tails ρ j (fun l => v (i::l)) z J)‖ := norm_sum_le _ _
    _ ≤ ∑ _i:ι, ((Fintype.card ι : ℝ)*s*G)^j*M := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact (mul_le_mul (small i) (tail_bound T ρ z hG grad j _ hM (fun l hl => h (i::l) (by simp [hl])) J)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

theorem glued_sparse (ρ : ι → Scalar s) (z : Z s) (S : Finset ι)
    (off : ∀ i ∉ S, z ∉ tsupport (ρ i)) {G : ℝ} (hG : 0≤G)
    (grad : ∀ i k, ‖gradient (ρ i) z k‖≤G) (small : ∀ i, ‖ρ i z‖≤1)
    (j : ℕ) (v : List ι → Z s → Vec q) {M : ℝ} (hM : 0≤M)
    (h : ∀ l, l.length=j+1 → (∀ i∈l, i∈S) → ‖T (v l z)‖≤M)
    (J : KahlerForm.Face s) :
    ‖T (glued ρ j v z J)‖ ≤ (S.card:ℝ)*(((S.card:ℝ)*s*G)^j*M) := by
  classical
  have restrict : glued ρ j v z =
      glued (fun i : S => ρ i) j (fun l => v (l.map Subtype.val)) z := by
    unfold glued
    rw [on_active S _ _ (by
      intro w hw i hi
      rcases List.mem_cons.mp hw with e|e
      · rw [e]
        have hv : ρ i z=0 := (not_mem_tsupport_iff_eventuallyEq.mp (off i hi)).eq_of_nhds
        ext v J k; simp [rhoOp,hv]
      · rw [List.eq_of_mem_replicate e]
        have hg : gradient (ρ i) z=0 := by
          funext k
          change (2:ℂ)⁻¹*(fderiv ℝ (ρ i) z _ + Complex.I*fderiv ℝ (ρ i) z _) = 0
          simp [fderiv_of_not_mem_tsupport (𝕜:=ℝ) (off i hi)]
        ext v J k
        simp [etaOp,hg,wedge])]
    simp only [List.map_cons,List.map_replicate]; rfl
  rw [restrict]
  have hb (l : List S) (len : l.length=j+1) : ‖T (v (l.map Subtype.val) z)‖≤M := by
    apply h _ (by simpa using len)
    intro i hi
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
    exact u.property
  simpa only [Fintype.card_coe] using glued_all T (fun i : S => ρ i) z hG
    (fun i => grad i.val) (fun i => small i.val) j (fun l => v (l.map Subtype.val)) hM hb J

end Algebra

/-- At the center of each actual chart, apply the Hilbert-space coefficient
map before taking the norm. This allows the original moving tensor norm
without any basis-condition-number loss. -/
theorem cutoff_glued_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Vec q →ₗ[ℂ] E) {L : ℝ≥0} (hL : LipschitzWith L (model s))
    (F : Finset (Base s)) {N : ℕ} {t : ℝ} (ht : 0<t)
    (cov : ∀ x : Base s, ∃ p∈F, dist x p<t) (ov : ∀ x, (active F t x).card ≤ N)
    (U : Unitary s) (j : ℕ) (v : List F → Z s → Vec q) {M : ℝ} (hM : 0≤M)
    (h : ∀ l, l.length=j+1 → (∀ i∈l, dist (center U) i.val < 2*t) → ‖T (v l 0)‖≤M)
    (J : KahlerForm.Face s) :
    let G := 2*((s:ℝ)+1)*(1+2*(N:ℝ))*(L:ℝ)/t
    ‖T (glued (fun p:F => chartCut F t U p.val) j v 0 J)‖ ≤ (N:ℝ)*(((N:ℝ)*s*G)^j*M) := by
  classical
  intro G
  let S := Finset.univ.filter (fun p:F => p.val ∈ active F t (center U))
  have count : S.card ≤ N :=
    (Finset.card_le_card_of_injOn (s:=S) (t:=active F t (center U)) (fun p:F => p.val)
      (fun p hp => (Finset.mem_filter.mp hp).2) Subtype.val_injective.injOn).trans (ov _)
  have grad (p:F) (k : Fin s) : ‖gradient (chartCut F t U p.val) 0 k‖≤G :=
    gradient_bound (chartCut_derivative hL F ht cov ov p U) k
  have small (p:F) : ‖chartCut F t U p.val 0‖≤1 := by
    change ‖(partition F t p.val (chart U 0):ℂ)‖≤1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    · exact (div_le_one (zero_lt_one.trans_le (total_one ht cov _))).mpr ((cut_le_one ..).trans (total_one ht cov _))
    · exact div_nonneg (cut_nonneg ..) (zero_le_one.trans (total_one ht cov _))
  have off (p : F) (hp : p∉S) : (0 : Z s) ∉ tsupport (chartCut F t U p.val) := by
    apply chartCut_off ht
    rw [center_chart_zero]
    have notnear : ¬dist (center U) p.val<2*t := fun hn =>
      hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨p.property,hn⟩⟩)
    linarith
  refine (glued_sparse T _ 0 S off (show 0≤G by dsimp [G]; positivity) grad small j v hM
    (fun l hl all => h l hl (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp (all p hp)).2).2)) J).trans ?_
  have cn : (S.card:ℝ) ≤ (N:ℝ) := by exact_mod_cast count
  have nn : 0 ≤ G := by dsimp [G]; positivity
  gcongr

open ResolutionEmbedding ResolutionFamily UnitaryResolution TensorMetric SphereMoments
variable {D : ℕ} {H : ℕ → ℕ}

/-- Apply the physical transverse map to all syzygy slots and retain
the Hilbert norm on the complete ordered tensor. -/
def physicalMap (B : Matrices (s+1) D H) (j : ℕ) (r : ℝ) (y : Base s) :
    Vec (sizes (s+1) D H (j+1)) →ₗ[ℂ] EuclideanSpace ℂ (Word (s+1) (D+j)) where
  toFun c := (WithLp.equiv 2 _).symm (power
    (transverse (fun i => (((hopf_surjective s y).choose : SphereLift.Surface s) : Space s) i) r)
    (assemble (embed B j) c))
  map_add' c e := by
    ext w
    simp only [WithLp.equiv_symm_pi_apply,PiLp.add_apply,power,assemble,Pi.add_apply,
      add_mul,Finset.sum_add_distrib]
  map_smul' t c := by
    ext w
    simp only [WithLp.equiv_symm_pi_apply,PiLp.smul_apply,power,assemble,Pi.smul_apply,
      smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.mul_sum,mul_assoc]

theorem physicalMap_sq (B : Matrices (s+1) D H) (j : ℕ) (r : ℝ) (y : Base s)
    (c : Vec (sizes (s+1) D H (j+1))) :
    ‖physicalMap B j r y c‖^2 = tensorEnergy r (assemble (embed B j) c) y :=
  PiLp.norm_sq_eq_of_L2 _ _

theorem center_value (B : Matrices (s+1) D H) (j : ℕ) (r : ℝ) (n : ℕ) (U : Unitary s)
    (c : Vec (sizes (s+1) D H (j+1))) :
    valueSq U B r n (j+1) c 0 = ‖physicalMap B j r (center U) c‖^2 := by
  rw [physicalMap_sq]
  simp [valueSq,center_chart_zero,lineMetric,fsDen]

/-- Squared pointwise norm in a centered orthonormal cotangent frame. -/
def formSq (B : Matrices (s+1) D H) (j : ℕ) (r : ℝ) (y : Base s)
    (v : Form s (sizes (s+1) D H (j+1))) := ∑ J, ‖physicalMap B j r y (v J)‖^2

theorem pointwise_glued_energy {L : ℝ≥0} (hL : LipschitzWith L (model s))
    (F : Finset (Base s)) {N : ℕ} {t : ℝ} (ht : 0<t)
    (cov : ∀ x : Base s, ∃ p∈F, dist x p<t) (ov : ∀ x, (active F t x).card ≤ N)
    (B : Matrices (s+1) D H) (j n : ℕ) (r : ℝ) (U : Unitary s)
    (v : List F → Z s → Vec (sizes (s+1) D H (j+1))) {M : ℝ} (hM : 0≤M)
    (hv : ∀ l, l.length=j+1 → (∀ i∈l, dist (center U) i.val < 2*t) →
      valueSq U B r n (j+1) (v l 0) 0 ≤ M^2) :
    let G := 2*((s:ℝ)+1)*(1+2*(N:ℝ))*(L:ℝ)/t
    formSq B j r (center U) (glued (fun p:F => chartCut F t U p.val) j v 0) ≤
      (Fintype.card (KahlerForm.Face s):ℝ)*((N:ℝ)*(((N:ℝ)*s*G)^j*M))^2 := by
  intro G
  let T := physicalMap B j r (center U)
  have hb (l) (hl : l.length=j+1) (hi : ∀ i∈l, dist (center U) i.val < 2*t) :
      ‖T (v l 0)‖≤ M := by
    apply (sq_le_sq₀ (norm_nonneg _) hM).mp
    exact (center_value B j r n U (v l 0)).symm.trans_le (hv l hl hi)
  unfold formSq
  calc
    _ ≤ ∑ _J : KahlerForm.Face s, ((N:ℝ)*(((N:ℝ)*s*G)^j*M))^2 := by
      apply Finset.sum_le_sum
      intro J _
      have e := cutoff_glued_bound T hL F ht cov ov U j v hM hb J
      exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans e)).mpr e
    _ = _ := by simp

#print axioms pointwise_glued_energy
#print axioms cutoff_glued_bound

end ADMath.ProjectiveGluingEstimate
