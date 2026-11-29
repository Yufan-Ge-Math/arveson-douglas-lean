import ADMath.ChernJointCore
import ADMath.WeakExteriorDolbeault

/-! Identifying the weighted Hilbert-adjoint test identity with the
distribution equation whose first-order symbol is constant. Inverse-metric
test sections extract arbitrary compactly supported scalar test functions. -/
noncomputable section
open Set MeasureTheory Matrix
open scoped ComplexConjugate
namespace ADMath.ChernAdjointDomain
open ProjectiveCurvature ChartGreen KahlerChern MatrixBochner MatrixExteriorBochner
open ChartFormsGreen AffineMollifierCore AffineJointCore ChernJointCore
variable {s q : ℕ}

def probe (H : Metric s q) (m : Fin q) (φ : Scalar s) : Section s q :=
  fun l z => conj (φ z * inverse H m l z)

theorem probe_test {H : Metric s q} (hH : Regular H) (nd : Nonsingular H)
    (m : Fin q) {φ : Scalar s} (hφ : Smooth φ) : Test (probe H m φ) :=
  fun l => Complex.conjCLE.contDiff.comp (hφ.mul (inverse_smooth H hH nd m l))

theorem probe_compact (H : Metric s q) (m : Fin q) {φ : Scalar s} (cφ : HasCompactSupport φ) :
    Compact (probe H m φ) := fun l => (show HasCompactSupport (fun z => φ z * inverse H m l z) from cφ.mul_right).comp_left (map_zero _)

def row (H : Metric s q) (f : Section s q) (k : Fin q) (z : Z s) : ℂ :=
  ∑ l, conj (f l z) * H l k z

theorem row_probe {H : Metric s q} (nd : Nonsingular H) (m k : Fin q) (φ : Scalar s) (z : Z s) :
    row H (probe H m φ) k z = if m=k then φ z else 0 := by
  have e := congrArg (fun A : Matrix (Fin q) (Fin q) ℂ => A m k) ((matrix H z).nonsing_inv_mul (nd z))
  change (∑ l, inverse H m l z * H l k z) = (1 : Matrix _ _ ℂ) m k at e
  simp only [row,probe,Complex.conj_conj,mul_assoc,←Finset.mul_sum,e,Matrix.one_apply]
  split <;> simp

theorem row_deriv {H : Metric s q} (hH : Regular H) (nd : Nonsingular H) (m k : Fin q)
    {φ : Scalar s} (hφ : Smooth φ) (i : Fin s) (z : Z s) :
    row H (nablaBar i (probe H m φ)) k z =
      (if m=k then wirtinger false i φ z else 0) - φ z * christoffel H i m k z := by
  let f := probe H m φ
  have hf := probe_test hH nd m hφ
  have hconj (l) : Smooth (fun z => conj (f l z)) := Complex.conjCLE.contDiff.comp (hf l)
  have e : wirtinger false i (row H f k) z = if m=k then wirtinger false i φ z else 0 := by
    have he : row H f k = fun x => if m=k then φ x else 0 := funext (row_probe nd m k φ)
    rw [he]; split_ifs
    · rfl
    · change (2:ℂ)⁻¹ * (fderiv ℝ (fun _ : Z s => (0:ℂ)) z _ + _*fderiv ℝ (fun _ : Z s => (0:ℂ)) z _) = 0
      simp
  unfold row at e
  rw [w_sum (fun l => ((hconj l).mul (hH l k)).differentiable (by simp) z)] at e
  simp only [w_prod ((hconj _).differentiable (by simp) z) ((hH _ _).differentiable (by simp) z),
    wirtinger_conj (hf _),Finset.sum_add_distrib] at e
  have rest : (∑ l, wirtinger false i (H l k) z * conj (f l z)) = φ z * christoffel H i m k z := by
    simp only [f,probe,Complex.conj_conj,christoffel,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  unfold row nablaBar
  change (∑ l, conj (wirtinger true i (f l) z) * H l k z) = _
  have hj (l) := wirtinger_conj (show Smooth (f l) from hf l) i z
  simp_rw [hj] at e
  rw [←rest]
  simpa only [mul_comm,eq_sub_iff_add_eq,add_comm] using e

private theorem point_row (H : Metric s q) (f u : Section s q) (z : Z s) :
    point H f u z = ∑ k, row H f k z * u k z := by
  simp only [point,row,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

theorem pair_probe {H : Metric s q} (nd : Nonsingular H) (m : Fin q)
    (φ : Scalar s) (w : Section s q) : pairing H (probe H m φ) w = ∫ z, w m z * φ z := by
  unfold pairing
  apply integral_congr_ae
  filter_upwards with z
  rw [point_row]
  simp only [row_probe nd,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact mul_comm ..

private theorem integral_test {u φ : Scalar s} (hu : LocallyIntegrable u volume)
    (hφ : Smooth φ) (cφ : HasCompactSupport φ) : Integrable (fun z => u z * φ z) :=
  WeakExteriorDolbeault.integrable_pair (hu.locallyIntegrableOn univ)
    ⟨hφ,cφ,subset_univ _⟩

theorem pair_probe_deriv {H : Metric s q} (hH : Regular H) (nd : Nonsingular H)
    (m : Fin q) {φ : Scalar s} (hφ : Smooth φ) (cφ : HasCompactSupport φ) (i : Fin s)
    {u : Section s q} (hu : ∀ m, LocallyIntegrable (u m) volume) :
    pairing H (nablaBar i (probe H m φ)) u = (∫ z, u m z * wirtinger false i φ z) -
      ∑ k, ∫ z, u k z * (christoffel H i m k z * φ z) := by
  have hp (z : Z s) : point H (nablaBar i (probe H m φ)) u z =
      u m z * wirtinger false i φ z - ∑ k, u k z * (christoffel H i m k z * φ z) := by
    rw [point_row]
    simp only [row_deriv hH nd _ _ hφ,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    congr 1
    · exact mul_comm ..
    · exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h₁ := integral_test (hu m) (w_smooth hφ false i) (compact_w cφ false i)
  have h₂ (k) := integral_test (hu k) ((connection_smooth H hH nd i m k).mul hφ) cφ.mul_left
  simp only [pairing,hp,integral_sub h₁ (integrable_finset_sum _ (fun k _ => h₂ k)),
    integral_finset_sum _ (fun k _ => h₂ k)]

/-- Testing the Hilbert-adjoint identity on sections having just one
exterior component. This formulation still quantifies over arbitrary
compactly supported smooth sections of the coefficient bundle. -/
def AdjointTests (H : Metric s q) (u w : Forms s q) : Prop :=
  ∀ (K : Faces s) (f : Section s q), Test f → Compact f →
    (∑ i, ∑ J, conj (insertion s i J K) * pairing H (nablaBar i f) (u J)) =
      pairing H f (w K)

theorem weak_of_adjointTests {H : Metric s q} (hH : Regular H) (nd : Nonsingular H)
    {u w : Forms s q} (hu : ∀ J m, LocallyIntegrable (u J m) volume)
    (hw : ∀ J m, LocallyIntegrable (w J m) volume) (ha : AdjointTests H u w) : WeakStar H u w := by
  refine ⟨fun m => hu _ _,fun m => hw _ _,?_⟩
  intro j φ hφ cφ
  obtain ⟨⟨K,m⟩,rfl⟩ := (coding s q).surjective j
  have h := ha K (probe H m φ) (probe_test hH nd m hφ) (probe_compact H m cφ)
  simp only [pair_probe_deriv hH nd m hφ cφ _ (hu _),pair_probe nd] at h
  let d (i : Fin s) (J : Faces s) := ∫ z, u J m z * wirtinger false i φ z
  let t (i : Fin s) (J : Faces s) (l : Fin q) := ∫ z, u J l z * (christoffel H i m l z * φ z)
  let A (i : Fin s) (J : Faces s) := conj (insertion s i J K)
  have lead (i : Fin s) : (∑ j, lift (contraction s) i (coding s q (K,m)) j *
      ∫ z, pack u j z * wirtinger false i φ z) = -∑ J, A i J * d i J := by
    rw [← (coding s q).sum_comp]
    simp [lift,contraction,Fintype.sum_prod_type,ite_mul,pack,A,d]
  have it (i : Fin s) (J : Faces s) (l : Fin q) := integral_test (hu J l)
    ((connection_smooth H hH nd i m l).mul hφ) cφ.mul_left
  have coeff (z : Z s) : zeroOrder (connection H) (pack u) (coding s q (K,m)) z * φ z =
      -∑ i, ∑ J, ∑ l, A i J * (u J l z * (christoffel H i m l z * φ z)) := by
    unfold zeroOrder
    rw [← (coding s q).sum_comp]
    simp only [connection,pack,Equiv.symm_apply_apply,Fintype.sum_prod_type,Finset.sum_mul]
    calc
      _ = ∑ J, ∑ i, ∑ l, -(A i J * (u J l z * (christoffel H i m l z * φ z))) := by
        apply Finset.sum_congr rfl; intro J _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro l _
        simp [A,contraction]; ring
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_neg_distrib]
  have corr : (∫ z, zeroOrder (connection H) (pack u) (coding s q (K,m)) z * φ z) =
      -∑ i, ∑ J, A i J * ∑ l, t i J l := by
    simp only [coeff,integral_neg,t,Finset.mul_sum]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun J _ =>
      integrable_finset_sum _ (fun l _ => (it i J l).const_mul (A i J))))]
    simp_rw [integral_finset_sum _ (fun J _ => integrable_finset_sum _ (fun l _ => (it _ J l).const_mul (A _ J))),
      integral_finset_sum _ (fun l _ => (it _ _ l).const_mul (A _ _)),integral_const_mul]
  simp_rw [lead]
  rw [Finset.sum_neg_distrib,corr]
  simp only [pack,Equiv.symm_apply_apply]
  change (∑ i, ∑ J, A i J * (d i J - ∑ l, t i J l)) = _ at h
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  linear_combination -h

def totalPair (H : Metric s q) (f u : Forms s q) := ∑ J, pairing H (f J) (u J)

def fullAdjointTests (H : Metric s q) (u w : Forms s q) : Prop :=
  ∀ f : Forms s q, (∀ J, Test (f J)) → (∀ J, Compact (f J)) →
    totalPair H (MatrixExteriorBochner.dbar f) u = totalPair H f w

private def faceOnly (K : Faces s) (f : Section s q) : Forms s q :=
  fun J => if J=K then f else 0

private theorem point_integrable_local {H : Metric s q} (hH : Regular H) {f u : Section s q}
    (hf : Test f) (cf : Compact f) (hu : ∀ k, LocallyIntegrable (u k) volume) :
    Integrable (point H f u) := by
  apply integrable_finset_sum _; intro m _
  apply integrable_finset_sum _; intro l _
  have h := integral_test (hu l) (((Complex.conjCLE.contDiff.comp (hf m))).mul (hH m l))
    (((cf m).comp_left (map_zero (starRingEnd ℂ))).mul_right)
  convert h using 1
  ext z
  change conj (f m z) * (H m l z * u l z) = u l z * (conj (f m z) * H m l z)
  ring

private theorem total_single (H : Metric s q) (K : Faces s) (f : Section s q) (u : Forms s q) :
    totalPair H (faceOnly K f) u = pairing H f (u K) := by
  unfold totalPair
  rw [Finset.sum_eq_single K]
  · simp [faceOnly]
  · intro J _ ne; simp [faceOnly,ne,pairing,point]
  · simp

private theorem dbar_single (K : Faces s) (f : Section s q) (J : Faces s) (m : Fin q) (z : Z s) :
    MatrixExteriorBochner.dbar (faceOnly K f) J m z =
      ∑ i, insertion s i J K * wirtinger true i (f m) z := by
  simp only [MatrixExteriorBochner.dbar,combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_eq_single K]
  · simp [insertion,antiDerivative,nablaBar,faceOnly]
  · intro J' _ ne
    change _ * wirtinger true i ((faceOnly K f J') m) z = 0
    rw [faceOnly,if_neg ne]
    change _ * ((2:ℂ)⁻¹ * (fderiv ℝ (fun _ : Z s => (0:ℂ)) z _ + _*fderiv ℝ (fun _ : Z s => (0:ℂ)) z _)) = 0
    simp
  · simp

theorem tests_of_full {H : Metric s q} (hH : Regular H) {u w : Forms s q}
    (hu : ∀ J m, LocallyIntegrable (u J m) volume) (ha : fullAdjointTests H u w) : AdjointTests H u w := by
  intro K f hf cf
  have a (J) : Test (faceOnly K f J) := by
    by_cases h : J=K
    · simpa [faceOnly,h] using hf
    · simp only [faceOnly,if_neg h]; exact fun _ => contDiff_const
  have b (J) : Compact (faceOnly K f J) := by
    by_cases h : J=K
    · simpa [faceOnly,h] using cf
    · simp only [faceOnly,if_neg h]; exact fun _ => HasCompactSupport.zero
  have hr := ha (faceOnly K f) a b
  rw [total_single] at hr
  rw [←hr]
  unfold totalPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro J _
  have ints (i : Fin s) := (point_integrable_local hH (bar_smooth i hf)
    (fun m => compact_w (cf m) true i) (hu J)).const_mul (conj (insertion s i J K))
  have e (z : Z s) :
      point H (MatrixExteriorBochner.dbar (faceOnly K f) J) (u J) z =
        ∑ i, conj (insertion s i J K) * point H (nablaBar i f) (u J) z := by
    simp only [point,dbar_single,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,nablaBar,mul_assoc]
    calc
      _ = ∑ m, ∑ i, ∑ l, conj (insertion s i J K) *
          (conj (wirtinger true i (f m) z) * (H m l z * u J l z)) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  simp only [pairing,e,integral_finset_sum _ (fun i _ => ints i),integral_const_mul]

theorem weak_of_full {H : Metric s q} (hH : Regular H) (nd : Nonsingular H)
    {u w : Forms s q} (hu : ∀ J m, LocallyIntegrable (u J m) volume)
    (hw : ∀ J m, LocallyIntegrable (w J m) volume) (ha : fullAdjointTests H u w) : WeakStar H u w :=
  weak_of_adjointTests hH nd hu hw (tests_of_full hH hu ha)

#print axioms weak_of_full
#print axioms weak_of_adjointTests
end ADMath.ChernAdjointDomain
