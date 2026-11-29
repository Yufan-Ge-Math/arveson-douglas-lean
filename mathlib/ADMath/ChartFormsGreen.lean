import ADMath.ChartChernAdjoint
import ADMath.KahlerForm

/-! Affine Dolbeault Green identity on finite form arrays. Distinct, variable
Gram matrices are allowed in consecutive degrees. The constant symbol is
specialized to left exterior multiplication in increasing-index coordinates. -/
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate
namespace ADMath.ChartFormsGreen
open ProjectiveCurvature ChartGreen
variable {s a c q : ℕ}

abbrev Symbol (s a c : ℕ) := Fin s → Fin c → Fin a → ℂ

def firstOrder (L : Symbol s a c) (f : Section s a) (v : Fin c) (z : Z s) : ℂ :=
  ∑ i, ∑ u, L i v u * wirtinger true i (f u) z

def dualSymbol (L : Symbol s a c) (G : KahlerChern.Metric s c) (ρ : Scalar s) (g : Section s c)
    (i : Fin s) (u : Fin a) (z : Z s) : ℂ :=
  ∑ v, conj (L i v u) * mass G ρ g v z

def dualDivergence (L : Symbol s a c) (G : KahlerChern.Metric s c) (ρ : Scalar s) (g : Section s c)
    (u : Fin a) (z : Z s) : ℂ :=
  -∑ i, wirtinger false i (dualSymbol L G ρ g i u) z

/-- The first-order coordinate symbol and its adjoint act on dual arrays. -/
theorem pair_firstOrder (L : Symbol s a c) (G : KahlerChern.Metric s c) (ρ : Scalar s)
    (f : Section s a) (g : Section s c) (z : Z s) :
    pair G ρ (firstOrder L f) g z =
      ∑ i, ∑ u, conj (wirtinger true i (f u) z) * dualSymbol L G ρ g i u z := by
  simp only [pair,firstOrder,dualSymbol,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem dualDivergence_green (L : Symbol s a c) {G : KahlerChern.Metric s c} {ρ : Scalar s}
    {f : Section s a} {g : Section s c} (hG : ∀ u v, Smooth (G u v)) (hρ : Smooth ρ)
    (hf : ∀ u, Smooth (f u)) (cf : ∀ u, HasCompactSupport (f u)) (hg : ∀ v, Smooth (g v)) :
    (∫ z, pair G ρ (firstOrder L f) g z) =
      ∫ z, ∑ u, conj (f u z) * dualDivergence L G ρ g u z := by
  have hd (i u) : Smooth (dualSymbol L G ρ g i u) :=
    ContDiff.sum fun v _ => contDiff_const.mul (mass_smooth hG hρ hg v)
  let left (i : Fin s) (u : Fin a) (z : Z s) :=
    conj (wirtinger true i (f u) z) * dualSymbol L G ρ g i u z
  let right (i : Fin s) (u : Fin a) (z : Z s) :=
    conj (f u z) * wirtinger false i (dualSymbol L G ρ g i u) z
  have hl (i u) : Integrable (left i u) :=
    (((Complex.conjCLE.contDiff.comp (w_smooth (hf u) true i)).mul (hd i u)).continuous).integrable_of_hasCompactSupport
      (((compact_w (cf u) true i).comp_left (map_zero _)).mul_right)
  have hr (i u) : Integrable (right i u) :=
    (((Complex.conjCLE.contDiff.comp (hf u)).mul (w_smooth (hd i u) false i)).continuous).integrable_of_hasCompactSupport
      (((cf u).comp_left (map_zero _)).mul_right)
  have green (i u) : (∫ z, left i u z) = -∫ z, right i u z :=
    scalar_green (hf u) (cf u) (hd i u) i
  simp_rw [pair_firstOrder,dualDivergence,mul_neg,Finset.mul_sum,Finset.sum_neg_distrib]
  change (∫ z, ∑ i, ∑ u, left i u z) = ∫ z, -(∑ u, ∑ i, right i u z)
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun u _ => hl i u)),
    integral_neg,integral_finset_sum _ (fun u _ => integrable_finset_sum _ (fun i _ => hr i u))]
  simp_rw [integral_finset_sum _ (fun u _ => hl _ u),integral_finset_sum _ (fun i _ => hr i _),
    green,Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Finset.sum_comm)

def formAdjoint (L : Symbol s a c) (H : KahlerChern.Metric s a) (G : KahlerChern.Metric s c)
    (ρ : Scalar s) (g : Section s c) (u : Fin a) (z : Z s) : ℂ :=
  (ρ z)⁻¹ * ((KahlerChern.matrix H z)⁻¹.mulVec (fun v => dualDivergence L G ρ g v z)) u

theorem mass_formAdjoint (L : Symbol s a c) (H : KahlerChern.Metric s a) (G : KahlerChern.Metric s c)
    (ρ : Scalar s) (g : Section s c) (z : Z s) (u : Fin a) (hρ : ρ z ≠ 0)
    (hH : IsUnit (KahlerChern.matrix H z).det) :
    mass H ρ (formAdjoint L H G ρ g) u z = dualDivergence L G ρ g u z := by
  let A := KahlerChern.matrix H z
  let w := fun u => dualDivergence L G ρ g u z
  have undo : A.mulVec (A⁻¹.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec,A.mul_nonsing_inv hH,Matrix.one_mulVec]
  change ρ z * A.mulVec ((ρ z)⁻¹ • A⁻¹.mulVec w) u = w u
  rw [Matrix.mulVec_smul,undo,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hρ,one_mul]

theorem form_green (L : Symbol s a c) {H : KahlerChern.Metric s a} {G : KahlerChern.Metric s c}
    {ρ : Scalar s} {f : Section s a} {g : Section s c} (hG : ∀ u v, Smooth (G u v))
    (hρ : Smooth ρ) (hpos : ∀ z, ρ z ≠ 0) (hdet : ∀ z, IsUnit (KahlerChern.matrix H z).det)
    (hf : ∀ u, Smooth (f u)) (cf : ∀ u, HasCompactSupport (f u)) (hg : ∀ v, Smooth (g v)) :
    (∫ z, pair G ρ (firstOrder L f) g z) = ∫ z, pair H ρ f (formAdjoint L H G ρ g) z := by
  rw [dualDivergence_green L hG hρ hf cf hg]
  apply integral_congr_ae
  filter_upwards with z
  simp only [pair,mass_formAdjoint L H G ρ g z _ (hpos z) (hdet z)]

/-- Flatten the ordered face and fiber coordinates to one finite vector. -/
abbrev Index (s q : ℕ) := KahlerForm.Face s × Fin q
abbrev rank (s q : ℕ) := Fintype.card (Index s q)
def coding (s q : ℕ) : Index s q ≃ Fin (rank s q) := Fintype.equivFin _

/-- Matrix of left exterior multiplication by the antiholomorphic coordinate
covector, acting identically on the coefficient fiber. All exterior degrees
are included so that a compound Gram matrix may act on the full array. -/
def wedge (s q : ℕ) : Symbol s (rank s q) (rank s q) := fun i v u =>
  let J := (coding s q).symm v
  let K := (coding s q).symm u
  if i ∈ J.1 ∧ J.1.erase i = K.1 ∧ J.2 = K.2 then KahlerForm.sign K.1 i else 0

theorem wedge_action (i : Fin s) (J : KahlerForm.Face s) (u : Fin q)
    (v : Index s q → ℂ) :
    (∑ h, wedge s q i (coding s q (J,u)) h * v ((coding s q).symm h)) =
      KahlerForm.create i (fun K => v (K,u)) J := by
  rw [← (coding s q).sum_comp]
  simp only [wedge,Equiv.symm_apply_apply]
  by_cases hi : i∈J
  · rw [Finset.sum_eq_single (J.erase i,u)]
    · simp [hi,KahlerForm.create]
    · rintro ⟨K,l⟩ _ ne
      have hz : ¬(i∈J ∧ J.erase i = K ∧ u=l) := by
        rintro ⟨_,rfl,rfl⟩
        exact ne rfl
      simp [hz]
    · simp
  · simp [hi,KahlerForm.create]

theorem dbar_formula (f : Section s (rank s q)) (J : KahlerForm.Face s) (u : Fin q) (z : Z s) :
    firstOrder (wedge s q) f (coding s q (J,u)) z =
      ∑ i, KahlerForm.create i (fun K => wirtinger true i (f (coding s q (K,u))) z) J := by
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Equiv.apply_symm_apply] using
    wedge_action i J u (fun Ku => wirtinger true i (f (coding s q Ku)) z)

#print axioms form_green
#print axioms dbar_formula
end ADMath.ChartFormsGreen
