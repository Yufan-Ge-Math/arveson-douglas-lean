import ADMath.AffineMaximalDensity
import ADMath.PenalizedWeakGap

/-! Closed densely defined Dolbeault operators with Euclidean exterior
metric and a rectangular variable fiber gauge. The same pointwise left
inverse acts separately on each increasing multi-index. -/
noncomputable section
open Filter Set MeasureTheory Matrix
open scoped Topology ComplexConjugate
namespace ADMath.FlatGaugeMaximal
open ProjectiveCurvature ChartGreen ChartFormsGreen MatrixBochner MatrixExteriorBochner
open ProjectiveFormGreen ProjectiveHilbertGauge ChernWeightedExhaustion FiberGaugeEnergy
variable {s q r : ℕ}

structure Model (s q r : ℕ) where
  G : ChernWeightedExhaustion.Gauge s q r
  L : ChernWeightedExhaustion.Gauge s r q
  continuous_G : ∀ k m, Continuous (G k m)
  continuous_L : ∀ m k, Continuous (L m k)
  left : ChernStrongCore.Left G L

def block (G : ChernWeightedExhaustion.Gauge s q r) (p : ℕ) (z : Z s) :
    Matrix (Cols s r p) (Cols s q p) ℂ := fun j i =>
  let a := (enc s p r).symm j
  let b := (enc s p q).symm i
  if a.1=b.1 then G a.2 b.2 z else 0

theorem block_cont {G : ChernWeightedExhaustion.Gauge s q r} (hG : ∀ k m, Continuous (G k m))
    (p : ℕ) : Continuous (block G p) := by
  apply continuous_pi; intro j; apply continuous_pi; intro i
  by_cases h : ((enc s p r).symm j).1 = ((enc s p q).symm i).1
  · simpa [block,h] using hG ((enc s p r).symm j).2 ((enc s p q).symm i).2
  · simp only [block,if_neg h]; exact continuous_const

theorem act (G : ChernWeightedExhaustion.Gauge s q r) (p : ℕ) (z : Z s)
    (v : EuclideanSpace ℂ (Cols s q p)) (J : AlternatingGram.Face s p) (k : Fin r) :
    lin (block G p z) v (enc s p r (J,k)) = ∑ m, G k m z * v (enc s p q (J,m)) := by
  change ∑ i, block G p z (enc s p r (J,k)) i * v i = _
  rw [← (enc s p q).sum_comp]
  simp [block,Fintype.sum_prod_type,ite_mul]

def gauge (M : Model s q r) (p : ℕ) : WeakGaugeGraph.Gauge s q
    (EuclideanSpace ℂ (Cols s q p)) (EuclideanSpace ℂ (Cols s r p)) where
  encode z := lin (block M.G p z)
  inverse z := lin (block M.L p z)
  continuous_inverse := continuous_lin.comp (block_cont M.continuous_L p)
  left z v := by
    ext i
    obtain ⟨⟨J,m⟩,rfl⟩ := (enc s p q).surjective i
    simp only [act,M.left z (fun l => v (enc s p q (J,l))) m]
  coord := ProjectiveMaximal.component p
  separates a b h := by
    ext i
    obtain ⟨⟨J,m⟩,rfl⟩ := (enc s p q).surjective i
    simpa only [ProjectiveMaximal.component,dif_pos J.property] using h J.val m

abbrev Space (M : Model s q r) (p : ℕ) := WeakGaugeGraph.Space (gauge M p)
def D (M : Model s q r) (p : ℕ) := WeakGaugeGraph.maximal (gauge M p) (gauge M (p+1))

theorem dense (M : Model s q r) (p : ℕ) : Dense ((D M p).domain : Set (Space M p)) :=
  AffineMaximalDensity.dense _ _ (continuous_lin.comp (block_cont M.continuous_G _))
    (continuous_lin.comp (block_cont M.continuous_G _)) rfl rfl

theorem closed (M : Model s q r) (p : ℕ) :
    IsClosed ((D M p).graph : Set (Space M p × Space M (p+1))) := WeakGaugeGraph.closed_maximal ..

theorem square (M : Model s q r) (p : ℕ) {u v} (h : (u,v) ∈ (D M p).graph) :
    (v,0) ∈ (D M (p+1)).graph := WeakGaugeGraph.complex _ _ _ h

def forms (M : Model s q r) {p : ℕ} (u : Space M p) : Forms s q :=
  fun J m z => WeakGaugeGraph.read (gauge M p) u z J m

theorem pure (M : Model s q r) {p : ℕ} (u : Space M p) : PenalizedExteriorGap.homogeneous p (forms M u) := by
  intro J h; funext m z
  simp [forms,WeakGaugeGraph.read,gauge,ProjectiveMaximal.component,h]

theorem locally_integrable (M : Model s q r) {p : ℕ} (u : Space M p) (J m) :
    LocallyIntegrable (forms M u J m) volume :=
  locallyIntegrableOn_univ.mp (WeakGaugeGraph.read_loc (gauge M p) u J m)

theorem field_encoded (M : Model s q r) {p : ℕ} (u : Space M p) :
    ∀ᵐ z, ∀ (J : AlternatingGram.Face s p) (k : Fin r),
      ChernWeightedExhaustion.read M.G (forms M u) J.val k z = u.val z (enc s p r (J,k)) := by
  have h := HilbertGauge.realizes volume (gauge M p).encode (gauge M p).inverse (gauge M p).left u
  filter_upwards [h] with z hz
  intro J k
  rw [←hz]
  change _ = lin (block M.G p z) _ (enc s p r (J,k))
  rw [act]
  simp only [ChernWeightedExhaustion.read,forms,WeakGaugeGraph.read,gauge,
    ProjectiveMaximal.component,dif_pos J.property]
  rfl

theorem weighted (M : Model s q r) {p : ℕ} (u : Space M p) : L2 M.G (forms M u) := by
  intro J k; by_cases h : J.card=p
  · let K : AlternatingGram.Face s p := ⟨J,h⟩
    have mem := (EuclideanSpace.proj (𝕜 := ℂ) (enc s p r (K,k))).comp_memLp u.val
    exact mem.ae_eq ((field_encoded M u).mono fun _ e => (e K k).symm)
  · have eq : ChernWeightedExhaustion.read M.G (forms M u) J k = 0 := by
      funext z; simp [ChernWeightedExhaustion.read,pure M u J h]
    rw [eq]; exact MemLp.zero

end ADMath.FlatGaugeMaximal
