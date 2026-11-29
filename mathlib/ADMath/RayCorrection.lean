import ADMath.RayMaximalGraph
import ADMath.RayBottomRecovery

/-! Quantitative downward correction in the actual projective Hilbert
spaces, with their concrete distributional graphs and polynomial horizontal
maps. The sole analytical input at this stage is the stated right-inverse
estimate on the closed positive-degree forms. -/
noncomputable section
open Set Filter MeasureTheory MvPolynomial
open scoped Topology NNReal ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayCorrection
open ProjectiveCochainSections ProjectiveCochainTower ProjectiveMeasure ProjectiveInvariance
open RayResolution RayPrecorrection RayUniformRadii RayCochainTower RayChartPair RayGluedIntegral RayHilbertSection
open RayHilbertHorizontal RayMaximalGraph GluedDolbeault ExteriorDolbeault ShrinkingCochains
variable {s : ℕ}

abbrev Family (M : Model s) (V : Unitary s) := (j : ℕ) → j≤s → FrameAt M V j

def selected (M : Model s) (V : Unitary s) : Family M V :=
  fun j hj => frameAt M V j (by omega)

/-- Closed (j+1)-forms at physical syzygy level j+1 admit a primitive
with critical-scale norm bound. The graph is the actual maximal operator. -/
def Solvable (M : Model s) (V : Unitary s) (F : Family M V) (K : ℝ) : Prop :=
  ∀ j (hj : j<s), ∀ u : Space M (F (j+1) hj) (j+1),
    (u,0)∈(ProjectiveMaximal.dbar (j+1) (Order M (j+1)) M.positive (F (j+1) hj).orth).graph →
    ∃ a : Space M (F (j+1) hj) j,
      (a,u)∈(ProjectiveMaximal.dbar j (Order M (j+1)) M.positive (F (j+1) hj).orth).graph ∧
      ‖a‖≤K*M.r*‖u‖

def Same (M : Model s) (V : Unitary s) (j p : ℕ) (F : FrameAt M V j) (u v : Space M F p) : Prop :=
  ∀ᵐ z ∂volume, ∀ J, polynomialMap M V j z (read M F p u z J) = polynomialMap M V j z (read M F p v z J)

set_option maxHeartbeats 1400000 in
theorem descent (M : Model s) (V : Unitary s) (F : Family M V) {K Z : ℝ} (hK : 0≤K) (hZ : 0≤Z)
    (solve : Solvable M V F K) (w : (j : ℕ) → (hj : j≤s) → Space M (F j hj) j)
    (bd : ∀ j (hj : j≤s), ‖w j hj‖ ≤ Z * M.r⁻¹^j)
    (over : ∀ j (hj : j<s), (w j hj.le,d M V j hj.le (F j hj.le) (F (j+1) hj) (j+1) (w (j+1) hj)) ∈
      (ProjectiveMaximal.dbar j (Order M j) M.positive (F j hj.le).orth).graph)
    (top : (w s le_rfl,0)∈(ProjectiveMaximal.dbar s (Order M s) M.positive (F s le_rfl).orth).graph) :
    ∃ u : Space M (F 0 (Nat.zero_le _)) 0,
      (u,0)∈(ProjectiveMaximal.dbar 0 (Order M 0) M.positive (F 0 (Nat.zero_le _)).orth).graph ∧
      Same M V 0 0 (F 0 (Nat.zero_le _)) u (w 0 (Nat.zero_le _)) ∧ ‖u‖ ≤ Z*(1+K)^s := by
  let f := fun j => Z*(1+K)^(s-j)*M.r⁻¹^j
  let P := fun j (hj : j≤s) => ∃ u : Space M (F j hj) j,
    (u,0)∈(ProjectiveMaximal.dbar j (Order M j) M.positive (F j hj).orth).graph ∧ Same M V j j (F j hj) u (w j hj) ∧ ‖u‖≤f j
  have start : P s le_rfl := ⟨w s le_rfl,top,.of_forall (fun _ _ => rfl),by simpa [f] using bd s le_rfl⟩
  have step (j : ℕ) (hj : j<s) (ih : P (j+1) hj) : P j hj.le := by
    obtain ⟨u,closed,same,nb⟩ := ih
    obtain ⟨a,hdu,ca⟩ := solve j hj u closed
    let B := F j hj.le; let C := F (j+1) hj
    let D := fun p => d M V j hj.le B C p
    let new := w j hj.le-D j a
    have de : D (j+1) (w (j+1) hj) = D (j+1) u := by
      apply read_ext M V j (j+1) B
      filter_upwards [d_ae M V j hj.le B C (j+1) (w (j+1) hj),d_ae M V j hj.le B C (j+1) u,same] with z h₁ h₂ e
      intro J
      exact (h₁ J).trans ((e J).symm.trans (h₂ J).symm)
    have vd := d_graph M V j hj.le B C j a u hdu
    have cl := (ProjectiveMaximal.dbar j (Order M j) M.positive B.orth).graph.sub_mem (over j hj) vd
    change (new,D (j+1) (w (j+1) hj) - D (j+1) u) ∈ _ at cl
    rw [de,sub_self] at cl
    refine ⟨new,cl,?_,?_⟩
    · filter_upwards [read_sub M V j j B (w j hj.le) (D j a),d_ae M V j hj.le B C j a] with z hsub hd
      intro J
      change polynomialMap M V j z (read M B j (w j hj.le-D j a) z J) = _
      rw [hsub,hd,map_sub,polynomial_square,sub_zero]
    · have sc : K*M.r*f (j+1) = K*(Z*(1+K)^(s-(j+1))*M.r⁻¹^j) := by
        dsimp only [f]; rw [pow_succ (M.r⁻¹)]; field_simp [M.positive.ne']; ring
      have small := (d_le M V j hj.le B C j a).trans (ca.trans
        (mul_le_mul_of_nonneg_left nb (mul_nonneg hK M.positive.le)))
      rw [sc] at small
      have one : 1≤(1+K)^(s-(j+1)) := one_le_pow₀ (by linarith)
      have base : ‖w j hj.le‖≤ Z*(1+K)^(s-(j+1))*M.r⁻¹^j :=
        (bd j hj.le).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hZ one) (pow_nonneg (inv_nonneg.mpr M.positive.le) _))
      calc
        ‖new‖ ≤ ‖w j hj.le‖ + ‖D j a‖ := norm_sub_le .. 
        _ ≤ _ := add_le_add base small
        _ = f j := by dsimp only [f]; rw [show s-j=(s-(j+1))+1 by omega,pow_succ]; ring
  obtain ⟨u,cl,aug,nb⟩ := Nat.decreasingInduction (motive:=P) step start (Nat.zero_le _)
  exact ⟨u,cl,aug,by simpa [f] using nb⟩

def baseConstant (s : ℕ) (C : ℕ → ℝ) := 1+∑ j∈Finset.range (s+1), |C j|

theorem base_nonneg (s : ℕ) (C : ℕ → ℝ) : 0≤baseConstant s C := by unfold baseConstant; positivity

theorem base_le (s : ℕ) (C : ℕ → ℝ) (j : ℕ) (hj : j≤s) : C j≤baseConstant s C := by
  apply (le_abs_self _).trans
  apply (Finset.single_le_sum (fun i (_ : i∈Finset.range (s+1)) => abs_nonneg (C i))
    (Finset.mem_range.mpr (by omega : j<s+1))).trans
  unfold baseConstant; linarith

set_option maxHeartbeats 1400000 in
/-- A uniform positive-degree estimate in the genuine maximal domains is
the only remaining analytic assumption. The conclusion is the actual
affine weak lift requested by the weighted-division theorem. -/
theorem correct (M : Model s) (rad : Radii s) (F : Mesh s) (f : Family M (CenteredGluing.standard s))
    (h : Poly (s+1)) (hr1 : M.r≤1) {K : ℝ} (hK : 0≤K) (solve : Solvable M (CenteredGluing.standard s) f K)
    (C : ℕ → ℝ) (v : (j : ℕ) → Cochain (ι:=F.points) M.Fiber j)
    (data : ChartData M h (forms (t:=rad.η*M.r) M.rank M.twist (Raw M F v)))
    (layers : ∀ j (hj : j≤s), NormedLayer M rad F (CenteredGluing.standard s) j (f j hj) v h (C j)) :
    Nonempty (WeakWeightedDivision.WeakLiftAt (RayBottomRecovery.generator M) M.D (Order M 0) M.r
      (baseConstant s C*(1+K)^(2*s)) h) := by
  let V := CenteredGluing.standard s
  let field := forms (t:=rad.η*M.r) M.rank M.twist (Raw M F v)
  let mass := ∫ x, descend (SphereLift.valueSq h) x ∂projectiveVolume s
  have nn : 0≤mass := integral_nonneg (ProjectiveLocalIntegral.polynomial_nonneg h)
  let Z := Real.sqrt (baseConstant s C*mass)
  have nz : 0≤Z := Real.sqrt_nonneg _
  have ze : Z^2=baseConstant s C*mass := Real.sq_sqrt (mul_nonneg (base_nonneg s C) nn)
  choose w he using layers
  have rd (j : ℕ) (hj : j≤s) : ∀ᵐ z ∂volume, read M (f j hj) j (w j hj) z=field j V z :=
    datum_read M V j j (f j hj) _ _ (data.2.1 j hj V) (he j hj).1
  have nbd (j : ℕ) (hj : j≤s) : ‖w j hj‖ ≤ Z*M.r⁻¹^j := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg nz (pow_nonneg (inv_nonneg.mpr M.positive.le) _))).mp
    rw [mul_pow,ze]
    have b := (he j hj).2.2
    change ‖w j hj‖^2 ≤ C j/M.r^(2*j)*mass at b
    apply b.trans
    calc
      _ ≤ baseConstant s C / M.r^(2*j)*mass :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (base_le s C j hj) (pow_nonneg M.positive.le _)) nn
      _ = _ := by rw [mul_comm 2 j,pow_mul,div_eq_mul_inv,inv_pow,inv_pow]; ring
  have over j (hj : j<s) := overlap_graph M V j j hj.le (f j hj.le) (f (j+1) hj) (w j hj.le) (w (j+1) hj)
    (field j V) (field (j+1) V) (data.1 j hj.le V) (rd j hj.le) (rd (j+1) hj) (data.2.2.2.1 j hj V)
  have top := top_graph M V s s (f s le_rfl) (w s le_rfl) (field s V) (data.1 s le_rfl V) (rd s le_rfl) (data.2.2.2.2 V)
  obtain ⟨u,closed,same,nb⟩ := descent M V f hK nz solve w nbd over top
  have aug : ∀ᵐ z ∂volume, eval (fun i => vec V z i) h = polynomialMap M V 0 z (bottom M (f 0 (Nat.zero_le _)) u z) (0:Fin 1) := by
    filter_upwards [same,rd 0 (Nat.zero_le _)] with z he hw
    have eq := congrArg (fun a : Form s (M.rank 0) => a ∅ (0:Fin 1)) (data.2.2.1 V z)
    have h0 : polynomialMap M V 0 z (field 0 V z ∅) (0:Fin 1)=eval (fun i => vec V z i) h := by simpa [zeroForm,fiber,field] using eq
    change _ = polynomialMap M V 0 z (read M (f 0 (Nat.zero_le _)) 0 u z ∅) (0:Fin 1)
    rw [he ∅,hw]; exact h0.symm
  have sq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans nb)).mpr nb
  rw [mul_pow,ze,←pow_mul,mul_comm s 2] at sq
  exact ⟨RayBottomRecovery.extract M hr1 (f 0 (Nat.zero_le _)) u h _ closed aug
    (sq.trans_eq (by ring))⟩

#print axioms correct
#print axioms descent
end ADMath.RayCorrection
