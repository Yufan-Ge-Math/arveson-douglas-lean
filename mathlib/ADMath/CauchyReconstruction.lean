import ADMath.WienerHolomorphic
import ADMath.CauchyRestriction
import Mathlib.Topology.ContinuousMap.Compact

/-! Recovery of a holomorphic function from its iterated Cauchy coefficients. -/
noncomputable section
open Complex Metric Set Filter Topology
open scoped BigOperators Real NNReal
namespace ADMath.CauchyReconstruction
open WienerCones CauchyRestriction WienerHolomorphic

abbrev Circle (R : ℝ) := sphere (0:ℂ) R
abbrev Torus {s : ℕ} (R : Fin s → ℝ) := (l : Fin s) → Circle (R l)

private def prolong {R : ℝ} (f : C(Circle R,ℂ)) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ sphere (0:ℂ) R then f ⟨z,hz⟩ else 0

private theorem prolong_coe {R : ℝ} (f : C(Circle R,ℂ)) (z : Circle R) :
    prolong f z = f z := by simp [prolong,z.property]

private theorem integralFun_cont {R : ℝ} (hR : 0 < R) (n : ℕ) (f : C(Circle R,ℂ)) :
    ContinuousOn (fun z : ℂ => (z^(n+1))⁻¹ • prolong f z) (sphere 0 R) := by
  apply ContinuousOn.smul
  · apply ContinuousOn.inv₀ (continuousOn_id.pow _)
    intro z hz
    apply pow_ne_zero
    intro hz0
    change z = 0 at hz0
    subst z
    simp [mem_sphere, hR.ne'] at hz
    exact hR.ne hz
  · rw [continuousOn_iff_continuous_restrict]
    exact f.continuous.congr (fun z => (prolong_coe f z).symm)

private theorem coefficient_congr {R : ℝ} (hR : 0 < R) (n : ℕ) {f g : ℂ → ℂ}
    (h : ∀ z : Circle R, f z = g z) : coefficient₁ R n f = coefficient₁ R n g := by
  unfold coefficient₁
  congr 1
  apply circleIntegral.integral_congr hR.le
  intro z hz
  dsimp only
  rw [show f z = g z from h ⟨z,hz⟩]

/-- A Cauchy coefficient is a bounded linear functional on the continuous
boundary traces. It can therefore pass through uniformly convergent series. -/
def circleCoeffCLM {R : ℝ} (hR : 0 < R) (n : ℕ) : C(Circle R,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => coefficient₁ R n (prolong f)
      map_add' := fun f g => by
        have h := coefficient_congr hR n (f := prolong (f+g))
          (g := fun z => prolong f z + prolong g z) (by intro z; simp [prolong_coe])
        rw [h]
        unfold coefficient₁
        simp only [smul_add]
        rw [circleIntegral.integral_add ((integralFun_cont hR n f).circleIntegrable hR.le)
          ((integralFun_cont hR n g).circleIntegrable hR.le), smul_add]
      map_smul' := fun c f => by
        have h := coefficient_congr hR n (f := prolong (c • f))
          (g := fun z => c • prolong f z) (by intro z; simp [prolong_coe])
        rw [h]
        unfold coefficient₁
        simp only [RingHom.id_apply]
        simp_rw [smul_comm _ c, circleIntegral.integral_smul]
        exact smul_comm _ _ _ }
    (1/R^n) (fun f => by
      apply (coefficient₁_bound hR n _ (fun z hz => ?_)).trans_eq
      · rw [div_mul_eq_mul_div,one_mul]
      · have hz' : z ∈ sphere (0:ℂ) R := by simpa [mem_sphere,dist_zero_right] using hz
        exact (prolong_coe f ⟨z,hz'⟩) ▸ f.norm_coe_le_norm ⟨z,hz'⟩)

theorem circleCoeffCLM_trace {R : ℝ} (hR : 0 < R) (n : ℕ) (f : ℂ → ℂ)
    (u : C(Circle R,ℂ)) (h : ∀ w : Circle R, u w = f w) :
    circleCoeffCLM hR n u = coefficient₁ R n f :=
  coefficient_congr hR n fun w => (prolong_coe u w).trans (h w)

theorem coefficient₁_hasSum {R : ℝ} (hR : 0 < R) (f : ℂ → ℂ)
    (hd : DifferentiableOn ℂ f (closedBall 0 R)) {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun n : ℕ => coefficient₁ R n f * z ^ n) (f z) := by
  let RR : ℝ≥0 := ⟨R,hR.le⟩
  have hz' : z ∈ EMetric.ball (0:ℂ) (RR : ENNReal) := by
    simpa [RR, ← Metric.emetric_ball_nnreal, mem_ball, dist_zero_right] using hz
  have hf := (hd.hasFPowerSeriesOnBall (R := RR) (by exact_mod_cast hR)).hasSum hz'
  convert hf using 1
  · funext n
    unfold cauchyPowerSeries coefficient₁
    rw [ContinuousMultilinearMap.mkPiRing_apply]
    simp only [Fin.prod_const, Finset.card_fin,sub_zero, smul_eq_mul]
    simp [RR, pow_succ, mul_assoc, mul_left_comm, mul_comm]
  · simp

def torusPoint {s : ℕ} {R : Fin s → ℝ} (u : Torus R) : Chart s := fun j => u j

theorem coefficient_param_cont {s : ℕ} {P : Type*} [TopologicalSpace P]
    (R : Fin s → ℝ) (hR : ∀ j, 0 < R j) (a : Exp s) (f : P → Chart s → ℂ)
    (hc : Continuous (fun p : P × Torus R => f p.1 (torusPoint p.2))) :
    Continuous (fun p => coefficient R a (f p)) := by
  induction s generalizing P with
  | zero =>
    let u : Torus R := fun i => Fin.elim0 i
    have H := hc.comp (continuous_id.prodMk (continuous_const (y := u)))
    have eqp : torusPoint u = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simpa [coefficient,Function.comp_def,eqp] using H
  | succ s ih =>
    let R' := fun j : Fin s => R j.succ
    let g (p : P × Circle (R 0)) (z : Chart s) := f p.1 (Fin.cons (p.2:ℂ) z)
    let join : (P × Circle (R 0)) × Torus R' → P × Torus R :=
      fun v => (v.1.1, Fin.cons v.1.2 v.2)
    have hjoin : Continuous join := by
      apply Continuous.prodMk (by fun_prop)
      apply continuous_pi
      intro l
      refine Fin.cases ?_ (fun k => ?_) l
      · change Continuous (fun v : (P × Circle (R 0)) × Torus R' => v.1.2)
        fun_prop
      · change Continuous (fun v : (P × Circle (R 0)) × Torus R' => v.2 k)
        fun_prop
    have hc' : Continuous (fun p : (P × Circle (R 0)) × Torus R' => g p.1 (torusPoint p.2)) := by
      convert hc.comp hjoin using 1
      funext p
      change f p.1.1 (Fin.cons (p.1.2:ℂ) (torusPoint p.2)) = f p.1.1 (torusPoint (join p).2)
      congr 1
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp [torusPoint, join]
    let F : C(P × Circle (R 0),ℂ) :=
      ⟨fun p => coefficient R' (fun j => a j.succ) (g p),
        ih R' (fun j => hR j.succ) _ g hc'⟩
    have H := (circleCoeffCLM (hR 0) (a 0)).continuous.comp F.curry.continuous
    apply H.congr
    intro p
    apply circleCoeffCLM_trace
    intro w
    rfl

def box {s : ℕ} (R : Fin s → ℝ) : Set (Chart s) := {z | ∀ l, ‖z l‖ ≤ R l}

private theorem character_bound {s : ℕ} (a : Exp s) (R : Fin s → ℝ) {z : Chart s}
    (hz : z ∈ box R) : ‖character a z‖ ≤ ∏ j, R j ^ a j := by
  rw [character,norm_prod]
  exact Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _)

private theorem term_major {s : ℕ} (ρ : Fin s → ℝ) (hr : ∀ j, 0 < ρ j)
    (f : Chart s → ℂ) {M : ℝ}
    (hm : ∀ w, (∀ j, ‖w j‖ = 2*ρ j) → ‖f w‖ ≤ M) (a : Exp s)
    {z : Chart s} (hz : z ∈ box ρ) :
    ‖coefficient (fun i => 2*ρ i) a f * character a z‖ ≤ M * majorant a := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (character_bound a ρ hz) (norm_nonneg _)).trans
    (half_radius_bound ρ hr f hm a)

private def unzip (s : ℕ) : Exp (s+1) ≃ ℕ × Exp s where
  toFun a := (a 0, fun j => a j.succ)
  invFun b := Fin.cons b.1 b.2
  left_inv a := by funext j; refine Fin.cases ?_ (fun l => ?_) j <;> simp
  right_inv a := by simp

private theorem cons_diff {s : ℕ} (w : ℂ) : Differentiable ℂ (fun z : Chart s => (Fin.cons w z : Chart (s+1))) := by
  apply differentiable_pi.2
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simpa using (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin s => ℂ) i)

private theorem cons_diff_first {s : ℕ} (z : Chart s) : Differentiable ℂ (fun w : ℂ => (Fin.cons w z : Chart (s+1))) := by
  apply differentiable_pi.2
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simp

set_option maxHeartbeats 1000000 in
/-- In any finite complex dimension the iterated Cauchy integrals
give the original function on the closed half-polydisc. The proof
uses finite-dimensional induction and continuity in the outer circle
parameter before interchanging the coefficient functional with the sum. -/
theorem reconstruct {s : ℕ} (ρ : Fin s → ℝ) (hr : ∀ l, 0 < ρ l) (f : Chart s → ℂ)
    (hd : DifferentiableOn ℂ f (box (fun i => 2*ρ i))) {M : ℝ}
    (bound : ∀ w, (∀ i, ‖w i‖ = 2*ρ i) → ‖f w‖ ≤ M)
    (z : Chart s) (hz : z ∈ box ρ) :
    HasSum (fun a : Exp s => coefficient (fun i => 2*ρ i) a f * character a z) (f z) := by
  induction s with
  | zero =>
    have heq : z = Fin.elim0 := funext (fun i => Fin.elim0 i)
    convert hasSum_fintype (fun a : Exp 0 => coefficient (fun i => 2*ρ i) a f * character a z) using 1
    simp [heq,character,coefficient,Exp]
  | succ s ih =>
    let R := 2 * ρ 0
    have hR : 0 < R := mul_pos two_pos (hr 0)
    let tail := fun j : Fin s => ρ j.succ
    let y := fun j : Fin s => z j.succ
    have hy : y ∈ box tail := fun j => hz j.succ
    have hzR : ‖z 0‖ < R := (hz 0).trans_lt (by dsimp [R]; linarith [hr 0])
    let g (w : ℂ) (v : Chart s) := f (Fin.cons w v)
    have maps (w : Circle R) : Set.MapsTo (Fin.cons (w:ℂ)) (box (fun j => 2*tail j))
        (box (fun j => 2*ρ j)) := by
      intro v hv
      change ∀ j, ‖(Fin.cons (w:ℂ) v : Chart (s+1)) j‖ ≤ 2*ρ j
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · change ‖(w:ℂ)‖ ≤ R
        exact (show ‖(w:ℂ)‖ = R by simpa only [mem_sphere,dist_zero_right] using w.property).le
      · exact hv j
    have gDiff (w : Circle R) : DifferentiableOn ℂ (g w) (box (fun j => 2*tail j)) :=
      hd.comp (cons_diff (w:ℂ)).differentiableOn (maps w)
    have gBound (w : Circle R) : ∀ v, (∀ j, ‖v j‖ = 2*tail j) → ‖g w v‖ ≤ M := by
      intro v hv
      apply bound; refine Fin.forall_fin_succ.mpr ⟨?_, fun j => by simpa using hv j⟩
      simp [R]
    have joint : Continuous (fun v : Circle R × Torus (fun j => 2*tail j) =>
        g v.1 (torusPoint v.2)) := by
      apply hd.continuousOn.comp_continuous
        (f := fun v : Circle R × Torus (fun j => 2*tail j) => (Fin.cons (v.1:ℂ) (torusPoint v.2) : Chart (s+1)))
      · apply continuous_pi
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa using (continuous_subtype_val.comp (continuous_fst : Continuous (fun v : Circle R × Torus (fun j => 2*tail j) => v.1)))
        · change Continuous (fun v : Circle R × Torus (fun j => 2*tail j) => (v.2 i : ℂ))
          fun_prop
      · exact fun v => maps v.1 (fun j => le_of_eq (by simp [torusPoint]))
    let A (a : Exp s) : C(Circle R,ℂ) :=
      ⟨fun w => coefficient (fun j => 2*tail j) a (g w),
        coefficient_param_cont _ (fun l => mul_pos two_pos (hr l.succ)) a _ joint⟩
    let summand (a : Exp s) : C(Circle R,ℂ) := character a y • A a
    have sc (a : Exp s) (w : Circle R) : summand a w =
        coefficient (fun j => 2*tail j) a (g w) * character a y := mul_comm _ _
    have sm : Summable (fun a => ‖summand a‖) := by
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((geometric_mass s).summable.mul_left M)
      intro a
      obtain ⟨w⟩ : Nonempty (Circle R) := by
        refine ⟨⟨(R:ℂ), ?_⟩⟩
        simp [mem_sphere,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,hR.le]
      have hM := term_major tail (fun l => hr l.succ) (g w) (gBound w) a hy
      apply (ContinuousMap.norm_le _ ((norm_nonneg _).trans hM)).2
      intro w; rw [sc]; exact term_major tail (fun l => hr l.succ) (g w) (gBound w) a hy
    let F := ∑' a, summand a
    have trace (w : Circle R) : F w = g w y := by
      have HE := (sm.of_norm.hasSum.map (ContinuousMap.evalCLM ℂ w) (ContinuousMap.evalCLM ℂ w).continuous)
      change HasSum (fun a => summand a w) (F w) at HE
      simp_rw [sc] at HE
      exact HE.unique (ih tail (fun l => hr l.succ) _ (gDiff w) (gBound w) y hy)
    let vals (p : ℕ × Exp s) :=
      coefficient₁ R p.1 (fun w => coefficient (fun j => 2*tail j) p.2 (g w)) *
        ((z 0)^p.1 * character p.2 y)
    have rows (k : ℕ) : HasSum (fun a => vals (k,a)) (coefficient₁ R k (fun w => g w y) * (z 0)^k) := by
      let L := circleCoeffCLM hR k
      have he := sm.of_norm.hasSum.map L L.continuous
      change HasSum (fun a => L (summand a)) (L F) at he
      have hL : L F = coefficient₁ R k (fun w => g w y) := circleCoeffCLM_trace hR k _ F trace
      rw [hL] at he
      convert he.mul_right ((z 0)^k) using 1
      funext a
      have ha : L (A a) = coefficient₁ R k (fun w => coefficient (fun j => 2*tail j) a (g w)) :=
        circleCoeffCLM_trace hR k _ (A a) (fun _ => rfl)
      simp only [vals,summand, map_smul, ha, smul_eq_mul]
      ring
    have outerDiff : DifferentiableOn ℂ (fun w => g w y) (closedBall 0 R) := by
      apply hd.comp (cons_diff_first y).differentiableOn
      intro w hw
      change ∀ j, ‖(Fin.cons w y : Chart (s+1)) j‖ ≤ 2*ρ j
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · change ‖w‖ ≤ R
        simpa only [mem_closedBall,dist_zero_right] using hw
      · change ‖z j.succ‖ ≤ 2*ρ j.succ
        linarith [hz j.succ,hr j.succ]
    have houter := coefficient₁_hasSum hR _ outerDiff hzR
    have hterms : (fun a : Exp (s+1) => coefficient (fun i => 2*ρ i) a f * character a z) =
        fun a => vals (unzip s a) := by
      funext a
      change coefficient₁ R (a 0) (fun w => coefficient (fun j => 2*tail j)
        (fun j => a j.succ) (g w)) * (∏ j, z j ^ a j) = _ * _
      congr 1
      exact Fin.prod_univ_succ _
    have summ : Summable (fun a : Exp (s+1) => coefficient (fun i => 2*ρ i) a f * character a z) :=
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => term_major ρ hr f bound a hz)
        ((geometric_mass _).summable.mul_left M)).of_norm
    rw [hterms] at summ ⊢
    have psumm : Summable vals := ((unzip s).summable_iff).1 summ
    have hval := psumm.hasSum.prod_fiberwise rows
    have outer := hval.unique houter
    rw [show g (z 0) y = f z by
      exact congrArg f (Fin.cons_self_tail z)] at outer
    have ps : HasSum vals (f z) := outer ▸ psumm.hasSum
    exact (Equiv.hasSum_iff (unzip s)).2 ps

/-- A bounded holomorphic vector on the doubled closed polydisc restricts to an
actual Wiener vector. Only its distinguished-boundary sup norm enters the bound. -/
theorem exists_restriction {s r : ℕ} (ρ : Fin s → ℝ) (κ : Fin r → ℝ)
    (hr : ∀ l, 0 < ρ l) (hk : ∀ j, 0 < κ j) (f : Chart s → Fin r → ℂ)
    (hd : DifferentiableOn ℂ f (box (fun i => 2*ρ i))) {M : ℝ}
    (bound : ∀ w, (∀ i, ‖w i‖ = 2*ρ i) → ‖f w‖ ≤ M) :
    ∃ u : WienerCones.One (Index s r), (∀ z ∈ openPolydisc ρ, evaluate ρ κ u z = f z) ∧
      ‖u‖ ≤ (2^s * ∑ j, κ j) * M := by
  classical
  let raw (i : Index s r) := coefficient (fun l => 2*ρ l) i.1 (fun z => f z i.2)
  let v (i : Index s r) := raw i * (weight ρ κ i : ℂ)
  have boundj (j : Fin r) (w : Chart s) (hw : ∀ l, ‖w l‖ = 2*ρ l) : ‖f w j‖ ≤ M :=
    (norm_le_pi_norm (f w) j).trans (bound w hw)
  have hm : 0 ≤ M := (norm_nonneg _).trans (bound (fun l => ((2*ρ l : ℝ) : ℂ))
    (fun l => by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos two_pos (hr l))]))
  have major (i : Index s r) : ‖v i‖ ≤ (M * majorant i.1) * κ i.2 := by
    rw [show ‖v i‖ = ‖raw i‖ * weight ρ κ i by
      simp [v,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos hr hk i)]]
    unfold weight
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (half_radius_bound ρ hr _ (boundj i.2) i.1) (hk i.2).le
  have h₁ := (geometric_mass s).mul_left M
  have h₂ := hasSum_fintype κ
  have mass := h₁.mul h₂ (h₁.summable.mul_of_nonneg h₂.summable
    (fun a => mul_nonneg hm (Finset.prod_nonneg (fun l _ => by positivity))) (fun j => (hk j).le))
  have hv := Summable.of_nonneg_of_le (fun i => norm_nonneg (v i)) major mass.summable
  have mem : Memℓp v 1 := (memℓp_gen_iff (p := 1) (by simp)).2 (by simpa using hv)
  let u : WienerCones.One (Index s r) := ⟨v,mem⟩
  refine ⟨u, ?_, ?_⟩
  · intro z hz
    have hzn : ‖normalize ρ z‖ ≤ 1 := (show ‖normalize ρ z‖ < 1 from hz).le
    have hzbox : z ∈ box ρ := by
      intro l
      have hl := (norm_le_pi_norm (normalize ρ z) l).trans hzn
      change ‖z l / (ρ l : ℂ)‖ ≤ 1 at hl
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr l),div_le_one (hr l)] at hl
      exact hl
    funext j
    have hs := (reconstruct ρ hr (fun w => f w j) (differentiableOn_pi.mp hd j)
      (boundj j) z hzbox).tsum_eq
    unfold evaluate unitEval
    rw [(summable_terms u j hzn).tsum_prod]
    simp only [term,tsum_fintype,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [← tsum_div_const, ← hs]
    apply tsum_congr
    intro a
    change (raw (a,j) * (weight ρ κ (a,j) : ℂ)) * character a (normalize ρ z) / (κ j : ℂ) = raw (a,j) * character a z
    have hp : (∏ l, (ρ l : ℂ)^a l) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun l _ =>
      pow_ne_zero _ (by exact_mod_cast (hr l).ne'))
    have hp' : (κ j : ℂ) ≠ 0 := by exact_mod_cast (hk j).ne'
    simp only [WienerHolomorphic.normalize,character,weight,Complex.ofReal_mul,Complex.ofReal_prod,
      Complex.ofReal_pow,div_pow,Finset.prod_div_distrib]
    field_simp; ring
  · rw [WienerCones.norm_one]
    exact (hv.tsum_le_tsum major mass.summable).trans_eq (mass.tsum_eq.trans (by ring))

#print axioms coefficient₁_hasSum
#print axioms coefficient_param_cont
#print axioms reconstruct
#print axioms exists_restriction
end ADMath.CauchyReconstruction
