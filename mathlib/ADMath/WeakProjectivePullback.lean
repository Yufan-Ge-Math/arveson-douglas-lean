import ADMath.CompactDolbeaultApprox

/-! Distributional pullback in every degree under the actual rational
projective coordinate change, by graph approximation on compact sets. -/
noncomputable section
open Matrix Set Filter MeasureTheory
open scoped ComplexConjugate ContDiff Topology
namespace ADMath.WeakProjectivePullback
open ProjectiveCurvature ProjectiveInvariance ProjectiveCochainSections ExteriorDolbeault
open AlternatingGram SmoothExteriorPullback ProjectiveTransitionGerm ExteriorCoordinates
open ChartTestLimits CompactDolbeaultApprox
variable {s p q : ℕ}

def act (p : ℕ) (T : Z s → Z s) (u : Field s q) (z : Z s) (K : KahlerForm.Face s) (m : Fin q) :=
  if h : K.card=p then ∑ J : Face s p, CompoundJacobian.pull p (jac T z) ⟨K,h⟩ J * u (T z) J.val m else 0

private theorem prod_smooth (g : Fin p → Scalar s) (hg : ∀ b, ChartGreen.Smooth (g b)) (c : Fin q → ℂ)
    (K : KahlerForm.Face s) (m : Fin q) : ChartGreen.Smooth (fun z => product g c z K m) := by
  induction p generalizing K with
  | zero => exact contDiff_const
  | succ p ih =>
    simp only [product,rows,wedge_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,L,LinearMap.coe_mk,
      AddHom.coe_mk,KahlerForm.create]
    apply ContDiff.sum
    intro i _
    apply (w_smooth (hg 0) true i).mul
    by_cases h : i∈K
    · simp only [if_pos h]
      exact contDiff_const.mul (ih (fun b => g b.succ) (fun b => hg b.succ) (K.erase i))
    · simp only [if_neg h]; exact contDiff_const

theorem transported_smooth (p : ℕ) {T : Z s → Z s} (ht : ContDiff ℝ ∞ T) (u : Field s q)
    (hu : ∀ J m, ChartGreen.Smooth (fun z => u z J m)) (K : KahlerForm.Face s) (m : Fin q) :
    ChartGreen.Smooth (fun z => transport p T u z K m) := by
  simp only [transport,block,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply ContDiff.sum
  intro a _
  exact ((hu _ _).comp ht).mul (prod_smooth _ (fun b => (coord_smooth a.1 b).comp ht) _ K m)

def minor (T : Z s → Z s) (K J : Face s p) (z : Z s) : ℂ :=
  product (fun b => coord J b ∘ T) (fun _ : Fin 1 => 1) z K.val 0

theorem minor_smooth {T : Z s → Z s} (ht : ContDiff ℝ ∞ T) (K J : Face s p) : ChartGreen.Smooth (minor T K J) :=
  prod_smooth _ (fun b => (coord_smooth J b).comp ht) _ _ _

theorem minor_eq {S T : Z s → Z s} {z : Z s} (e : T =ᶠ[𝓝 z] S) (hT : DifferentiableAt ℂ T z)
    (K J : Face s p) : minor S K J z = CompoundJacobian.pull p (jac T z) K J := by
  have h := product_pull (coord J) (coord_smooth J) (fun _ : Fin 1 => 1) S
    (hT.congr_of_eventuallyEq e.symm) K 0
  have M : jac T z = jac S z := by
    ext i j
    exact congrArg (fun D : Z s →L[ℂ] Z s => D (Pi.single j 1) i) e.fderiv_eq
  simpa only [minor,coord_det,mul_one,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,
    if_true,←M] using h

private theorem sum_limit {ι : Type*} [Fintype ι] (U V : Unitary s)
    {f : ι → ℕ → Scalar s} {g : ι → Scalar s} {a : ι → Scalar s} (ha : ∀ J, Continuous (a J))
    {b : Scalar s} (hb : Continuous b) (cb : HasCompactSupport b)
    (h : ∀ J, AffineJointCore.Small (fun n z => f J n z-g J z)) (mg : ∀ J, MemLp (g J) 2 volume)
    (w : ℕ → Scalar s) (w₀ : Scalar s)
    (ew : ∀ n z, z∈tsupport b → w n z = ∑ J, a J z*f J n (transitionMap U V z))
    (e₀ : ∀ z, z∈tsupport b → w₀ z = ∑ J, a J z*g J (transitionMap U V z)) :
    Tendsto (fun n => ∫ z, w n z*b z) atTop (𝓝 (∫ z, w₀ z*b z)) := by
  let T := transitionMap U V
  have mf (J n) : MemLp (f J n) 2 volume := by
    have m := ((h J).mem n).add (mg J)
    change MemLp ((f J n-g J)+g J) 2 volume at m
    simpa only [sub_add_cancel] using m
  have integral_eq (w : Scalar s) (u : ι → Scalar s) (mu : ∀ J, MemLp (u J) 2 volume)
      (eq : ∀ z, z∈tsupport b → w z = ∑ J, a J z*u J (T z)) :
      (∫ z, w z*b z) = ∑ J, ∫ z, u J (T z)*(a J z*b z) := by
    have pt (z) : w z*b z = ∑ J, u J (T z)*(a J z*b z) := by
      by_cases hz : z∈tsupport b
      · rw [eq z hz,Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      · simp [image_eq_zero_of_nmem_tsupport hz]
    simp_rw [pt]
    exact integral_finset_sum _ (fun J _ => pair_integrable U V (mu J) ((ha J).mul hb) cb.mul_left)
  simp_rw [integral_eq _ _ (fun J => mf J _) (ew _),integral_eq _ _ mg e₀]
  exact tendsto_finset_sum _ fun J _ => pair_limit U V (h J) (mg J) ((ha J).mul hb) cb.mul_left

theorem weak (p : ℕ) (U V : Unitary s) {u v : Field s q} (h : WeakExteriorDolbeault.HasWeakOn univ u v)
    (u2 : LocalSquare u) (v2 : LocalSquare v)
    (lhsLoc : WeakExteriorDolbeault.Loc (overlapSet U V) (act p (transitionMap U V) u))
    (rhsLoc : WeakExteriorDolbeault.Loc (overlapSet U V) (act (p+1) (transitionMap U V) v)) :
    WeakExteriorDolbeault.HasWeakOn (overlapSet U V) (act p (transitionMap U V) u)
      (act (p+1) (transitionMap U V) v) := by
  let T := transitionMap U V
  refine ⟨lhsLoc,rhsLoc,?_⟩
  intro K m ψ hψ
  by_cases kp : K.card=p+1
  · let KK : Face s (p+1) := ⟨K,kp⟩
    obtain ⟨S,rS,ex⟩ := compact_extension U V hψ.2.1 hψ.2.2
    have sc : IsCompact (S '' tsupport ψ) := hψ.2.1.image rS.continuous
    obtain ⟨a,b,f,ag,rf,af,bf,ma,mb⟩ := localized h u2 v2 sc
    have g (z) (hz : z∈tsupport ψ) : a (T z) = u (T z) ∧ b (T z) = v (T z) := by
      apply ag
      exact ⟨z,hz,(ex z hz).self_of_nhds.symm⟩
    have ho (z) (hz : z∈tsupport ψ) : DifferentiableAt ℂ T z := transition_hol U V (hψ.2.2 hz)
    have hs (z) (hz : z∈tsupport ψ) : DifferentiableAt ℂ S z := (ho z hz).congr_of_eventuallyEq (ex z hz).symm
    let F (n : ℕ) := transport p S (f n)
    have strong (n) := (WeakExteriorDolbeault.of_smooth (transported_smooth p rS (f n) (rf n)) (overlapSet U V)).test K m ψ hψ
    have component (i : Fin s) (hi : i∈K) :
        Tendsto (fun n => WeakExteriorDolbeault.Pair (fun z => F n z (K.erase i) m) (wirtinger true i ψ))
        atTop (𝓝 (WeakExteriorDolbeault.Pair (fun z => act p T u z (K.erase i) m) (wirtinger true i ψ))) := by
      let J : Face s p := ⟨K.erase i,by rw [Finset.card_erase_of_mem hi,kp,Nat.succ_sub_one]⟩
      have sb : tsupport (wirtinger true i ψ) ⊆ tsupport ψ :=
        (WeakExteriorDolbeault.derivative_test (U:=tsupport ψ) ⟨hψ.1,hψ.2.1,subset_rfl⟩ i).2.2
      apply sum_limit U V (a:=fun L : Face s p => minor S J L) (fun L => (minor_smooth rS J L).continuous)
        (w_smooth hψ.1 true i).continuous (ChartGreen.compact_w hψ.2.1 true i)
        (fun L => af L.val m) (fun L => ma L.val m)
      · intro n z hz
        have e := ex z (sb hz)
        change transport p S (f n) z J.val m = _
        rw [values p S (f n) (hs z (sb hz)) J m,←e.self_of_nhds]
        apply Finset.sum_congr rfl
        intro L _
        rw [minor_eq (Filter.EventuallyEq.rfl : S =ᶠ[𝓝 z] S) (hs z (sb hz))]
      · intro z hz
        change act p T u z J.val m = _
        simp only [act,dif_pos J.property]
        apply Finset.sum_congr rfl
        intro L _
        rw [minor_eq (ex z (sb hz)) (ho z (sb hz)),(g z (sb hz)).1]
    have lv (i : Fin s) : Tendsto (fun n => WeakExteriorDolbeault.incidence i K *
          WeakExteriorDolbeault.Pair (fun z => F n z (K.erase i) m) (wirtinger true i ψ)) atTop
        (𝓝 (WeakExteriorDolbeault.incidence i K * WeakExteriorDolbeault.Pair
          (fun z => act p T u z (K.erase i) m) (wirtinger true i ψ))) := by
      by_cases hi : i∈K
      · exact (component i hi).const_mul _
      · simp [WeakExteriorDolbeault.incidence,hi]
    have rv : Tendsto (fun n => WeakExteriorDolbeault.Pair (fun z => dbar (F n) z K m) ψ) atTop
        (𝓝 (WeakExteriorDolbeault.Pair (fun z => act (p+1) T v z K m) ψ)) := by
      apply sum_limit U V (a:=fun J : Face s (p+1) => minor S KK J) (fun J => (minor_smooth rS KK J).continuous)
        hψ.1.continuous hψ.2.1 (fun J => bf J.val m) (fun J => mb J.val m)
      · intro n z hz
        change dbar (transport p S (f n)) z KK.val m = _
        rw [SmoothExteriorPullback.natural p (f n) (rf n) rS (hs z hz) KK m,←(ex z hz).self_of_nhds]
        apply Finset.sum_congr rfl
        intro J _
        rw [minor_eq (Filter.EventuallyEq.rfl : S =ᶠ[𝓝 z] S) (hs z hz)]
      · intro z hz
        change act (p+1) T v z KK.val m = _
        simp only [act,dif_pos KK.property]
        apply Finset.sum_congr rfl
        intro J _
        rw [minor_eq (ex z hz) (ho z hz),(g z hz).2]
    have all := tendsto_finset_sum Finset.univ (fun i _ => lv i)
    exact tendsto_nhds_unique all (rv.neg.congr (fun n => (strong n).symm))
  · have right : (fun z => act (p+1) T v z K m) = 0 := by funext z; simp [act,kp]
    rw [right]
    simp only [WeakExteriorDolbeault.Pair,Pi.zero_apply,zero_mul,integral_zero,neg_zero]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i∈K
    · have ne : (K.erase i).card ≠ p := fun eq => kp ((Finset.card_erase_add_one hi).symm.trans (by rw [eq]))
      simp [act,ne]
    · simp [WeakExteriorDolbeault.incidence,hi]

#print axioms weak
end ADMath.WeakProjectivePullback
