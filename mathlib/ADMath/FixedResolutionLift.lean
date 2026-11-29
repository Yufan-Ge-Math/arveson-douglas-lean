import ADMath.IntrinsicResolution

/-! Transfer of the weighted local lifting estimate to any single
prescribed resolution of the original ideal. -/
noncomputable section
open MvPolynomial
namespace ADMath.FixedResolutionLift
open ResolutionEmbedding ResolutionFamily IntrinsicResolution
open EuclideanDivision WienerBallDivision WienerHolomorphic
open UnitaryResolution MovingTensorNorm ProjectiveMeasure ProjectiveInvariance
variable {d s D : ℕ} {H : ℕ → ℕ}

def coords {I : Ideal (Poly d)} {B B' : Matrices d D H}
    (hB : Resolves I D _ B) (hB' : Resolves I D _ B') :
    (j : ℕ) → Vec (sizes d D H j) ≃ₗ[ℂ] Vec (sizes d D H j)
  | 0 => LinearEquiv.refl _ _
  | j+1 => if hj : j≤d then (exists_frame_change hB hB' j hj).exists.choose else LinearEquiv.refl _ _

theorem coords_tensor {I : Ideal (Poly d)} {B B' : Matrices d D H}
    (hB : Resolves I D _ B) (hB' : Resolves I D _ B') {j : ℕ} (hj : j≤d)
    (c : Vec (sizes d D H (j+1))) :
    assemble (embed B j) c = assemble (embed B' j) (coords hB hB' (j+1) c) := by
  simpa only [coords,dif_pos hj] using (exists_frame_change hB hB' j hj).exists.choose_spec c

theorem coords_mix {I : Ideal (Poly d)} {B B' : Matrices d D H}
    (hB : Resolves I D _ B) (hB' : Resolves I D _ B') {j Q} (hj : j≤d)
    (h : Represents B B' j Q) (c : Vec (sizes d D H (j+1))) :
    mix Q c = coords hB hB' (j+1) c :=
  embed_injective hB' j hj ((reassemble h c).symm.trans (coords_tensor hB hB' hj c))

theorem factors {I : Ideal (Poly d)} {B B' : Matrices d D H}
    (hB : Resolves I D _ B) (hB' : Resolves I D _ B') (j : ℕ) (hj : j≤d) :
    ∃ P Q, ColumnEq B B' j P Q ∧ (∀ c, mix P c = coords hB hB' j c) ∧
      ∀ c, mix Q c = coords hB hB' (j+1) c := by
  cases j with
  | zero =>
    obtain ⟨Q,h⟩ := first hB hB'
    refine ⟨_,_,h,?_,coords_mix hB hB' hj (represents_first h)⟩
    intro c
    funext i
    change (∑ k : Fin 1, (1:ℂ)*c k) = c i
    change Fin 1 at i
    simp [Subsingleton.elim i (0:Fin 1)]
  | succ j =>
    obtain ⟨P,Q,h,rep⟩ := comparison hB hB' j (by omega)
    obtain ⟨T,ht⟩ := next hB hB' (by omega) h
    exact ⟨_,_,ht,coords_mix hB hB' (by omega) rep,coords_mix hB hB' hj (represents_next rep ht)⟩

theorem evaluated {B : Matrices (s+1) D H} (U : Unitary s) (r : ℝ) (j : ℕ)
    (z : Chart s) (c : Vec (sizes (s+1) D H (j+1))) :
    action (chartMatrix U r B j) z c =
      mix (fun k l => eval (fun t => U (affineVec (r • z)) t) (B j k l)) c := by
  funext i
  simp only [action_eq_eval,chartMatrix_eval,mix]

theorem coords_chain {I : Ideal (Poly (s+1))} {B B' : Matrices (s+1) D H}
    (hB : Resolves I D _ B) (hB' : Resolves I D _ B') (U : Unitary s) (r : ℝ)
    (j : ℕ) (hj : j≤s+1) (z : Chart s) (c : Vec (sizes (s+1) D H (j+1))) :
    action (chartMatrix U r B' j) z (coords hB hB' (j+1) c) =
      coords hB hB' j (action (chartMatrix U r B j) z c) := by
  obtain ⟨P,Q,h,hP,hQ⟩ := factors hB hB' j hj
  rw [←hQ,←hP,evaluated,evaluated,compose_mix,compose_mix]
  apply congrArg (fun A => mix A c)
  funext k l
  have e := congrArg (eval (fun t => U (affineVec (r • z)) t)) (congrFun (h k) l)
  simpa only [ResolutionStep.act,mix,constants,map_sum,map_mul,eval_C] using e

theorem coords_sq {I : Ideal (Poly (s+1))} {B B' : Matrices (s+1) D H}
    (hB : Resolves I D _ B) (hB' : Resolves I D _ B') (U : Unitary s) (r : ℝ) (n j)
    (hj : j≤s+2) (z : Chart s) (c : Vec (sizes (s+1) D H j)) :
    valueSq U B' r n j (coords hB hB' j c) z = valueSq U B r n j c z := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [valueSq]
    rw [←coords_tensor hB hB' (by omega : j≤s+1) c]

theorem differentiable_coords {a : ℕ} (e : Vec a ≃ₗ[ℂ] Vec a)
    {g : Chart s → Vec a} {O : Set (Chart s)} (hg : DifferentiableOn ℂ g O) :
    DifferentiableOn ℂ (fun z => e (g z)) O :=
  e.toContinuousLinearEquiv.toContinuousLinearMap.differentiable.comp_differentiableOn hg

theorem compatible_coords {I : Ideal (Poly (s+1))} {B B' : Matrices (s+1) D H}
    (hB : Resolves I D _ B) (hB' : Resolves I D _ B') (U : Unitary s) (r b : ℝ)
    (j : ℕ) (hj : j≤s+1) {g : Chart s → Vec (sizes (s+1) D H j)}
    (hg : EuclideanDivision.Compatible (chartMatrix U r B) b j g) :
    EuclideanDivision.Compatible (chartMatrix U r B') b j (fun z => coords hB hB' j (g z)) := by
  cases j with
  | zero =>
    obtain ⟨v,hv,he⟩ := hg
    exact ⟨_,differentiable_coords (coords hB hB' 1) hv,fun z hz =>
      (coords_chain hB hB' U r 0 (Nat.zero_le _) z (v z)).trans (congrArg _ (he z hz))⟩
  | succ j =>
    intro z hz
    rw [coords_chain hB hB' U r j (by omega),hg z hz,map_zero]

/-- Weighted division at all supported stages of one prescribed resolution. -/
def WeightedLocal (U : Unitary s) (B : Matrices (s+1) D H) (r : ℝ) (n : ℕ) (b a K : ℝ) :=
  ∀ j ≤ s+1, ∀ (g : Chart s → Vec (sizes (s+1) D H j)) (M : ℝ), 0≤M →
    DifferentiableOn ℂ g (eball s b) → EuclideanDivision.Compatible (chartMatrix U r B) b j g →
    (∀ z ∈ eball s b, valueSq U B r n j (g z) z ≤ M^2) →
    ∃ u : Chart s → Vec (sizes (s+1) D H (j+1)), DifferentiableOn ℂ u (eball s a) ∧
      (∀ z ∈ eball s a, action (chartMatrix U r B j) z (u z) = g z) ∧
      ∀ z ∈ eball s a, valueSq U B r n (j+1) (u z) z ≤ K*M^2

theorem transfer {I : Ideal (Poly (s+1))} {B B' : Matrices (s+1) D H}
    (hB : Resolves I D _ B) (hB' : Resolves I D _ B') {U : Unitary s} {r b a K : ℝ} {n : ℕ}
    (loc : WeightedLocal U B' r n b a K) : WeightedLocal U B r n b a K := by
  intro j hj g M hM hd hc hg
  let p := coords hB hB' j
  let q := coords hB hB' (j+1)
  obtain ⟨v,hv,he,hvM⟩ := loc j hj (fun z => p (g z)) M hM
    (differentiable_coords p hd) (compatible_coords hB hB' U r b j hj hc)
    (fun z hz => (coords_sq hB hB' U r n j (by omega) z (g z)).trans_le (hg z hz))
  refine ⟨fun z => q.symm (v z),differentiable_coords q.symm hv,?_,?_⟩
  · intro z hz
    apply p.injective
    have eq := (coords_chain hB hB' U r j hj z (q.symm (v z))).symm
    change p _ = action _ z (q (q.symm (v z))) at eq
    exact eq.trans ((congrArg _ (q.apply_symm_apply (v z))).trans (he z hz))
  · intro z hz
    have eq := (coords_sq hB hB' U r n (j+1) (by omega) z (q.symm (v z))).symm
    change _ = valueSq U B' r n (j+1) (q (q.symm (v z))) z at eq
    rw [q.apply_symm_apply] at eq
    exact eq.trans_le (hvM z hz)

/-- Choose the unitary chart at every center independently of the ideal.
Any one resolution of a given ideal can then be used simultaneously at all
centers and all high degrees with the same radius and weighted bound. -/
def selection (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) : ℕ :=
  (UnitaryResolution.all_centers m H bound).choose

theorem selection_positive (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) :
    1 ≤ selection m H bound := (UnitaryResolution.all_centers m H bound).choose_spec.1

/-- The selected degree admits an actual polynomial resolution before any
critical radius, analytic cover or homogeneous input has been chosen. -/
theorem selection_realized (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k))
    (I : Ideal (Poly (s+1))) (graded : GradedIdeal I) (hilb : ∀ k, IdealLimits.hilbertValue I k = H k) :
    ∃ B : Matrices (s+1) (selection m H bound) H, Resolves I (selection m H bound) _ B := by
  let D := selection m H bound
  let n := D+s+1
  have hn : 1≤n := by dsimp only [n]; omega
  have hr : (1:ℝ)/Real.sqrt n ≤ 1 := by
    apply (div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast hn : (0:ℝ)<n))).mpr
    exact (Real.one_le_sqrt).mpr (by exact_mod_cast hn)
  obtain ⟨a,K,_,_,_,centers⟩ := (UnitaryResolution.all_centers m H bound).choose_spec.2
    (show (0:ℝ)<1 by norm_num) (show (0:ℝ)<1 by norm_num)
  obtain ⟨_,_,localAt⟩ := centers (hopf (north s))
  obtain ⟨B,hB,_⟩ := localAt I graded hilb n (le_refl _) hn hr
  exact ⟨B,hB⟩

theorem uniform_fixed_resolution_at (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) :
    ∀ {b R : ℝ}, 0<b → 0<R →
      ∃ a K : ℝ, 0<a ∧ a<b ∧ 0≤K ∧ ∃ charts : Base s → Unitary s,
        (∀ x, hopf (rotate (charts x) (north s)) = x) ∧
        ∀ I : Ideal (Poly (s+1)), GradedIdeal I → (∀ k, IdealLimits.hilbertValue I k = H k) →
        ∀ B : Matrices (s+1) (FixedResolutionLift.selection m H bound) H, Resolves I (FixedResolutionLift.selection m H bound) _ B →
        ∀ n : ℕ, (FixedResolutionLift.selection m H bound)+s+1≤n → 0<n → R/Real.sqrt n≤1 →
        ∀ x, WeightedLocal (charts x) B (R/Real.sqrt n) n b a K := by
  let D := selection m H bound
  intro b R hb hR
  obtain ⟨a,K,ha,hab,hK,per⟩ := (UnitaryResolution.all_centers m H bound).choose_spec.2 hb hR
  choose charts hchart lifts using per
  refine ⟨a,K,ha,hab,hK,charts,hchart,?_⟩
  intro I hI hilb B hB n hlarge hn hr x
  obtain ⟨B',hB',loc⟩ := lifts x I hI hilb n hlarge hn hr
  exact transfer hB hB' loc

theorem uniform_fixed_resolution (m : MonomialOrder (Fin (s+1))) (H : ℕ → ℕ)
    (bound : ∀ k, H k ≤ Module.finrank ℂ (IdealLimits.degreeSpace (s+1) k)) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ {b R : ℝ}, 0<b → 0<R →
      ∃ a K : ℝ, 0<a ∧ a<b ∧ 0≤K ∧ ∃ charts : Base s → Unitary s,
        (∀ x, hopf (rotate (charts x) (north s)) = x) ∧
        ∀ I : Ideal (Poly (s+1)), GradedIdeal I → (∀ k, IdealLimits.hilbertValue I k = H k) →
        ∀ B : Matrices (s+1) D H, Resolves I D _ B →
        ∀ n : ℕ, D+s+1≤n → 0<n → R/Real.sqrt n≤1 →
        ∀ x, WeightedLocal (charts x) B (R/Real.sqrt n) n b a K :=
  ⟨FixedResolutionLift.selection m H bound, FixedResolutionLift.selection_positive m H bound,
    uniform_fixed_resolution_at m H bound⟩

#print axioms uniform_fixed_resolution
#print axioms coords_chain
#print axioms compatible_coords
end ADMath.FixedResolutionLift
