import ADMath.ChernWeightedExhaustion

/-! Core of the maximal flat Dolbeault and its formal metric adjoint,
globally on affine space. A continuous rectangular fiber gauge together with
a continuous left inverse may grow arbitrarily at infinity. Cutoff and
local mollification are combined by a common diagonal sequence. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ADMath.ChernStrongCore
open ProjectiveCurvature ChartGreen KahlerChern ChartFormsGreen MatrixBochner MatrixExteriorBochner
open ChernJointCore ChernWeightedExhaustion AffineMollifierCore AffineJointCore MollifierL2 CompactGaugeCore
variable {s q r : ℕ}

def Left (G : Gauge s q r) (L : Gauge s r q) : Prop :=
  ∀ z (v : Fin q → ℂ) m, (∑ k, L m k z * ∑ l, G k l z * v l) = v m

theorem localized_mem {G : Gauge s q r} {L : Gauge s r q} (hL : ∀ m k, Continuous (L m k))
    (left : Left G L) {u : Forms s q} (hu : L2 G u) {χ : Scalar s} (hχ : Continuous χ)
    (cχ : HasCompactSupport χ) (J : Faces s) (m : Fin q) : MemLp (multiply χ u J m) 2 volume := by
  have mem (k) : MemLp (fun z => (χ z * L m k z) * read G u J k z) 2 volume := by
    have sm : HasCompactSupport (fun z => χ z * L m k z) := cχ.mul_right
    have cont := hχ.mul (hL m k)
    obtain ⟨C,hC⟩ := sm.exists_bound_of_continuous cont
    exact (hu J k).of_le_mul (cont.aestronglyMeasurable.mul (hu J k).1)
      (ae_of_all _ (fun z => by
        change ‖(χ z*L m k z)*read G u J k z‖ ≤ C*‖read G u J k z‖
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)))
  have eq : multiply χ u J m = fun z => ∑ k, (χ z * L m k z) * read G u J k z := by
    funext z
    simp only [multiply,mul_assoc,←Finset.mul_sum,ChernWeightedExhaustion.read,left z (fun l => u J l z) m]
  rw [eq]; exact memLp_finset_sum _ (fun k _ => mem k)

theorem escape_mem {G : Gauge s q r} {L : Gauge s r q} (hL : ∀ m k, Continuous (L m k))
    (left : Left G L) {u : Forms s q} (hu : L2 G u)
    (b : Bool) (A : Fin s → Matrix (Faces s) (Faces s) ℂ) {χ : Scalar s}
    (hχ : Smooth χ) (cχ : HasCompactSupport χ) (J : Faces s) (m : Fin q) :
    MemLp (escape b A χ u J m) 2 volume :=
  memLp_finset_sum _ (fun i _ => memLp_finset_sum _ (fun K _ =>
    (localized_mem hL left hu (w_smooth hχ b i).continuous (compact_w cχ b i) K m).const_mul (A i J K)))

theorem escape_compact (b : Bool) (A : Fin s → Matrix (Faces s) (Faces s) ℂ) (u : Forms s q)
    {χ : Scalar s} (cχ : HasCompactSupport χ) (J : Faces s) (m : Fin q) : HasCompactSupport (escape b A χ u J m) := by
  apply cχ.mono'
  intro z hz
  by_contra h
  have hd i : wirtinger b i χ z = 0 := by
    change (2:ℂ)⁻¹ * (fderiv ℝ _ z (Pi.single i 1) + _ * fderiv ℝ _ z (Pi.single i Complex.I)) = 0
    simp [fderiv_of_not_mem_tsupport (𝕜 := ℝ) h]
  exact hz (by simp [escape,hd])

theorem weighted_compact_preserving {G : Gauge s q r} (hG : ∀ j m, Continuous (G j m))
    {H : Metric s q} (hH : Regular H) (nd : Nonsingular H) {u v w : Forms s q}
    (hp : WeakDbar u v) (hm : WeakStar H u w)
    (hu : ∀ J m, MemLp (u J m) 2 volume) (cu : ∀ J, Compact (u J))
    (hv : ∀ J m, MemLp (v J m) 2 volume) (cv : ∀ J, Compact (v J))
    (hw : ∀ J m, MemLp (w J m) 2 volume) (cw : ∀ J, Compact (w J)) :
    ∃ f : ℕ → Forms s q, (∀ n J, Test (f n J) ∧ Compact (f n J) ∧ (u J=0 → f n J=0)) ∧
      Vanishes G (fun n => f n-u) ∧ Vanishes G (fun n => MatrixExteriorBochner.dbar (f n)-v) ∧
      Vanishes G (fun n => MatrixExteriorBochner.dbarStar H (f n)-w) := by
  let f (n : ℕ) : Forms s q := fun J m => moll n (u J m)
  have e (n : ℕ) : pack (f n) = fun m => moll n (pack u m) := rfl
  have cut (j : Fin (rank s q)) : HasCompactSupport (pack u j) := cu _ _
  have mem (j : Fin (rank s q)) : MemLp (pack u j) 2 volume := hu _ _
  have ξ := weighted_input_small (fiberwise_cont hG) mem cut
  have η := weighted_graph_small (fiberwise_cont hG) hp (fun _ _ => continuous_const) mem cut
    (fun _ => hv _ _) (fun _ => cv _ _)
  have ζ := weighted_graph_small (fiberwise_cont hG) hm (fun a b => (connection_regular hH nd a b).continuous)
    mem cut (fun _ => hw _ _) (fun _ => cw _ _)
  have conv (y : ℕ → Forms s q) (hy : WeightedSmall (fiberwise G) (fun n => pack (y n))) :
      Vanishes G y := by
    intro J k; have a := hy (coding s r (J,k))
    change Small (fun n z => onGauge (fiberwise G) (pack (y n)) (coding s r (J,k)) z) at a
    simpa only [read_pack] using a
  refine ⟨f,fun n J => ⟨fun m => ?_,fun m => ?_,fun hz => ?_⟩,conv _ ξ,conv _ ?_,conv _ ?_⟩
  · exact WeakDolbeault.diff_regularize ((hu J m).locallyIntegrable (by norm_num))
      (WeakPolynomial.kernel_smooth s n) (WeakPolynomial.kernel_compact s n)
  · exact (cu J m).convolution (ContinuousLinearMap.mul ℝ ℂ) (WeakPolynomial.kernel_compact s n)
  · funext m z
    simp [f,moll,WeakDolbeault.regularize,MeasureTheory.convolution_def,hz]
  · have eq (n) := dbar_form (f n)
    change WeightedSmall _ (fun n j z => pack (MatrixExteriorBochner.dbar (f n)) j z-pack v j z)
    simp_rw [←eq]
    exact η
  · have eq (n) := star_form H (f n)
    change WeightedSmall _ (fun n j z => pack (MatrixExteriorBochner.dbarStar H (f n)) j z-pack w j z)
    simp_rw [←eq]
    exact ζ

theorem diagonal {ι : Type*} [Finite ι] (f : ι → ℕ → ℕ → Scalar s)
    (h : ∀ i n, Small (f i n)) :
    ∃ k : ℕ → ℕ, ∀ i, Small (fun n => f i n (k n)) := by
  have e (n) : ∀ᶠ k : ℕ in atTop, ∀ i, energy (f i n k) < 1/((n:ℝ)+1) :=
    eventually_all.mpr fun i => (h i n).lim.eventually_lt_const (by positivity)
  choose k hk using fun n => (e n).exists
  exact ⟨k,fun i => ⟨fun n => (h i n).mem _,squeeze_zero
    (fun n => integral_nonneg (fun z => sq_nonneg _)) (fun n => (hk n i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩

private theorem combine_lims {G : Gauge s q r} {v f : ℕ → Forms s q} {u : Forms s q}
    (h₁ : Vanishes G (fun n => f n-v n)) (h₂ : Vanishes G (fun n => v n-u)) :
    Vanishes G (fun n => f n-u) := by
  intro J k
  have h := (h₁ J k).add (h₂ J k)
  convert h using 1
  ext n z
  simp only [read_sub]
  ring

/-- Weighted maximal-domain graph approximation over all of ℂˢ. The same
sequence of compact smooth forms converges to the input, its actual exterior
Dolbeault differential, and its actual Chern adjoint in the variable gauge.
The adjoint hypothesis is the weighted inner-product identity against
arbitrary compact smooth test forms. -/
theorem global_core_preserving {G : Gauge s q r} {L : Gauge s r q}
    (hG : ∀ j m, Continuous (G j m)) (hL : ∀ m k, Continuous (L m k)) (left : Left G L)
    {H : Metric s q} (hH : Regular H) (nd : Nonsingular H) {u v w : Forms s q}
    (hd : WeakDbar u v) (hwloc : ∀ J m, LocallyIntegrable (w J m) volume)
    (ha : ChernAdjointDomain.fullAdjointTests H u w)
    (hu : L2 G u) (hv : L2 G v) (hw : L2 G w) :
    ∃ f : ℕ → Forms s q, (∀ n J, Test (f n J) ∧ Compact (f n J) ∧ (u J=0 → f n J=0)) ∧
      Vanishes G (fun n => f n-u) ∧ Vanishes G (fun n => MatrixExteriorBochner.dbar (f n)-v) ∧
      Vanishes G (fun n => MatrixExteriorBochner.dbarStar H (f n)-w) := by
  have hloc (J m) : LocallyIntegrable (u J m) volume := by simpa [pack] using hd.1 (coding s q (J,m))
  have hs := ChernAdjointDomain.weak_of_full hH nd hloc hwloc ha
  let χ := AffineExhaustion.cutoff s
  let U (n) := multiply (χ n) u
  let V (n) := multiply (χ n) v + escape true (insertion s) (χ n) u
  let W (n) := multiply (χ n) w + escape false (contraction s) (χ n) u
  have Du (n) : WeakDbar (U n) (V n) := by
    have h := WeakSymbolCutoff.weak_times hd (AffineExhaustion.smooth s n)
    rw [comm_pack] at h
    exact h
  have Su (n) : WeakStar H (U n) (W n) := by
    have h := WeakSymbolCutoff.weak_times hs (AffineExhaustion.smooth s n)
    rw [comm_pack] at h
    exact h
  have imem {x : Forms s q} (hx : L2 G x) (n J m) := localized_mem hL left hx
    (AffineExhaustion.smooth s n).continuous (AffineExhaustion.compact s n) J m
  have cmem (b A n J m) := escape_mem hL left hu b A (AffineExhaustion.smooth s n) (AffineExhaustion.compact s n) J m
  have ic {x : Forms s q} (n J m) : HasCompactSupport (multiply (χ n) x J m) :=
    (AffineExhaustion.compact s n).mul_right
  have cc (b A n J m) := escape_compact b A u (AffineExhaustion.compact s n) J m
  choose f smooth us vs ws using fun n => weighted_compact_preserving hG hH nd (Du n) (Su n)
    (imem hu n) (fun J m => ic n J m) (fun J m => (imem hv n J m).add (cmem true (insertion s) n J m))
    (fun J m => (ic n J m).add (cc true (insertion s) n J m))
    (fun J m => (imem hw n J m).add (cmem false (contraction s) n J m))
    (fun J m => (ic n J m).add (cc false (contraction s) n J m))
  let ix := Faces s × Fin r
  let T : (ix ⊕ ix ⊕ ix) → ℕ → ℕ → Scalar s := Sum.elim
    (fun t n k => ChernWeightedExhaustion.read G (f n k-U n) t.1 t.2)
    (Sum.elim (fun t n k => ChernWeightedExhaustion.read G (MatrixExteriorBochner.dbar (f n k)-V n) t.1 t.2)
      (fun t n k => ChernWeightedExhaustion.read G (MatrixExteriorBochner.dbarStar H (f n k)-W n) t.1 t.2))
  have cond (i n) : Small (T i n) := by
    rcases i with ⟨J,k⟩ | (⟨J,k⟩ | ⟨J,k⟩)
    · exact us n J k
    · exact vs n J k
    · exact ws n J k
  obtain ⟨k,hk⟩ := diagonal T cond
  exact ⟨fun n => f n (k n),fun n J => ⟨(smooth n (k n) J).1,(smooth n (k n) J).2.1,fun h => (smooth n (k n) J).2.2 (by funext m z; simp [U,multiply,h])⟩,
    combine_lims (fun J t => hk (Sum.inl (J,t))) (cutoff_error G hu),
    combine_lims (fun J t => hk (Sum.inr (Sum.inl (J,t)))) (derivative_error G true (insertion s) hu hv),
    combine_lims (fun J t => hk (Sum.inr (Sum.inr (J,t)))) (derivative_error G false (contraction s) hu hw)⟩

theorem global_core {G : Gauge s q r} {L : Gauge s r q}
    (hG : ∀ j m, Continuous (G j m)) (hL : ∀ m k, Continuous (L m k)) (left : Left G L)
    {H : Metric s q} (hH : Regular H) (nd : Nonsingular H) {u v w : Forms s q}
    (hd : WeakDbar u v) (hwloc : ∀ J m, LocallyIntegrable (w J m) volume)
    (ha : ChernAdjointDomain.fullAdjointTests H u w)
    (hu : L2 G u) (hv : L2 G v) (hw : L2 G w) :
    ∃ f : ℕ → Forms s q, (∀ n J, Test (f n J) ∧ Compact (f n J)) ∧
      Vanishes G (fun n => f n-u) ∧ Vanishes G (fun n => MatrixExteriorBochner.dbar (f n)-v) ∧
      Vanishes G (fun n => MatrixExteriorBochner.dbarStar H (f n)-w) := by
  obtain ⟨f,smooth,hu',hv',hw'⟩ := global_core_preserving hG hL left hH nd hd hwloc ha hu hv hw
  exact ⟨f,fun n J => ⟨(smooth n J).1,(smooth n J).2.1⟩,hu',hv',hw'⟩

#print axioms global_core
end ADMath.ChernStrongCore
