import ADMath.PenalizedFlatSolve

/-! Simultaneous transverse scale for a finite resolution tower. Both
the twist offsets and the fiber jet orders may vary across the tower. -/
noncomputable section
namespace ADMath.CommonAffineScale
open ProjectiveCurvature FlatGaugeMaximal PenalizedFlatSolve

theorem solve_family (s : ℕ) {ι : Type*} [Fintype ι] (t d : ι → ℕ) :
    ∃ R₀ : ℝ, 0<R₀ ∧ ∀ R≥R₀, ∃ N : ℕ, ∀ n ≥ N, ∃ hr : 0 < R/Real.sqrt n,
      ∀ (j : ι) {q : ℕ} {F : Frame s (t j) q} (hF : IsOrthonormalFrame F) (p : ℕ),
      let M := model (n-d j) n hr hF
      ∀ v : Space M (p+1), (v,0) ∈ (D M (p+1)).graph →
        ∃ u : (D M p).domain, D M p u = v ∧ ‖(u : Space M p)‖ ≤ (1/Real.sqrt (gap n p))*‖v‖ := by
  classical
  choose Rj rj sol using fun j => solve_tail s (t j) (d j)
  let R₀ : ℝ := 1+∑ j, Rj j
  have non := Finset.sum_nonneg (s := Finset.univ) (fun j _ => (rj j).le)
  have pos : 0<R₀ := by dsimp [R₀]; linarith
  refine ⟨R₀,pos,fun R hR => ?_⟩
  have hj (j) : Rj j ≤ R := le_trans (le_trans
    (Finset.single_le_sum (s := Finset.univ) (fun j _ => (rj j).le) (Finset.mem_univ j))
    (by dsimp [R₀]; linarith : (∑ j, Rj j) ≤ R₀)) hR
  choose Nj hn using fun j => sol j R (hj j)
  refine ⟨1+∑ j, Nj j,fun n lower => ?_⟩
  have npos : 0<n := by omega
  have hr := div_pos (pos.trans_le hR) (Real.sqrt_pos.mpr (show (0:ℝ)<n by exact_mod_cast npos))
  refine ⟨hr,fun j => ?_⟩
  have hnj : Nj j ≤ n := le_trans (le_trans
    (Finset.single_le_sum (s := Finset.univ) (f := Nj) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    (by omega : (∑ j, Nj j) ≤ 1+∑ j, Nj j)) lower
  obtain ⟨_,h⟩ := hn j n hnj
  exact fun {_} {_} hF => h hF

#print axioms solve_family
end ADMath.CommonAffineScale
