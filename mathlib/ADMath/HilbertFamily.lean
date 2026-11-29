import ADMath.GradedFamily
import ADMath.CompactFrames

/-! Compact parametrization of homogeneous ideals with a given Hilbert
function, by orthonormal frames in their actual homogeneous pieces. -/
noncomputable section
namespace ADMath.HilbertFamily
open IdealLimits GradedFamily GradedPieces
open scoped ADMath.CompletedQuotient
variable {d : ℕ} {H : ℕ → ℕ}

def ranks (d : ℕ) (H : ℕ → ℕ) (n : ℕ) :=
  Module.finrank ℂ (degreeSpace d n) - H n

abbrev Param (d : ℕ) (H : ℕ → ℕ) :=
  CompactFrames.Parameter (ranks d H) (@timesX d)

def toIdeal (F : Param d H) : Ideal (Poly d) :=
  ideal (CompactFrames.fiber F.val) ((CompactFrames.valid_iff _ _).mp F.property).2

theorem graded (F : Param d H) : GradedIdeal (toIdeal F) := ideal_graded _ _

theorem slice_eq (F : Param d H) (n : ℕ) :
    idealSlice (toIdeal F) n = CompactFrames.fiber F.val n := idealSlice_ideal _ _ _

theorem closed_incidence (d : ℕ) (H : ℕ → ℕ) (n : ℕ) :
    IsClosed {p : Param d H × degreeSpace d n | p.2.val ∈ toIdeal p.1} := by
  convert CompactFrames.isClosed_membership (r := ranks d H) (@timesX d) n using 1
  exact Set.ext fun z => homogeneous_mem_iff _
    ((CompactFrames.valid_iff _ _).mp z.1.property).2 z.2

theorem hilbert_toIdeal (hH : ∀ n, H n ≤ Module.finrank ℂ (degreeSpace d n))
    (F : Param d H) (n : ℕ) : hilbertValue (toIdeal F) n = H n := by
  have e := Submodule.finrank_quotient_add_finrank (idealSlice (toIdeal F) n)
  change hilbertValue (toIdeal F) n + _ = _ at e
  rw [slice_eq, CompactFrames.finrank_fiber _ _ (F.property.1 n)] at e
  unfold ranks at e
  have bound := hH n
  omega

theorem realize {I : Ideal (Poly d)} (hI : GradedIdeal I)
    (hh : ∀ n, hilbertValue I n = H n) : ∃ F : Param d H, toIdeal F = I := by
  have rank_eq (n : ℕ) : Module.finrank ℂ (idealSlice I n) = ranks d H n := by
    have e := Submodule.finrank_quotient_add_finrank (idealSlice I n)
    change hilbertValue I n + _ = _ at e
    rw [hh] at e
    unfold ranks
    omega
  obtain ⟨F,hF⟩ := CompactFrames.exists_frame_of_submodules (@timesX d) (idealSlice I)
    rank_eq (slices_compatible I)
  refine ⟨F,?_⟩
  rw [← reconstruct I hI]
  apply SetLike.ext
  intro p
  change (∀ n, piece n p ∈ CompactFrames.fiber F.val n) ↔ ∀ n, piece n p ∈ idealSlice I n
  simp only [hF]

#print axioms closed_incidence
#print axioms hilbert_toIdeal
#print axioms realize
end ADMath.HilbertFamily
