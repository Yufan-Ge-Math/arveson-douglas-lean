import ADMath.AffineJets
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Polynomial.Basic

/-! Identifying formal power series on an affine chart with the completion at
the chart origin, using stabilization of every coefficient in an adic Cauchy sequence. -/
noncomputable section
namespace ADMath.AffineJets
open MvPolynomial
variable {s : ℕ}

private abbrev jetIdeal (s n : ℕ) : Submodule (Poly s) (Poly s) := origin s ^ n • ⊤

private theorem congr_iff (p q : Poly s) (n : ℕ) :
    p ≡ q [SMOD jetIdeal s n] ↔ ∀ a : Exponent s, a.degree < n → coeff a p = coeff a q := by
  rw [SModEq.sub_mem, jetIdeal, Ideal.smul_eq_mul, Ideal.mul_top, mem_pow_iff]
  simp only [coeff_sub, sub_eq_zero]

/-- A formal series determines its full compatible system of finite jets. -/
def completionMap (s : ℕ) :
    FormalInitial.Series s →ₗ[Poly s] AdicCompletion (origin s) (Poly s) where
  toFun f := AdicCompletion.mk _ _ ⟨fun n => trunc n f, by
    intro m n hmn
    exact (congr_iff _ _ _).2 fun a ha => (coeff_trunc f a ha).trans
      (coeff_trunc f a (ha.trans_le hmn)).symm⟩
  map_add' f g := by
    apply AdicCompletion.ext
    intro n
    change Submodule.Quotient.mk (p := jetIdeal s n) (trunc n (f+g)) =
      Submodule.Quotient.mk (p := jetIdeal s n) (trunc n f + trunc n g)
    apply (congr_iff _ _ _).2
    intro a ha
    simp [coeff_add, coeff_trunc _ _ ha]
  map_smul' p f := by
    apply AdicCompletion.ext
    intro n
    change Submodule.Quotient.mk (p := jetIdeal s n) (trunc n (p • f)) =
      Submodule.Quotient.mk (p := jetIdeal s n) (p * trunc n f)
    apply (congr_iff _ _ _).2
    intro a ha
    rw [coeff_trunc _ _ ha, Algebra.smul_def, MvPowerSeries.algebraMap_apply']
    change MvPowerSeries.coeff ℂ a ((p : FormalInitial.Series s) * f) = _
    rw [MvPowerSeries.coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨b,k⟩ hbk
    have hh := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hbk)
    simp only [Finsupp.degree_add] at hh
    simp [coeff_trunc _ _ (show k.degree < n by omega)]

theorem completionMap_bijective (s : ℕ) : Function.Bijective (completionMap s) := by
  constructor
  · intro f g h
    apply MvPowerSeries.ext
    intro a
    let n := a.degree + 1
    have ha : a.degree < n := Nat.lt_succ_self _
    have eq := congrArg (fun q : AdicCompletion (origin s) (Poly s) => q.val n) h
    change Submodule.Quotient.mk (p := jetIdeal s n) (trunc n f) =
      Submodule.Quotient.mk (p := jetIdeal s n) (trunc n g) at eq
    simpa [coeff_trunc _ _ ha] using (congr_iff _ _ _).1 eq a ha
  · intro q
    obtain ⟨g, rfl⟩ := AdicCompletion.mk_surjective (origin s) (Poly s) q
    let f : FormalInitial.Series s := fun a => coeff a (g (a.degree + 1))
    refine ⟨f, AdicCompletion.ext fun n => ?_⟩
    change Submodule.Quotient.mk (p := jetIdeal s n) (trunc n f) =
      Submodule.Quotient.mk (p := jetIdeal s n) (g n)
    apply (congr_iff _ _ _).2
    intro a ha
    rw [coeff_trunc _ _ ha]
    exact (congr_iff _ _ _).1 (g.property (show a.degree + 1 ≤ n by omega))
      a (Nat.lt_succ_self _)

/-- The equivalence is linear over the polynomial ring acting by its actual inclusion. -/
def completionEquiv (s : ℕ) :
    FormalInitial.Series s ≃ₗ[Poly s] AdicCompletion (origin s) (Poly s) :=
  LinearEquiv.ofBijective (completionMap s) (completionMap_bijective s)

theorem flat_series (s : ℕ) : Module.Flat (Poly s) (FormalInitial.Series s) :=
  Module.Flat.of_linearEquiv (completionEquiv s)

#print axioms completionMap_bijective
#print axioms flat_series
end ADMath.AffineJets
