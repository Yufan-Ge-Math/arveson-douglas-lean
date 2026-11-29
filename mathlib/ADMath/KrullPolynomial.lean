import ADMath.NormalizationDimension
import Mathlib.RingTheory.NoetherNormalization


/-! The ordinary Krull dimension of a polynomial ring over a field.
We use the one-variable elimination map in mathlib's proof of Noether
normalization, and incomparability of primes under an integral map. -/
noncomputable section
open Order Ideal MvPolynomial
namespace ADMath.KrullPolynomial

theorem dim_le_integral {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) : ringKrullDim S≤ringKrullDim R := by
  letI := f.toAlgebra
  apply krullDim_le_of_strictMono (PrimeSpectrum.comap f)
  intro P Q lt
  obtain ⟨inc,x,xQ,xP⟩ := SetLike.lt_iff_le_and_exists.mp (show P.asIdeal<Q.asIdeal from lt)
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff inc ⟨xQ,xP⟩ (hf x)

open private NoetherNormalization.hom2 NoetherNormalization.hom2_isIntegral from Mathlib.RingTheory.NoetherNormalization in
theorem eliminated {k : Type*} [Field k] {n : ℕ} {I : Ideal (MvPolynomial (Fin (n+1)) k)} (hn : I≠⊥) :
    ringKrullDim (MvPolynomial (Fin (n+1)) k ⧸ I)≤ringKrullDim (MvPolynomial (Fin n) k) := by
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact dim_le_integral (NoetherNormalization.hom2 x I).toRingHom (NoetherNormalization.hom2_isIntegral x I ne hx)

theorem chain_tail {R : Type*} [CommRing R] (l : LTSeries (PrimeSpectrum R)) (ne : l.length≠0) :
    ∃ I : Ideal R, I≠⊥ ∧ (l.length-1:ℕ)≤ringKrullDim (R ⧸ I) := by
  let p : LTSeries (PrimeSpectrum R) := l.tail ne
  let I := p.head.asIdeal
  have strict : l.head.asIdeal < I := by
    change l 0 < (l.tail ne).head
    rw [RelSeries.head_tail]
    apply l.strictMono
    show (0:ℕ)<1 % (l.length+1)
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have nz : I≠⊥ := (bot_le.trans_lt strict).ne'
  let L : LTSeries (PrimeSpectrum.zeroLocus (R:=R) I) :=
    LTSeries.mk p.length (fun i => ⟨p i,p.monotone (Fin.zero_le i)⟩) (fun i j h => p.strictMono h)
  refine ⟨I,nz,?_⟩
  rw [ringKrullDim_quotient]
  exact L.length_le_krullDim

theorem upper (k : Type*) [Field k] (d : ℕ) : ringKrullDim (MvPolynomial (Fin d) k)≤(d:WithBot ℕ∞) := by
  induction d with
  | zero =>
    rw [ringKrullDim_mvPolynomial_of_isEmpty, (ringKrullDimZero_iff_ringKrullDim_eq_zero).mp inferInstance]
    exact le_rfl
  | succ d ih =>
    apply iSup_le
    intro l
    by_cases ne : l.length=0
    · rw [ne]; exact_mod_cast (Nat.zero_le (d+1))
    · obtain ⟨I,hn,h⟩ := chain_tail l ne
      have le := (h.trans (eliminated hn)).trans ih
      have n : l.length-1≤d := by exact_mod_cast le
      exact_mod_cast (show l.length≤d+1 by omega)

theorem exact_dimension (k : Type*) [Field k] (d : ℕ) : ringKrullDim (MvPolynomial (Fin d) k)=(d:WithBot ℕ∞) := by
  refine le_antisymm (upper k d) ?_
  have h := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R:=k) (Fin d)
  rw [(ringKrullDimZero_iff_ringKrullDim_eq_zero).mp inferInstance,zero_add,Nat.card_eq_fintype_card,Fintype.card_fin] at h
  exact h

#print axioms exact_dimension
end ADMath.KrullPolynomial
