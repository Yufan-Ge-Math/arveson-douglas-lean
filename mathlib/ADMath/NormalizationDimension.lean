import ADMath.Statement
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Ideal.GoingUp

/-! Lifting an arbitrary finite prime chain along an integral injection. -/
namespace ADMath.NormalizationDimension
open Order

theorem chain_lift {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (inj : Function.Injective (algebraMap A B))
    (p : LTSeries (PrimeSpectrum A)) :
    ∃ q : LTSeries (PrimeSpectrum B), q.length = p.length := by
  classical
  have step (n : ℕ) (hn : n ≤ p.length) :
      ∃ q : LTSeries (PrimeSpectrum B), q.length = n ∧
        q.last.asIdeal.comap (algebraMap A B) = (p ⟨n, by omega⟩).asIdeal := by
    induction n with
    | zero =>
      let P := p ⟨0, by omega⟩
      obtain ⟨Q, _, hQ, eqn⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal
        (⊥ : Ideal B) (Ideal.comap_bot_le_of_injective _ inj)
      exact ⟨RelSeries.singleton _ (⟨Q,hQ⟩ : PrimeSpectrum B), rfl, eqn⟩
    | succ n ih =>
      obtain ⟨q, len, eqn⟩ := ih (by omega)
      let P := p ⟨n+1, by omega⟩
      have smaller : (p ⟨n, by omega⟩).asIdeal < P.asIdeal :=
        p.strictMono (show (⟨n, by omega⟩ : Fin (p.length+1)) < ⟨n+1, by omega⟩ by exact Nat.lt_succ_self n)
      obtain ⟨Q, inc, prime, over⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
        P.asIdeal q.last.asIdeal (eqn ▸ smaller.le)
      have strict : q.last.asIdeal < Q := lt_of_le_of_ne inc (by
        intro h
        exact smaller.ne (eqn.symm.trans ((congrArg (Ideal.comap (algebraMap A B)) h).trans over)))
      let b : PrimeSpectrum B := ⟨Q,prime⟩
      let q' := q.snoc b strict
      refine ⟨q', ?_, ?_⟩
      · change q.length+1 = n+1
        omega
      · simpa only [q', RelSeries.last_snoc] using over
  obtain ⟨q,h,_⟩ := step p.length le_rfl
  exact ⟨q,h⟩

theorem dimension_le_of_integral_injection {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] (inj : Function.Injective (algebraMap A B)) :
    ringKrullDim A ≤ ringKrullDim B := by
  apply iSup_le
  intro p
  obtain ⟨q,h⟩ := chain_lift inj p
  exact h ▸ q.length_le_krullDim

theorem s_le_dimension {d s m : ℕ} {I : Ideal (Poly d)}
    (g : Poly s →ₐ[ℂ] (Poly d ⧸ I)) (inj : Function.Injective g) (integral : g.IsIntegral)
    (dimI : HasDimension I m) : s ≤ m := by
  letI := g.toRingHom.toAlgebra
  letI : Algebra.IsIntegral (Poly s) (Poly d ⧸ I) := ⟨integral⟩
  have h := dimension_le_of_integral_injection (A := Poly s) (B := Poly d ⧸ I) inj
  have start := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R := ℂ) (Fin s)
  have hbase : ringKrullDim ℂ = 0 := (ringKrullDimZero_iff_ringKrullDim_eq_zero).mp inferInstance
  rw [hbase, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at start
  change ringKrullDim (Poly d ⧸ I) = (m : WithBot ℕ∞) at dimI
  rw [dimI] at h
  exact_mod_cast start.trans h

#print axioms chain_lift
#print axioms dimension_le_of_integral_injection
#print axioms s_le_dimension
end ADMath.NormalizationDimension
