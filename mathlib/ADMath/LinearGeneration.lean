import ADMath.FilteredKoszul
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Generation of every high homogeneous slice by the degree-D slice,
with explicit homogeneous polynomial coefficients of the correct degree. -/
noncomputable section
open MvPolynomial
namespace ADMath.LinearGeneration
open KoszulStrands FilteredKoszul InitialIdeals IdealLimits

variable {d : ℕ}

def emptyFace : (n : ℕ) → Face n
  | 0 => ()
  | n+1 => (false,emptyFace n)

def singletonFace : {n : ℕ} → Fin n → Face n
  | 0, j => Fin.elim0 j
  | n+1, j => Fin.cases (true,emptyFace n) (fun l => (false,singletonFace l)) j

@[simp] theorem size_empty (n : ℕ) : size (emptyFace n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [emptyFace,size,ih]

theorem boundary_empty {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (f : Face n → R) :
    differential x f (emptyFace n) = ∑ i, x i * f (singletonFace i) := by
  induction n with
  | zero => simp [differential]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp [emptyFace,differential,ih,singletonFace,add_comm]

def concentrated (h : Poly d) (e : Face d) : Poly d := if size e = 0 then h else 0

theorem concentrated_strand {I : Ideal (Poly d)} {q : ℕ} {h : Poly d}
    (hi : h ∈ I) (hh : h.IsHomogeneous q) : Strand I q 0 (concentrated h) := by
  intro e
  by_cases he : size e = 0
  · simp [concentrated,he,hi,hh]
  · simp [concentrated,he,isHomogeneous_zero]

theorem concentrated_cycle (h : Poly d) : differential X (concentrated h) = 0 := by
  let f := concentrated h
  have zero_if {k : ℕ} (x : Fin k → Poly d) (g : Face k → Poly d)
      (hg : ∀ e, g e ≠ 0 → size e = 0) : differential x g = 0 := by
    funext e
    by_contra hn
    obtain ⟨v,hv,hs⟩ := differential_support x g e hn
    have := hg v hv
    omega
  apply zero_if
  intro e hn
  by_contra he
  exact hn (by simp [concentrated,he])

theorem step_of_strands {I : Ideal (Poly d)} {q : ℕ}
    (exact0 : ∀ f : Face d → Poly d, Strand I (q+1) 0 f → differential X f = 0 →
      ∃ u, Strand I q 1 u ∧ differential X u = f) (h : Poly d)
    (hi : h ∈ I) (hh : h.IsHomogeneous (q+1)) :
    ∃ g : Fin d → Poly d, (∀ j, g j ∈ I ∧ (g j).IsHomogeneous q) ∧ h = ∑ j, X j * g j := by
  obtain ⟨u,hu,he⟩ := exact0 _ (concentrated_strand hi hh) (concentrated_cycle h)
  refine ⟨fun j => u (singletonFace j),fun j => ⟨(hu _).1,(hu _).2.1⟩,?_⟩
  have eq := congrFun he (emptyFace d)
  simpa [boundary_empty,concentrated] using eq.symm

private local instance sliceFree (I : Ideal (Poly d)) (D : ℕ) : Module.Free ℂ (idealSlice I D) :=
  Module.Free.of_divisionRing ℂ (idealSlice I D)

private local instance sliceFinite (I : Ideal (Poly d)) (D : ℕ) : FiniteDimensional ℂ (idealSlice I D) :=
  FiniteDimensional.of_injective (idealSlice I D).subtype Subtype.val_injective

def degreeBasis (I : Ideal (Poly d)) (D : ℕ) : Fin (Module.finrank ℂ (idealSlice I D)) → Poly d :=
  fun i => ((Module.finBasis ℂ (idealSlice I D)) i).val.val

set_option maxHeartbeats 750000 in
theorem uniform_generation (m : MonomialOrder (Fin d)) (H : ℕ → ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ I : Ideal (Poly d), (∀ n, hilbertValue I n = H n) →
      ∀ k (h : Poly d), h ∈ I → h.IsHomogeneous (D+k) →
      ∃ c : Fin (Module.finrank ℂ (idealSlice I D)) → Poly d,
        (∀ i, (c i).IsHomogeneous k) ∧ h = ∑ i, degreeBasis I D i * c i := by
  obtain ⟨D,hD,reg⟩ := uniform_koszul_exact m H
  refine ⟨D,hD,fun I hI k => ?_⟩
  induction k with
  | zero =>
    intro h hi hh
    let b := Module.finBasis ℂ (idealSlice I D)
    let v : idealSlice I D := ⟨⟨h,by simpa using hh⟩,hi⟩
    refine ⟨fun i => C (b.repr v i), fun i => isHomogeneous_C _ _,?_⟩
    let incl := (degreeSpace d D).subtype.comp (idealSlice I D).subtype
    have eq := congrArg incl (b.sum_repr v)
    simp only [map_sum,map_smul] at eq
    calc
      h = incl v := rfl
      _ = ∑ i, (b.repr v i) • incl (b i) := eq.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_eq_C_mul,mul_comm]
        rfl
  | succ k ih =>
    intro h hi hh
    obtain ⟨g,hg,he⟩ := step_of_strands
      (reg I hI 0 (D+k) (by omega)) h hi (by simpa [Nat.add_assoc] using hh)
    choose c hc eq using fun j => ih (g j) (hg j).1 (hg j).2
    refine ⟨fun i => ∑ j, X j * c j i,fun i => ?_,?_⟩
    · exact (degreeSpace d (k+1)).sum_mem fun j _ => by
        simpa [add_comm] using (isHomogeneous_X ℂ j).mul (hc j i)
    · rw [he]
      simp_rw [eq,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

#print axioms uniform_generation
end ADMath.LinearGeneration
