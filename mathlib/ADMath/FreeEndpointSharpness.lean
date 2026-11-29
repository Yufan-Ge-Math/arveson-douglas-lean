import ADMath.CompletedQuotient
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.PSeries

/-! The sharpness example for the free shift in at least two variables:
the diagonal commutator spectrum on homogeneous monomials, its finite-degree
multiplicity bound, and the divergent strong endpoint sum. -/
noncomputable section
open Finset MvPolynomial
open scoped BigOperators ADMath.CompletedQuotient
namespace ADMath.FreeEndpointSharpness
open PolynomialBlocks CompletedQuotient
variable {d n : ℕ}

abbrev Layer (d n : ℕ) := {v : Fin d → ℕ // ∑ i,v i=n}
local instance (d n : ℕ) : Fintype (Layer d n) := Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin d) n)

def low (i : Fin d) (n : ℕ) : Finset (Layer d n) := univ.filter (fun a => 2*a.val i≤n)

theorem half (i j : Fin d) (ne : i≠j) (n : ℕ) : Fintype.card (Layer d n)≤2*(low i n).card := by
  classical
  let σ := Equiv.swap i j
  let τ (v : Layer d n) : Layer d n := ⟨v.val ∘ σ,(Equiv.sum_comp σ v.val).trans v.property⟩
  have inj : Function.Injective τ := by
    intro a b e
    apply Subtype.ext
    funext k
    have ex := congrArg (fun x : Layer d n => x.val (σ.symm k)) e
    simpa only [τ,Function.comp_apply,Equiv.apply_symm_apply] using ex
  have bound : (univ \ low i n).card≤(low i n).card := by
    apply card_le_card_of_injOn τ _ inj.injOn
    intro a ha
    have h := (mem_sdiff.mp ha).2
    have hi : n<2*a.val i := by simpa [low] using h
    have sumij : a.val i + a.val j ≤ n := by
      apply le_trans _ a.property.le
      calc
        a.val i + a.val j = ∑ k∈({i,j}:Finset (Fin d)),a.val k := by simp [ne]
        _ ≤ ∑ k,a.val k := sum_le_sum_of_subset (subset_univ _)
    have hj : 2*a.val j ≤ n := by omega
    simpa [low,τ,σ] using hj
  have cards := card_sdiff_add_card_eq_card (subset_univ (low i n))
  rw [card_univ] at cards
  omega

theorem count (r n : ℕ) : Fintype.card (Layer (r+1) n)=(n+r).choose r := by
  rw [← Fintype.card_congr (Sym.equivNatSumOfFintype (Fin (r+1)) n),Sym.card_sym_eq_choose,Fintype.card_fin]
  rw [show r+1+n-1=n+r by omega,←Nat.choose_symm (show n≤n+r by omega)]
  congr 1
  omega

def eigen (a : Layer d n) (i : Fin d) : ℝ := ((a.val i:ℝ)/(n:ℝ)-1)/((n:ℝ)+1)

theorem large {i : Fin d} {a : Layer d n} (pos : 0<n) (h : a∈low i n) :
    1/(2*((n:ℝ)+1)) ≤ |eigen a i| := by
  have hi : 2*a.val i≤n := (mem_filter.mp h).2
  have ni : 0<(n:ℝ) := by exact_mod_cast pos
  have ratio : (a.val i:ℝ)/(n:ℝ)≤1/2 := (div_le_iff₀ ni).mpr (by
    have e : (2:ℝ)*a.val i≤n := by exact_mod_cast hi
    linarith)
  rw [eigen,abs_div,abs_of_neg (by linarith : (a.val i:ℝ)/(n:ℝ)-1<0),abs_of_pos (by positivity)]
  rw [show (1:ℝ)/(2*((n:ℝ)+1)) = (1/2)/((n:ℝ)+1) by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

def block (i : Fin d) (n : ℕ) : ℝ := ∑ a : Layer d n, |eigen a i|^d

def constant (r : ℕ) : ℝ := 1/(2^(r+2)*(r.factorial:ℝ))

theorem harmonic (r : ℕ) {i j : Fin (r+1)} (ne : i≠j) {n : ℕ} (hn : 0<n) :
    constant r / ((n:ℝ)+1) ≤ block i n := by
  classical
  let x : ℝ := (n:ℝ)+1
  have xp : 0<x := by dsimp [x]; positivity
  have fp : 0<(r.factorial:ℝ) := by positivity
  have cb : x^r / (r.factorial:ℝ) ≤ (Fintype.card (Layer (r+1) n):ℝ) := by
    rw [count]
    have h := Nat.pow_le_choose (α:=ℝ) r (n+r)
    simpa only [show n+r+1-r=n+1 by omega,Nat.cast_add,Nat.cast_one,x] using h
  have halfsize : (Fintype.card (Layer (r+1) n):ℝ)≤2*((low i n).card:ℝ) := by exact_mod_cast half i j ne n
  have finite : ((low i n).card:ℝ) * (1/(2*x))^(r+1) ≤ block i n := by
    calc
      _ = ∑ a∈low i n,(1/(2*x))^(r+1) := by simp
      _ ≤ ∑ a∈low i n, |eigen a i|^(r+1) :=
        sum_le_sum (fun a ha => pow_le_pow_left₀ (by positivity) (large hn ha) _)
      _ ≤ block i n := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  calc
    constant r / x = (x^r/(r.factorial:ℝ)/2)*(1/(2*x))^(r+1) := by
      simp only [constant,div_pow,one_pow,mul_pow,pow_succ]
      field_simp
      <;> ring
    _ ≤ ((low i n).card:ℝ)*(1/(2*x))^(r+1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ ≤ _ := finite

theorem divergence (r : ℕ) {i j : Fin (r+1)} (ne : i≠j) : ¬Summable (block i) := by
  intro h
  have hp : 0<constant r := by unfold constant; positivity
  have hs := (summable_nat_add_iff 1).mpr h
  have bound (k : ℕ) : constant r/((k:ℝ)+2)≤block i (k+1) := by
    simpa only [Nat.cast_succ,show (k:ℝ)+1+1=(k:ℝ)+2 by ring] using harmonic r ne (Nat.zero_lt_succ k)
  have small := Summable.of_nonneg_of_le (fun k : ℕ => show 0≤constant r/((k:ℝ)+2) by positivity) bound hs
  have translated : Summable (fun k : ℕ => 1/((k:ℝ)+2)) := by
    convert small.mul_left (constant r)⁻¹ using 1
    funext k
    field_simp
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 2).mp
  simpa only [Nat.cast_add,Nat.cast_ofNat] using translated

def expOf (a : Layer d n) : Exponent d := Finsupp.equivFunOnFinite.symm a.val
def term (a : Layer d n) : Poly d := monomial (expOf a) 1

theorem poly_eigen {n : ℕ} (hn : 0<n) (a : Layer d n) (i : Fin d) :
    X i * backward i (term a) - backward i (X i * term a) = (eigen a i:ℂ) • term a := by
  let f := term a
  have deg : (expOf a).degree=n := by
    apply Eq.trans _ a.property
    exact Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => Finsupp.not_mem_support_iff.mp hk)
  have hom : f.IsHomogeneous n := isHomogeneous_monomial (1:ℂ) deg
  have nz : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have n1 : (n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have der : X i * pderiv i f = (a.val i:ℂ) • f := by
    rw [show f=monomial (expOf a) 1 from rfl,X_mul_pderiv_monomial]
    simp only [Nat.cast_smul_eq_nsmul]
    rfl
  have factor : X i*backward i f = ((a.val i:ℂ)/(n:ℂ)) • f := by
    rw [PolynomialBlocks.derivative_eq_scaled_backward i hom,mul_smul_comm] at der
    calc
      X i * backward i f = (n:ℂ)⁻¹ • ((n:ℂ) • (X i * backward i f)) := (inv_smul_smul₀ nz _).symm
      _ = _ := by rw [der,smul_smul]; congr 1; ring
  have rec := free_recurrence i i hom
  simp only [Nat.cast_add,Nat.cast_one,if_true] at rec
  have r : ((n:ℂ)+1) • (X i*backward i f-backward i (X i*f)) = ((a.val i:ℂ)/(n:ℂ)-1) • f := by
    rw [rec,factor,sub_smul,one_smul]
  change X i*backward i f-backward i (X i*f)=_
  calc
    _ = ((n:ℂ)+1)⁻¹ • (((n:ℂ)+1) • (X i*backward i f-backward i (X i*f))) := (inv_smul_smul₀ n1 _).symm
    _ = _ := by
      rw [r,smul_smul]
      change _ • f = (↑(eigen a i):ℂ) • f
      congr 1
      simp only [eigen,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_add]
      ring

private theorem core_all (f : Poly d) : InQuotientCore (⊥ : Ideal (Poly d)) f := by
  intro g hg
  have hz : g=0 := hg
  simp [hz,daPair]

def core (f : Poly d) : polynomialQuotientCore (⊥ : Ideal (Poly d)) := ⟨f,core_all f⟩

def vector (a : Layer d n) : quotient (⊥ : Ideal (Poly d)) := coreMap _ (core (term a))

theorem commutator_eigen {n : ℕ} (hn : 0<n) (a : Layer d n) (i : Fin d) :
    commutator (⊥ : Ideal (Poly d)) i i (vector a) = (eigen a i:ℂ) • vector a := by
  let I : Ideal (Poly d) := ⊥
  let R := fun i (f : Poly d) => X i*f
  have rep : RepresentsCompression I R := fun i f _ => ⟨core_all _,by simp [R,I]⟩
  have gr : GradedIdeal I := by
    intro g hg k
    have eq : g=0 := hg
    simp [eq,I]
  change (compressed I i) ((compressed I i).adjoint (coreMap I (core (term a)))) -
    (compressed I i).adjoint ((compressed I i) (coreMap I (core (term a))))=_
  rw [adjoint_embed gr rep,compressed_embed rep,compressed_embed rep,adjoint_embed gr rep]
  change coreMap I (core (X i * backward i (term a))) - coreMap I (core (backward i (X i*term a))) =
    (eigen a i:ℂ) • coreMap I (core (term a))
  rw [←map_sub,←map_smul]
  exact congrArg (coreMap I) (Subtype.ext (poly_eigen hn a i))

abbrev Mode (d : ℕ) := (k : ℕ) × Layer d (k+1)

theorem mode_injective : Function.Injective (fun a : Mode d => expOf a.2) := by
  rintro ⟨k,a⟩ ⟨l,b⟩ h
  have eq : a.val=b.val := congrArg (fun f : Exponent d => Finsupp.equivFunOnFinite f) h
  have degree : k+1=l+1 := a.property.symm.trans ((congrArg (fun f : Fin d → ℕ => ∑ i,f i) eq).trans b.property)
  obtain rfl : k=l := by omega
  exact congrArg (Sigma.mk k) (Subtype.ext eq)

def unit (a : Mode d) : quotient (⊥ : Ideal (Poly d)) := ((‖vector a.2‖⁻¹:ℝ):ℂ) • vector a.2

theorem orthonormal : Orthonormal ℂ (@unit d) := by
  constructor
  · intro a
    have pos : 0<‖vector a.2‖ := by
      rw [vector,norm_core]
      change 0 < daNorm (monomial (expOf a.2) 1 : Poly d)
      simp [daNorm,daWeight_pos]
    simp only [unit,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),inv_mul_cancel₀ pos.ne']
  · intro a b ne
    have ex : expOf a.2 ≠ expOf b.2 := fun h => ne (mode_injective h)
    have ort : inner (𝕜:=ℂ) (vector a.2) (vector b.2) = 0 := by
      rw [vector,vector,pair_core]
      simp [core,term,daPair,ex,Ne.symm ex]
    simp only [unit,inner_smul_left,inner_smul_right,ort,mul_zero]

theorem unit_eigen (a : Mode d) (i : Fin d) :
    commutator (⊥ : Ideal (Poly d)) i i (unit a)=(eigen a.2 i:ℂ) • unit a := by
  rw [unit,map_smul,commutator_eigen (Nat.zero_lt_succ _)]
  exact smul_comm .. 

theorem eigenvalue_divergence (r : ℕ) {i j : Fin (r+1)} (ne : i≠j) :
    ¬Summable (fun a : Mode (r+1) => |eigen a.2 i|^(r+1)) := by
  intro h
  have c := ((summable_sigma_of_nonneg (fun a : Mode (r+1) => pow_nonneg (abs_nonneg (eigen a.2 i)) (r+1))).mp h).2
  apply divergence r ne
  apply (summable_nat_add_iff 1).mp
  simpa only [tsum_fintype,block] using c

#print axioms eigenvalue_divergence
#print axioms orthonormal
#print axioms commutator_eigen
#print axioms divergence
#print axioms half
#print axioms count
end ADMath.FreeEndpointSharpness
