import ADMath.AffineChart
import ADMath.Descent
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Uniqueness

/-! Polynomial injectivity at the last resolution stage implies injectivity
on continuous sections on every open affine chart. Pivot elimination
produces a single nonzero polynomial on whose complement the evaluated
matrix is injective. -/
noncomputable section
open MvPolynomial Set Filter
namespace ADMath.TerminalClosure
variable {s r c : ℕ}

private def applyRows {K : Type*} [CommRing K] (B : Fin c → Fin r → K)
    (x : Fin c → K) (i : Fin r) : K := ∑ j, B j i * x j

private def schur {K : Type*} [CommRing K] (B : Fin (c+1) → Fin r → K)
    (i₀ : Fin r) (j : Fin c) (i : Fin r) : K :=
  B 0 i₀ * B j.succ i - B j.succ i₀ * B 0 i

private theorem schur_act {K : Type*} [CommRing K] (B : Fin (c+1) → Fin r → K)
    (i₀ : Fin r) (x : Fin c → K) (i : Fin r) :
    applyRows (schur B i₀) x i = B 0 i₀ * (∑ j, B j.succ i * x j) -
      B 0 i * (∑ j, B j.succ i₀ * x j) := by
  simp only [applyRows,schur,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

private theorem injective_of_kernel {K : Type*} [CommRing K] (B : Fin c → Fin r → K)
    (h : ∀ x, applyRows B x = 0 → x = 0) : Function.Injective (applyRows B) := by
  intro x y he
  apply sub_eq_zero.mp
  apply h
  funext i
  have eq := congrFun he i
  simp only [applyRows,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,Pi.zero_apply]
  exact sub_eq_zero.mpr eq

private theorem schur_injective {K : Type*} [CommRing K] [IsDomain K]
    {B : Fin (c+1) → Fin r → K} (hi : Function.Injective (applyRows B)) (i₀ : Fin r)
    (hp : B 0 i₀ ≠ 0) : Function.Injective (applyRows (schur B i₀)) := by
  apply injective_of_kernel
  intro x hx
  let u : Fin (c+1) → K := Fin.cons (-(∑ j : Fin c, B j.succ i₀ * x j)) (fun j => B 0 i₀ * x j)
  have hu : applyRows B u = applyRows B 0 := by
    funext i
    have e := congrFun hx i
    rw [schur_act] at e
    change _ = 0 at e
    simp only [applyRows,u,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
      Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,mul_neg]
    have factor : (∑ j, B j.succ i * (B 0 i₀ * x j)) = B 0 i₀ * ∑ j, B j.succ i * x j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [factor]; linear_combination e
  have h := hi hu
  funext j
  exact (mul_eq_zero.mp (show B 0 i₀ * x j = 0 from congrFun h j.succ)).resolve_left hp

private theorem injective_from_schur {K : Type*} [CommRing K] [IsDomain K]
    {B : Fin (c+1) → Fin r → K} {i₀ : Fin r} (hp : B 0 i₀ ≠ 0)
    (hi : Function.Injective (applyRows (schur B i₀))) : Function.Injective (applyRows B) := by
  apply injective_of_kernel
  intro x hx
  have row (i : Fin r) : B 0 i * x 0 + ∑ j : Fin c, B j.succ i * x j.succ = 0 := by
    simpa only [applyRows,Fin.sum_univ_succ,Pi.zero_apply] using congrFun hx i
  have tail : (fun j : Fin c => x j.succ) = 0 := by
    apply hi
    funext i
    rw [schur_act]
    simp only [applyRows,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
    linear_combination B 0 i₀ * row i - B 0 i * row i₀
  have hh := row i₀
  simp only [show (∑ j : Fin c, B j.succ i₀ * x j.succ) = 0 from Finset.sum_eq_zero
    (fun j _ => by rw [show x j.succ = 0 from congrFun tail j,mul_zero]),add_zero] at hh
  funext j
  exact Fin.cases ((mul_eq_zero.mp hh).resolve_left hp) (fun i => congrFun tail i) j

theorem exists_regular_polynomial (B : Fin c → ResolutionStep.Rows s r)
    (hi : Function.Injective (ResolutionStep.act B)) :
    ∃ p : Poly s, p ≠ 0 ∧ ∀ z : Fin s → ℂ, eval z p ≠ 0 →
      Function.Injective (fun x : Fin c → ℂ => fun i => ∑ j, eval z (B j i) * x j) := by
  classical
  induction c with
  | zero => exact ⟨1,one_ne_zero,fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  | succ c ih =>
    change Function.Injective (applyRows B) at hi
    have first : ∃ i, B 0 i ≠ 0 := by
      by_contra! h
      let x : Fin (c+1) → Poly s := Fin.cons 1 0
      have he : applyRows B x = applyRows B 0 := by
        funext i
        simp [applyRows,x,Fin.sum_univ_succ,h]
      exact one_ne_zero (congrFun (hi he) 0)
    obtain ⟨i,hi₀⟩ := first
    obtain ⟨q,hq,safe⟩ := ih (schur B i) (schur_injective hi i hi₀)
    refine ⟨B 0 i * q,mul_ne_zero hi₀ hq,fun z hz => ?_⟩
    rw [map_mul] at hz
    apply injective_from_schur (i₀ := i) (left_ne_zero_of_mul hz)
    have eq : schur (fun j k => eval z (B j k)) i = fun j k => eval z (schur B i j k) := by
      funext j k
      simp [schur]
    rw [eq]
    exact safe z (right_ne_zero_of_mul hz)

private theorem analytic (p : Poly s) (x : Fin s → ℂ) :
    AnalyticAt ℂ (fun z => eval z p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact analyticAt_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul ((ContinuousLinearMap.proj i : (Fin s → ℂ) →L[ℂ] ℂ).analyticAt x)

theorem dense_nonvanishing {p : Poly s} (hp : p ≠ 0) :
    Dense {z : Fin s → ℂ | eval z p ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U hU ⟨z,hz⟩
  by_contra hn
  have he : (fun w => eval w p) =ᶠ[nhds z] 0 := by
    filter_upwards [hU.mem_nhds hz] with w hw
    by_contra h
    exact hn ⟨w,hw,h⟩
  have ha : AnalyticOnNhd ℂ (fun w => eval w p) univ := fun w _ => analytic p w
  have whole := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ z) he
  apply hp
  apply MvPolynomial.funext
  intro w
  simpa only [map_zero] using whole (mem_univ w)

/-- This dense open set is allowed to omit singular fibers of the matrix. -/
theorem dense_open_injective (B : Fin c → ResolutionStep.Rows s r)
    (hi : Function.Injective (ResolutionStep.act B)) :
    ∃ U : Set (Fin s → ℂ), IsOpen U ∧ Dense U ∧
      ∀ z ∈ U, Function.Injective (fun x : Fin c → ℂ => fun i => ∑ j, eval z (B j i)*x j) := by
  obtain ⟨p,hp,regular⟩ := exists_regular_polynomial B hi
  exact ⟨_, isOpen_ne_fun (continuous_iff_continuousAt.mpr (fun x => (analytic p x).continuousAt))
    continuous_const, dense_nonvanishing hp, regular⟩

/-- The polynomial matrix acts injectively on sections whose coefficients
are continuous on any open subset of the affine chart. -/
theorem continuous_sections (B : Fin c → ResolutionStep.Rows s r)
    (hi : Function.Injective (ResolutionStep.act B)) {U : Set (Fin s → ℂ)} (hU : IsOpen U)
    {f g : U → Fin c → ℂ} (hf : Continuous f) (hg : Continuous g)
    (eqn : ∀ z : U, ∀ i, ∑ j, eval z.val (B j i)*f z j = ∑ j, eval z.val (B j i)*g z j) :
    f = g := by
  obtain ⟨V,_,hd,regular⟩ := dense_open_injective B hi
  have hsub : Dense ((Subtype.val : U → _) ⁻¹' V) := hd.preimage hU.isOpenMap_subtype_val
  have equal : ((Subtype.val : U → _) ⁻¹' V) ⊆ {z | f z = g z} :=
    fun z hz => regular z.val hz (funext (eqn z))
  funext z
  exact closure_minimal equal (isClosed_eq hf hg) (hsub z)

/-- At the last stage of the original homogeneous resolution, restriction
to a chart and to an open subset gives a trivial kernel on continuous
form coefficients, for every form index. -/
theorem resolution_terminal {I : Ideal (Poly (s+1))} {D : ℕ} {n : ℕ → ℕ}
    {B : (j : ℕ) → Fin (n (j+1)) → ResolutionStep.Rows (s+1) (n j)}
    (hb : ResolutionFamily.Resolves I D n B) {U : Set (Fin s → ℂ)} (hU : IsOpen U)
    {ι : Type*} {v : ι → U → Fin (n ((s+1)+1)) → ℂ} (hv : ∀ J, Continuous (v J))
    (cycle : ∀ J (z : U) i, ∑ k, eval z.val (AffineChart.mat (B (s+1)) k i) * v J z k = 0) :
    v = 0 := by
  funext J
  apply continuous_sections (AffineChart.mat (B (s+1))) (AffineChart.resolution_chart hb).2 hU (hv J) continuous_const
  intro z i
  simpa using cycle J z i

#print axioms exists_regular_polynomial
#print axioms dense_open_injective
#print axioms continuous_sections
#print axioms resolution_terminal
/-- An atlas of continuous coefficient functions detects injectivity of
the last differential. Only separation by the top coefficient maps and
compatibility with the actual matrices are required of the chart maps. -/
theorem injective_in_charts {X Y A : Type*} {c r : A → ℕ} {U : A → Set (Fin s → ℂ)}
    (hU : ∀ a, IsOpen (U a)) (B : (a : A) → Fin (c a) → ResolutionStep.Rows s (r a))
    (hi : ∀ a, Function.Injective (ResolutionStep.act (B a)))
    (T : X → Y) (top : X → (a : A) → U a → Fin (c a) → ℂ)
    (prev : Y → (a : A) → U a → Fin (r a) → ℂ)
    (separate : Function.Injective top) (hc : ∀ x a, Continuous (top x a))
    (charts : ∀ x a (z : U a) i, prev (T x) a z i =
      ∑ j, eval z.val (B a j i)*top x a z j) : Function.Injective T := by
  intro x y h
  apply separate
  funext a
  apply continuous_sections (B a) (hi a) (hU a) (hc x a) (hc y a)
  intro z i
  rw [←charts,←charts,h]

theorem terminal_closed_on_charts {E : ℕ → ℕ → Type*} [∀ j q, NormedAddCommGroup (E j q)]
    {X : Type*} [AddCommGroup X] (δ : Descent.AugmentedComplex E X) {n : ℕ}
    (v : E n n) (w : E (n+1) (n+1))
    (boundary : δ.horizontal n (n+1) w = δ.vertical n n v)
    {A : Type*} {c r : A → ℕ} {U : A → Set (Fin s → ℂ)} (hU : ∀ a, IsOpen (U a))
    (B : (a : A) → Fin (c a) → ResolutionStep.Rows s (r a))
    (hi : ∀ a, Function.Injective (ResolutionStep.act (B a)))
    (top : E (n+1) (n+2) → (a : A) → U a → Fin (c a) → ℂ)
    (prev : E n (n+2) → (a : A) → U a → Fin (r a) → ℂ)
    (separate : Function.Injective top) (hc : ∀ x a, Continuous (top x a))
    (charts : ∀ x a (z : U a) i, prev (δ.horizontal n (n+2) x) a z i =
      ∑ j, eval z.val (B a j i)*top x a z j) :
    δ.vertical (n+1) (n+1) w = 0 :=
  Descent.terminal_closed_of_injective δ v w boundary
    (injective_in_charts hU B hi _ top prev separate hc charts)

#print axioms terminal_closed_on_charts
end ADMath.TerminalClosure
