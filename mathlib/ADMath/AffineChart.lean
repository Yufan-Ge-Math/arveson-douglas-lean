import ADMath.ResolutionFamily
import ADMath.GradedPieces
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Passing a graded polynomial resolution to the affine chart z₀ = 1.
A matrix with homogeneous entries of one common degree has graded image.
Multiplication by 1-z₀ is injective on its cokernel, even with nilpotents. -/
noncomputable section
open MvPolynomial
namespace ADMath.AffineChart
open ResolutionStep ResolutionStages ResolutionTower ResolutionFamily
variable {s r c e : ℕ}

def restrict (s : ℕ) : Poly (s+1) →+* Poly s :=
  (Polynomial.evalRingHom 1).comp (finSuccEquiv ℂ s).toRingEquiv.toRingHom

def lift (p : Poly s) : Poly (s+1) := (finSuccEquiv ℂ s).symm (Polynomial.C p)

@[simp] theorem restrict_lift (p : Poly s) : restrict s (lift p) = p := by
  simp [restrict,lift]

def t (s : ℕ) : Poly (s+1) := 1 - X 0

@[simp] theorem restrict_t (s : ℕ) : restrict s (t s) = 0 := by
  simp [restrict,t,finSuccEquiv_X_zero]

theorem ker_chart {p : Poly (s+1)} (hp : restrict s p = 0) : ∃ q, p = t s*q := by
  have dv : Polynomial.X - Polynomial.C (1 : Poly s) ∣ finSuccEquiv ℂ s p :=
    Polynomial.dvd_iff_isRoot.mpr hp
  obtain ⟨g,eg⟩ := dv
  refine ⟨-(finSuccEquiv ℂ s).symm g,(finSuccEquiv ℂ s).injective ?_⟩
  simp only [map_mul,map_neg,AlgEquiv.apply_symm_apply,t,map_sub,map_one,finSuccEquiv_X_zero]
  rw [eg,map_one]
  ring

def vec (u : Rows (s+1) c) : Rows s c := fun i => restrict s (u i)

def mat (B : Fin c → Rows (s+1) r) : Fin c → Rows s r := fun i => vec (B i)

theorem vec_act (B : Fin c → Rows (s+1) r) (x : Rows (s+1) c) :
    vec (act B x) = act (mat B) (vec x) := by
  funext i
  simp [act,vec,mat]

theorem in_image_component {B : Fin c → Rows (s+1) r} {D : ℕ}
    (hb : ∀ i j, (B i j).IsHomogeneous D) (x : Rows (s+1) c) (n : ℕ) :
    ∃ v, act B v = component n (act B x) := by
  by_cases hn : D ≤ n
  · refine ⟨component (n-D) x,?_⟩
    rw [act_component hb,Nat.add_sub_of_le hn]
  · refine ⟨0,?_⟩
    rw [act_zero]
    funext j
    simp only [component,act,map_sum,Pi.zero_apply]
    symm
    exact Finset.sum_eq_zero fun i _ => (GradedPieces.component_mul n D (hb i j) _).trans (if_neg hn)

theorem in_image_cancel {B : Fin c → Rows (s+1) r} {D : ℕ}
    (hb : ∀ i j, (B i j).IsHomogeneous D) {u : Rows (s+1) r} {z}
    (hz : act B z = times (t s) u) : ∃ v, act B v = u := by
  have step (n : ℕ) : ∃ v, act B v = component n u := by
    induction n with
    | zero =>
      obtain ⟨v,hv⟩ := in_image_component hb z 0
      refine ⟨v, hv.trans ?_⟩
      rw [hz]
      funext i
      simp only [component,times,t,sub_mul,one_mul,map_sub,
        GradedPieces.component_mul 0 1 (isHomogeneous_X ℂ (0 : Fin (s+1))),if_neg (by decide : ¬1≤0),sub_zero]
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb'⟩ := in_image_component hb z (n+1)
      refine ⟨b + times (X 0) a,?_⟩
      have addAct (v w : Rows (s+1) c) : act B (v+w) = act B v + act B w := by
        funext i; simp [act,mul_add,Finset.sum_add_distrib]
      rw [addAct,act_times,ha,hb',hz]
      funext i
      simp only [component,times,t,Pi.add_apply,sub_mul,one_mul,map_sub,
        GradedPieces.component_mul (n+1) 1 (isHomogeneous_X ℂ (0 : Fin (s+1))),
        if_pos (by omega : 1≤n+1),Nat.succ_sub_one,sub_add_cancel]
  choose v hv using step
  refine ⟨∑ k ∈ Finset.range (maxDegree u+1), v k,?_⟩
  rw [act_sum]
  simpa only [hv] using decompose u

theorem lift_chart_cycle {B : Fin c → Rows (s+1) r} {D : ℕ}
    (hb : ∀ i j, (B i j).IsHomogeneous D) (x : Rows s c) (hx : act (mat B) x = 0) :
    ∃ w, act B w = 0 ∧ vec w = x := by
  let z : Rows (s+1) c := fun i => lift (x i)
  have hz : vec z = x := funext fun i => restrict_lift _
  have h0 : vec (act B z) = 0 := by rw [vec_act,hz,hx]
  choose u hu using fun i => ker_chart (congrFun h0 i)
  obtain ⟨a,ha⟩ := in_image_cancel hb (show act B z = times (t s) u from funext hu)
  refine ⟨z-times (t s) a,?_,?_⟩
  · rw [act_sub,act_times,ha,funext hu]
    exact sub_self _
  · funext i
    simp [vec,z,times]

theorem exact_chart {B : Fin c → Rows (s+1) r} {C : Fin e → Rows (s+1) c} {D : ℕ}
    (hb : ∀ i j, (B i j).IsHomogeneous D)
    (he : ∀ w, act B w = 0 → ∃ v, act C v = w)
    (x : Rows s c) (hx : act (mat B) x = 0) : ∃ y, act (mat C) y = x := by
  obtain ⟨w,hw,rfl⟩ := lift_chart_cycle hb x hx
  obtain ⟨v,rfl⟩ := he w hw
  exact ⟨vec v,(vec_act C v).symm⟩

theorem injective_chart {B : Fin c → Rows (s+1) r} {D : ℕ}
    (hb : ∀ i j, (B i j).IsHomogeneous D) (hi : Function.Injective (act B)) :
    Function.Injective (act (mat B)) := by
  intro x y eqn
  obtain ⟨w,hw,he⟩ := lift_chart_cycle hb (x-y) (by rw [act_sub,eqn,sub_self])
  have w0 := hi (hw.trans (act_zero B).symm)
  rw [w0] at he
  exact sub_eq_zero.mp (he.symm.trans (funext fun _ => map_zero _))

/-- All polynomial syzygies remain exact, with injective terminal map, on
the standard affine chart of the given projective resolution. -/
theorem resolution_chart {I : Ideal (Poly (s+1))} {D : ℕ} {n : ℕ → ℕ}
    {B : (j : ℕ) → Fin (n (j+1)) → Rows (s+1) (n j)} (h : Resolves I D n B) :
    (∀ j < s+1, ∀ x, act (mat (B j)) x = 0 → ∃ y, act (mat (B (j+1))) y = x) ∧
      Function.Injective (act (mat (B (s+1)))) :=
  ⟨fun j hj => exact_chart (h.degrees j) (h.exact j hj),
    injective_chart (h.degrees _) h.top_injective⟩

#print axioms resolution_chart
#print axioms exact_chart
#print axioms injective_chart
end ADMath.AffineChart
