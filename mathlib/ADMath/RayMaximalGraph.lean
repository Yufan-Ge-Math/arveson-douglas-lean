import ADMath.RayHilbertHorizontal

/-! The maximal graph in the original coefficient basis and its compatibility
with the actual contractive syzygy multipliers in each exterior degree. -/
noncomputable section
open Set Filter MeasureTheory MvPolynomial
open scoped Topology ContDiff ADMath.ProjectiveMeasure ADMath.ProjectiveChordal
namespace ADMath.RayMaximalGraph
open ProjectiveCurvature ProjectiveFormGreen ProjectiveCochainSections ProjectiveInvariance
open RayChartPair RayResolution RayPrecorrection RayHilbertSection RayHilbertHorizontal
open ExteriorDolbeault GluedDolbeault WeakExteriorDolbeault
variable {s : ℕ}

def mapField {q b : ℕ} (A : (Fin q → ℂ) →ₗ[ℂ] (Fin b → ℂ)) (f : Field s q) : Field s b :=
  fun z J => A (f z J)

theorem map_weak {q b : ℕ} (A : (Fin q → ℂ) →ₗ[ℂ] (Fin b → ℂ)) {f g : Field s q}
    (h : HasWeakOn univ f g) : HasWeakOn univ (mapField A f) (mapField A g) := by
  let matrix := fun (b : Fin b) (i : Fin q) (_ : Z s) => A (Pi.single i 1) b
  have e (u : Field s q) : mapField A u = matrixAction matrix u := by
    funext z J b
    have exp : u z J=∑ i, u z J i • (Pi.single i 1 : Fin q → ℂ) := by
      ext i; simp [Finset.sum_apply,Pi.single_apply,mul_ite]
    change A (u z J) b=_
    conv_lhs => rw [exp,map_sum]
    simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,matrixAction,matrix,mul_comm]
  rw [e,e]
  exact matrix_holomorphic isOpen_univ h matrix (fun _ _ => differentiableOn_const _)

theorem graph_iff (M : Model s) (V : Unitary s) (j p : ℕ) (B : FrameAt M V j)
    (u : Space M B p) (v : Space M B (p+1)) :
    (u,v)∈(ProjectiveMaximal.dbar p (Order M j) M.positive B.orth).graph ↔
      HasWeakOn univ (read M B p u) (read M B (p+1) v) := by
  unfold ProjectiveMaximal.dbar
  rw [WeakGaugeGraph.maximal_graph]
  constructor
  · intro h
    exact map_weak B.A.symm.toLinearMap h
  · intro h
    have w := map_weak B.A.toLinearMap h
    have e (p : ℕ) (u : Space M B p) : mapField B.A.toLinearMap (read M B p u) =
        WeakGaugeGraph.read (ProjectiveMaximal.actual p (Order M j) M.positive B.orth) u :=
      funext fun z => funext fun J => B.A.apply_symm_apply _
    rw [e,e] at w; exact w

def d (M : Model s) (V : Unitary s) (j : ℕ) (hj : j≤s) (B : FrameAt M V j) (C : FrameAt M V (j+1))
    (p : ℕ) (w : Space M C p) : Space M B p := (horiz_exists M V j hj B C p w).choose

theorem d_le (M : Model s) (V : Unitary s) (j : ℕ) (hj : j≤s) (B : FrameAt M V j) (C : FrameAt M V (j+1))
    (p : ℕ) (w : Space M C p) : ‖d M V j hj B C p w‖ ≤ ‖w‖ :=
  (horiz_exists M V j hj B C p w).choose_spec.1

theorem d_ae (M : Model s) (V : Unitary s) (j : ℕ) (hj : j≤s) (B : FrameAt M V j) (C : FrameAt M V (j+1))
    (p : ℕ) (w : Space M C p) : ∀ᵐ z ∂volume, ∀ J,
      read M B p (d M V j hj B C p w) z J = polynomialMap M V (j+1) z (read M C p w z J) :=
  (horiz_exists M V j hj B C p w).choose_spec.2

theorem d_graph (M : Model s) (V : Unitary s) (j : ℕ) (hj : j≤s) (B : FrameAt M V j) (C : FrameAt M V (j+1))
    (p : ℕ) (w : Space M C p) (v : Space M C (p+1))
    (h : (w,v)∈(ProjectiveMaximal.dbar p (Order M (j+1)) M.positive C.orth).graph) :
    (d M V j hj B C p w,d M V j hj B C (p+1) v)∈(ProjectiveMaximal.dbar p (Order M j) M.positive B.orth).graph := by
  rw [graph_iff] at h ⊢
  let D := fun i l (z : Z s) => eval (fun k => vec V z k) (M.B (j+1) l i)
  have eq := matrix_holomorphic isOpen_univ h D (fun i l => (hol_entry V _).differentiableOn)
  apply congr_ae isOpen_univ eq
  · filter_upwards [d_ae M V j hj B C p w] with z hz
    intro _
    exact funext (fun J => (hz J).symm)
  · filter_upwards [d_ae M V j hj B C (p+1) v] with z hz
    intro _
    exact funext (fun J => (hz J).symm)

theorem read_sub (M : Model s) (V : Unitary s) (j p : ℕ) (B : FrameAt M V j)
    (u v : Space M B p) :
    ∀ᵐ z ∂volume, ∀ J, read M B p (u-v) z J=read M B p u z J-read M B p v z J := by
  filter_upwards [Lp.coeFn_sub u.val v.val] with z hz
  intro J
  change B.A.symm (fun m => ProjectiveMaximal.component p J m
    (ProjectiveHilbertGauge.lin (ProjectiveHilbertGauge.decoder p (Order M j) M.r B.P z) ((u.val-v.val) z))) = _
  rw [hz,Pi.sub_apply,map_sub]
  unfold RayHilbertHorizontal.read
  apply Eq.trans _ (B.A.symm.map_sub _ _)
  apply congrArg B.A.symm
  funext m
  exact (ProjectiveMaximal.component p J m).map_sub _ _

theorem read_zero (M : Model s) (V : Unitary s) (j p : ℕ) (B : FrameAt M V j) :
    ∀ᵐ z ∂volume, ∀ J, read M B p 0 z J=0 := by
  filter_upwards [WeakGaugeGraph.read_zero (ProjectiveMaximal.actual p (Order M j) M.positive B.orth)] with z hz
  intro J
  unfold RayHilbertHorizontal.read
  rw [hz]; exact B.A.symm.map_zero

theorem read_ext (M : Model s) (V : Unitary s) (j p : ℕ) (B : FrameAt M V j) {u v : Space M B p}
    (h : ∀ᵐ z ∂volume, ∀ J, read M B p u z J=read M B p v z J) : u=v := by
  let A := ProjectiveMaximal.actual p (Order M j) M.positive B.orth
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h,HilbertGauge.realizes volume A.encode A.inverse A.left u,
    HilbertGauge.realizes volume A.encode A.inverse A.left v] with z hz hu hv
  rw [←hu,←hv]
  apply congrArg (A.encode z); apply A.separates
  intro J m
  exact congrFun (B.A.symm.injective (hz J)) m

theorem polynomial_square (M : Model s) (V : Unitary s) (j : ℕ) (z : Z s) (c : Fin (M.rank (j+2)) → ℂ) :
    polynomialMap M V j z (polynomialMap M V (j+1) z c)=0 := by
  funext i
  have h := congrArg (fun v : Fin (M.rank j) → Poly (s+1) => eval (fun l => vec V z l) (v i))
    (M.resolves.comp_zero j (fun k => MvPolynomial.C (c k)))
  simpa only [ResolutionStep.act,map_sum,map_mul,eval_C,map_zero,Pi.zero_apply] using h

theorem datum_read (M : Model s) (V : Unitary s) (j p : ℕ) (B : FrameAt M V j) (w : Space M B p)
    (f : Field s (M.rank (j+1))) (pure : ∀ z, Pure p (f z))
    (h : ProjectiveHilbertGauge.coeff p (Order M j) M.r B.P w=ᵐ[volume]
      (fun z => flatten p (fun J => B.A (f z J)))) :
    ∀ᵐ z ∂volume, read M B p w z = f z := by
  filter_upwards [h] with z hz
  have pu : Pure p (fun J => B.A (f z J)) := by intro J ne; change B.A (f z J)=0; rw [pure z J ne,map_zero]
  funext J
  change B.A.symm (unpack p (ProjectiveHilbertGauge.coeff p (Order M j) M.r B.P w z) J)=_
  rw [hz,unpack_flatten pu]; exact B.A.symm_apply_apply _

theorem top_graph (M : Model s) (V : Unitary s) (j p : ℕ) (B : FrameAt M V j) (w : Space M B p)
    (f : Field s (M.rank (j+1))) (sm : ∀ J m, ChartGreen.Smooth (fun z => f z J m))
    (h : ∀ᵐ z ∂volume, read M B p w z=f z) (closed : ∀ z, dbar f z=0) :
    (w,0)∈(ProjectiveMaximal.dbar p (Order M j) M.positive B.orth).graph := by
  rw [graph_iff]
  apply congr_ae isOpen_univ (of_smooth sm univ)
  · exact h.mono (fun _ e _ => e.symm)
  · filter_upwards [read_zero M V j (p+1) B] with z hz
    intro _; rw [closed]; exact funext (fun J => (hz J).symm)

theorem overlap_graph (M : Model s) (V : Unitary s) (j p : ℕ) (hj : j≤s) (B : FrameAt M V j) (C : FrameAt M V (j+1))
    (u : Space M B p) (v : Space M C (p+1)) (f : Field s (M.rank (j+1))) (g : Field s (M.rank (j+2)))
    (sm : ∀ J m, ChartGreen.Smooth (fun z => f z J m)) (h : ∀ᵐ z ∂volume, read M B p u z=f z)
    (g' : ∀ᵐ z ∂volume, read M C (p+1) v z=g z)
    (over : ∀ z, fiber (polynomialMap M V (j+1) z) (g z)=dbar f z) :
    (u,d M V j hj B C (p+1) v)∈(ProjectiveMaximal.dbar p (Order M j) M.positive B.orth).graph := by
  rw [graph_iff]
  apply congr_ae isOpen_univ (of_smooth sm univ)
  · exact h.mono (fun _ e _ => e.symm)
  · filter_upwards [g',d_ae M V j hj B C (p+1) v] with z hz he
    intro _; rw [←over]
    funext J
    rw [he,hz]; rfl

#print axioms polynomial_square
#print axioms overlap_graph
#print axioms d_graph
#print axioms read_ext
end ADMath.RayMaximalGraph
