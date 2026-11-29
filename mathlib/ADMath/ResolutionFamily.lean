import ADMath.ResolutionTower

/-! Uniform ranks, the bottom truncation and exact polynomial resolutions
with fixed matrix sizes throughout a fixed Hilbert-function family. -/
noncomputable section
open MvPolynomial
namespace ADMath.ResolutionFamily
open KoszulStrands FilteredKoszul InitialIdeals LinearGeneration IdealLimits ResolutionStep ResolutionStages ResolutionTower
variable {d r c : ℕ}

def rowEquiv (k : ℕ) : homogeneousSpace d r k ≃ₗ[ℂ] (Fin r → degreeSpace d k) where
  toFun x i := ⟨x.val i,x.property i⟩
  invFun x := ⟨fun i => (x i).val,fun i => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evalMap (g : Fin c → Rows d r) : Rows d c →ₗ[Poly d] Rows d r where
  toFun := act g
  map_add' _ _ := by funext i; simp [act,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    change act g (times a x) = times a (act g x)
    exact act_times g a x

def degreeMap {M : Family d r} {g : Fin c → Rows d r} (P : Presents M g) (k : ℕ) :
    homogeneousSpace d c k →ₗ[ℂ] M k :=
  (((evalMap g).restrictScalars ℂ).comp (homogeneousSpace d c k).subtype).codRestrict (M k)
    (fun x => P.maps k x.val x.property)

theorem kernel_dimension {M : Family d r} {g : Fin c → Rows d r} (P : Presents M g)
    (k : ℕ) : Module.finrank ℂ (kernelFamily g k) =
      c * Module.finrank ℂ (degreeSpace d (k+1)) - Module.finrank ℂ (M (k+1)) := by
  let H := homogeneousSpace d c (k+1)
  let K := kernelFamily g k
  let f := degreeMap P (k+1)
  letI : FiniteDimensional ℂ H := finite_slice (n := k+1) (fun _ hx => hx)
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨u,hu,he⟩ := P.onto _ x.val x.property
    exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  have le : K ≤ H := fun _ hx => hx.1
  have ker : LinearMap.ker f = K.comap H.subtype := by
    ext x
    change f x = 0 ↔ homogeneous (k+1) x.val ∧ act g x.val = 0
    exact ⟨fun eq => ⟨x.property,congrArg Subtype.val eq⟩,fun h => Subtype.ext h.2⟩
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,ker,(Submodule.comapSubtypeEquivOfLe le).finrank_eq] at h
  have dim : Module.finrank ℂ H = c * Module.finrank ℂ (degreeSpace d (k+1)) := by
    rw [(rowEquiv (d := d) (r := c) (k+1)).finrank_eq,Module.finrank_pi_fintype]
    simp
  change Module.finrank ℂ (M (k+1)) + Module.finrank ℂ (kernelFamily g k) = Module.finrank ℂ H at h
  rw [dim] at h
  exact (Nat.sub_eq_of_eq_add (by simpa [add_comm] using h.symm)).symm

def bottomEquiv (I : Ideal (Poly d)) (D k : ℕ) : slices I D k ≃ₗ[ℂ] idealSlice I (D+k) where
  toFun x := ⟨⟨x.val 0,x.property.2⟩,x.property.1⟩
  invFun x := ⟨fun _ => x.val.val,⟨x.property,x.val.property⟩⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.val (Subsingleton.elim 0 i))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dimensions of all higher syzygy slices are forced by the ordinary
Hilbert function, starting with the truncated ideal and applying rank-nullity. -/
def dimensions (d D : ℕ) (H : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,k => Module.finrank ℂ (degreeSpace d (D+k)) - H (D+k)
  | j+1,k => dimensions d D H j 0 * Module.finrank ℂ (degreeSpace d (k+1)) -
      dimensions d D H j (k+1)

def sizes (d D : ℕ) (H : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => dimensions d D H j 0

theorem tower_dimensions (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) (D : ℕ)
    (H : ℕ → ℕ) (hilb : ∀ n, hilbertValue I n = H n) (reg) (j k : ℕ) :
    Module.finrank ℂ ((stages m (base I D reg) j).2.M k) = dimensions d D H j k := by
  induction j generalizing k with
  | zero =>
    change Module.finrank ℂ (slices I D k) = _ - _
    rw [(bottomEquiv I D k).finrank_eq,← hilb]
    have h := Submodule.finrank_quotient_add_finrank (idealSlice I (D+k))
    dsimp [hilbertValue]
    omega
  | succ j ih =>
    let T := (stages m (base I D reg) j).2
    change Module.finrank ℂ (kernelFamily T.cols k) = _
    rw [kernel_dimension T.presents]
    change Module.finrank ℂ (T.M 0) * _ - Module.finrank ℂ (T.M (k+1)) = _
    rw [show Module.finrank ℂ (T.M 0) = _ from ih 0,
      show Module.finrank ℂ (T.M (k+1)) = _ from ih (k+1)]
    rfl

def truncated (I : Ideal (Poly d)) (D : ℕ) (h : Poly d) : Prop :=
  h ∈ I ∧ ∀ k < D, homogeneousComponent k h = 0

theorem bottom_image (m : MonomialOrder (Fin d)) (I : Ideal (Poly d)) (D : ℕ)
    (reg) (gr : GradedIdeal I) (h : Poly d) :
    (∃ u, act (cols m (base I D reg) 0) u = (fun _ : Fin 1 => h)) ↔ truncated I D h := by
  let A := base I D reg
  let g : Fin (ranks m A 1) → Rows d 1 := cols m A 0
  have gen (i) : g i 0 ∈ I ∧ (g i 0).IsHomogeneous D := by
    simpa only [Nat.add_zero] using (show g i ∈ slices I D 0 from basisList_mem _ _ i)
  constructor
  · rintro ⟨u,eu⟩
    change act g u = _ at eu
    have e : h = ∑ i, g i 0 * u i := (congrFun eu 0).symm
    refine ⟨e ▸ I.sum_mem (fun i _ => I.mul_mem_right _ (gen i).1),?_⟩
    intro k hk
    rw [e,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    conv in (u i) => rw [← sum_homogeneousComponent (u i)]
    rw [Finset.mul_sum,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [homogeneousComponent_of_mem ((gen i).2.mul (homogeneousComponent_isHomogeneous j (u i)))]
    simp [show k ≠ D+j by omega]
  · rintro ⟨hi,low⟩
    have lift (k : ℕ) : ∃ u, act g u = (fun _ : Fin 1 => homogeneousComponent k h) := by
      by_cases hd : D ≤ k
      · have M : (fun _ : Fin 1 => homogeneousComponent k h) ∈ A.M (k-D) :=
          ⟨gr h hi k,by simpa only [Nat.add_sub_of_le hd] using homogeneousComponent_isHomogeneous k h⟩
        obtain ⟨u,_,eq⟩ := A.presents.onto _ _ M
        exact ⟨u,eq⟩
      · refine ⟨0,?_⟩
        rw [act_zero,low k (by omega)]
        rfl
    choose u hu using lift
    refine ⟨∑ k ∈ Finset.range (h.totalDegree+1), u k,?_⟩
    change act g _ = _
    rw [act_sum]
    funext i
    simpa only [Finset.sum_apply,hu] using sum_homogeneousComponent h

/-- Finite exactness, the graded bottom image, and the degrees of the matrix
entries. B is stored column-first. Level zero is the one-row polynomial ring. -/
structure Resolves (I : Ideal (Poly d)) (D : ℕ) (n : ℕ → ℕ)
    (B : (j : ℕ) → Fin (n (j+1)) → Rows d (n j)) : Prop where
  bottom : ∀ h : Poly d, (∃ u, act (B 0) u = fun _ => h) ↔ truncated I D h
  degrees : ∀ j i l, (B j i l).IsHomogeneous (if j=0 then D else 1)
  comp_zero : ∀ j x, act (B j) (act (B (j+1)) x) = 0
  exact : ∀ j < d, ∀ x, act (B j) x = 0 → ∃ y, act (B (j+1)) y = x
  top_injective : Function.Injective (act (B d))

/-- For a fixed Hilbert function one set of finite free ranks and one
truncation degree work for every homogeneous ideal in the family. -/
theorem uniform_linear_resolution (m : MonomialOrder (Fin d)) (H : ℕ → ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ I : Ideal (Poly d), GradedIdeal I → (∀ n, hilbertValue I n = H n) →
      ∃ B : (j : ℕ) → Fin (sizes d D H (j+1)) → Rows d (sizes d D H j),
        Resolves I D (sizes d D H) B := by
  obtain ⟨D,hD,regular⟩ := uniform_koszul_exact m H
  refine ⟨D,hD,fun I gr hi => ?_⟩
  let reg := regular I hi
  let A := base I D reg
  have rankEq : ranks m A = sizes d D H := by
    funext j
    cases j with
    | zero => rfl
    | succ j => exact tower_dimensions m I D H hi reg j 0
  have existsB : ∃ B, Resolves I D (ranks m A) B := by
    refine ⟨cols m A,?_,?_,?_,?_,?_⟩
    · exact bottom_image m I D reg gr
    · exact entry_degree m A
    · exact consecutive m A
    · exact fun j _ => exact_at m A j
    · exact injective_top m A
  exact rankEq ▸ existsB

#print axioms kernel_dimension
#print axioms bottom_image
#print axioms uniform_linear_resolution
end ADMath.ResolutionFamily
