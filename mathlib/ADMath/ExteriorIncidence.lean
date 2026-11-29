import ADMath.ProjectiveFormGreen

/-! Canonical anticommutation of the constant exterior symbols in the very
same increasing-subset convention as the affine Dolbeault Green formula. -/
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace ADMath.ExteriorIncidence
open KahlerForm
variable {s : ℕ}

def wedge (i : Fin s) : Matrix (Face s) (Face s) ℂ := fun J K =>
  if i∈J ∧ J.erase i = K then sign K i else 0

def contract (i : Fin s) (f : Face s → ℂ) (K : Face s) : ℂ :=
  if i∈K then 0 else sign K i * f (insert i K)

theorem sign_sq (K : Face s) (i : Fin s) : sign K i * sign K i = 1 := by
  unfold sign
  rw [←mul_pow]
  norm_num

theorem sign_conj (K : Face s) (i : Fin s) : conj (sign K i) = sign K i := by simp [sign]

theorem sign_insert (K : Face s) (i j : Fin s) (hj : j∉K) :
    sign (insert j K) i = if j < i then -sign K i else sign K i := by
  unfold sign
  rw [Finset.filter_insert]
  by_cases h : j < i
  · simp only [h,if_true,Finset.card_insert_of_not_mem (by simp [hj] : j ∉ K.filter (fun l=>l < i)),pow_succ]
    ring
  · simp [h]

theorem wedge_mulVec (i : Fin s) (f : Face s → ℂ) (J : Face s) :
    (wedge i).mulVec f J = create i f J := by
  simp only [Matrix.mulVec,dotProduct,wedge,create]
  by_cases h : i∈J
  · simp [h,ite_mul]
  · simp [h]

theorem contraction_mulVec (i : Fin s) (f : Face s → ℂ) (K : Face s) :
    (wedge i).conjTranspose.mulVec f K = contract i f K := by
  simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,wedge,contract]
  by_cases hi : i∈K
  · rw [if_pos hi]
    apply Finset.sum_eq_zero
    intro J _
    have hn : ¬(i∈J ∧ J.erase i = K) := by
      rintro ⟨_,h⟩
      exact (J.not_mem_erase i) (h.symm ▸ hi)
    simp [hn]
  · rw [if_neg hi, Finset.sum_eq_single (insert i K)]
    · simp [hi,sign]
    · intro J _ ne
      have hn : ¬(i∈J ∧ J.erase i = K) := by
        rintro ⟨hj,h⟩
        exact ne (by rw [←h,Finset.insert_erase hj])
      simp [hn]
    · simp

private theorem off_diagonal (i j : Fin s) (ne : i ≠ j) (f : Face s → ℂ) (K : Face s) :
    contract i (create j f) K + create j (contract i f) K = 0 := by
  by_cases hj : j∈K
  · by_cases hi : i∈K
    · simp [contract,create,hj,hi,ne]
    · let L := K.erase j
      have hL : j∉L := K.not_mem_erase j
      have hiL : i∉L := by simp [L,hi]
      have e : K = insert j L := (Finset.insert_erase hj).symm
      have er : (insert i K).erase j = insert i L := Finset.erase_insert_of_ne ne
      have eq : sign K i = if j < i then -sign L i else sign L i := by
        conv_lhs => rw [e]
        exact sign_insert L i j hL
      change contract i (create j f) K + create j (contract i f) K = _
      simp only [contract,create,hi,if_false,hj,Finset.mem_insert,or_true,if_true,er,eq]
      change (if j < i then -sign L i else sign L i) * (sign (insert i L) j * f (insert i L)) +
          sign L j * (if i∈L then 0 else sign L i * f (insert i L)) = _
      rw [sign_insert L j i hiL,if_neg hiL]
      rcases lt_or_gt_of_ne ne with h|h <;> simp only [h,not_lt_of_gt h,if_false,if_true] <;> ring
  · by_cases hi : i∈K <;> simp [contract,create,hj,hi,Ne.symm ne]

theorem car_point (i j : Fin s) (f : Face s → ℂ) (K : Face s) :
    contract i (create j f) K + create j (contract i f) K = if i=j then f K else 0 := by
  by_cases ne : i=j
  · subst j
    by_cases hi : i∈K
    · simp only [contract,create,hi,if_pos,Finset.not_mem_erase,if_false,Finset.insert_erase hi,
        zero_add,←mul_assoc,sign_sq,one_mul]
    · simp only [contract,create,hi,if_false,Finset.mem_insert_self,if_true,Finset.erase_insert hi,
        add_zero,←mul_assoc,sign_sq,one_mul]
  · rw [if_neg ne]
    exact off_diagonal i j ne f K

theorem car (i j : Fin s) : (wedge i).conjTranspose * wedge j + wedge j * (wedge i).conjTranspose =
    if i=j then 1 else 0 := by
  apply Matrix.ext_of_mulVec_single
  intro J
  funext K
  rw [Matrix.add_mulVec,Pi.add_apply,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  simp_rw [wedge_mulVec,contraction_mulVec]
  rw [show (wedge j).mulVec (Pi.single J 1) = create j (Pi.single J 1) from funext (wedge_mulVec j _),
    show (wedge i).conjTranspose.mulVec (Pi.single J 1) = contract i (Pi.single J 1) from funext (contraction_mulVec i _),car_point]
  by_cases h : i=j <;> simp [h,Pi.single_apply,Matrix.one_apply,eq_comm]

#print axioms car
end ADMath.ExteriorIncidence
