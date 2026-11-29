import ADMath.CompoundJacobian

/-! Determinant coordinates for the project's signed exterior multiplication
and the finite Čech expression. -/
noncomputable section
open Matrix Set Equiv
open scoped ComplexConjugate
namespace ADMath.ExteriorCoordinates
open AlternatingGram ExteriorDolbeault GluedDolbeault ProjectiveCurvature
variable {s q p : ℕ}

def dropFace (J : Face s (p+1)) (b : Fin (p+1)) : Face s p :=
  ⟨J.val.erase (order J b),by unfold order; rw [Finset.card_erase_of_mem (J.val.orderEmbOfFin_mem J.property b),J.property,Nat.succ_sub_one]⟩

theorem order_omit (J : Face s (p+1)) (b : Fin (p+1)) :
    (fun k => order J (b.succAbove k)) = order (dropFace J b) := by
  apply Finset.orderEmbOfFin_unique
  · intro k
    exact Finset.mem_erase.mpr ⟨fun e => (Fin.succAbove_ne b k) ((order J).injective e),
      J.val.orderEmbOfFin_mem _ _⟩
  · exact (order J).strictMono.comp (Fin.strictMono_succAbove b)

theorem sign_order (J : Face s (p+1)) (b : Fin (p+1)) :
    KahlerForm.sign (J.val.erase (order J b)) (order J b)=(-1:ℂ)^(b:ℕ) := by
  unfold KahlerForm.sign; congr 1
  have e : ((J.val.erase (order J b)).filter (fun i => i<order J b)) = (Finset.Iio b).map (order J).toEmbedding := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_map,Finset.mem_Iio]
    constructor
    · rintro ⟨⟨_,hi⟩,lt⟩
      let a := (J.val.orderIsoOfFin J.property).symm ⟨i,hi⟩
      have he : order J a=i := congrArg Subtype.val ((J.val.orderIsoOfFin J.property).apply_symm_apply ⟨i,hi⟩)
      exact ⟨a,(order J).lt_iff_lt.mp (he ▸ lt),he⟩
    · rintro ⟨a,ha,rfl⟩
      have lt := (order J).strictMono ha
      exact ⟨⟨lt.ne,J.val.orderEmbOfFin_mem _ a⟩,lt⟩
  rw [e,Finset.card_map,Fin.card_Iio]

def rows : (p : ℕ) → Matrix (Fin p) (Fin s) ℂ → (Fin q → ℂ) → Form s q
  | 0,_,c => zeroForm c
  | p+1,X,c => wedge (X 0) (rows p (fun i => X i.succ) c)

theorem coordinates (p : ℕ) (X : Matrix (Fin p) (Fin s) ℂ) (c : Fin q → ℂ)
    (J : Face s p) (m : Fin q) :
    rows p X c J.val m=(X.submatrix id (order J)).det*c m := by
  classical
  induction p with
  | zero =>
    have em := Finset.card_eq_zero.mp J.property
    simp [rows,zeroForm,em]
  | succ p ih =>
    rw [rows,wedge_apply,Finset.sum_apply,Finset.sum_apply]
    let term (i : Fin s) := X 0 i * KahlerForm.create i (fun J => rows p (fun b => X b.succ) c J m) J.val
    change (∑ i, term i)=_
    have sub : (∑ i, term i)=∑ i : J.val, term i.val := by
      rw [←Finset.sum_subtype J.val (fun _ => Iff.rfl)]
      exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [term,KahlerForm.create,hi])).symm
    rw [sub,←(J.val.orderIsoOfFin J.property).toEquiv.sum_comp,Matrix.det_succ_row_zero,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    change term (order J b)=_
    have hmem : order J b∈J.val := J.val.orderEmbOfFin_mem J.property b
    simp only [term,KahlerForm.create,hmem,if_true]
    change X 0 (order J b) * (KahlerForm.sign (J.val.erase (order J b)) (order J b) *
      rows p (fun k => X k.succ) c (dropFace J b).val m) = _
    rw [ih,sign_order]
    simp only [Matrix.submatrix_submatrix,Matrix.submatrix_apply,id_eq]
    have e : ((Matrix.of (fun i k => X i.succ k)).submatrix id (order (dropFace J b))).det =
        (X.submatrix Fin.succ (fun k => order J (b.succAbove k))).det := by rw [order_omit]; rfl
    change X 0 (order J b)*(_*(((Matrix.of (fun i k => X i.succ k)).submatrix id (order (dropFace J b))).det*c m))=_
    rw [e]; simp only [Function.id_comp,Function.comp_def,id_eq]; ring

def sumRows {ι : Type*} [Fintype ι] (A : ι → Fin s → ℂ) (p : ℕ) (u : List ι → Fin q → ℂ) :=
  Cech.evaluate (List.replicate p (fun i => (wedge (q:=q) (A i)).toAddMonoidHom)) (fun l => zeroForm (u l))

theorem expansion {ι : Type*} [Fintype ι] (A : ι → Fin s → ℂ) (p : ℕ) (u : List ι → Fin q → ℂ) :
    sumRows A p u = ∑ b : Fin p → ι, rows p (fun k => A (b k)) (u (List.ofFn b)) := by
  classical
  induction p generalizing u with
  | zero =>
    simp [sumRows,Cech.evaluate,rows]
  | succ p ih =>
    change Cech.evaluate (List.replicate (p+1) _) _=_
    rw [List.replicate_succ,Cech.evaluate,←(Fin.consEquiv (fun _ : Fin (p+1) => ι)).sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    change wedge (A i) (sumRows A p (fun l => u (i::l)))=_
    rw [ih,map_sum]
    apply Finset.sum_congr rfl
    intro b _
    change wedge (A i) (rows p _ (u (i::List.ofFn b))) = rows (p+1) (fun k => A ((Fin.cons i b : Fin (p+1) → ι) k)) (u (List.ofFn (Fin.cons i b : Fin (p+1) → ι)))
    simp only [rows,Fin.cons_zero,Fin.cons_succ,List.ofFn_cons]

theorem transform_rows (X : Matrix (Fin p) (Fin s) ℂ) (T : Matrix (Fin s) (Fin s) ℂ)
    (c : Fin q → ℂ) (K : Face s p) (m : Fin q) :
    rows p (X*(T.map (starRingEnd ℂ))) c K.val m =
      ∑ J : Face s p, CompoundJacobian.pull p T K J * rows p X c J.val m := by
  classical
  simp only [coordinates,CompoundJacobian.pull]
  let Y := (T.map (starRingEnd ℂ)).submatrix id (order K)
  have det (J : Face s p) : (rightMinor Y (order J)).det = conj ((T.submatrix (order J) (order K)).det) := by
    exact ((starRingEnd ℂ).map_det _).symm
  have hb := CompoundJacobian.sorted_binet X Y
  rw [←show X*Y=(X*(T.map (starRingEnd ℂ))).submatrix id (order K) from by ext; rfl,←hb,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro J _
  rw [det]
  change (X.submatrix id (order J)).det * _ * _ = _ * ((X.submatrix id (order J)).det * _)
  ring

theorem transform_sum {ι : Type*} [Fintype ι] (A : ι → Fin s → ℂ) (p : ℕ)
    (T : Matrix (Fin s) (Fin s) ℂ) (u : List ι → Fin q → ℂ) (K : Face s p) (m : Fin q) :
    sumRows (fun i k => ∑ l, A i l * conj (T l k)) p u K.val m =
      ∑ J : Face s p, CompoundJacobian.pull p T K J * sumRows A p u J.val m := by
  rw [expansion,expansion]
  simp only [Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact transform_rows (fun k => A (b k)) T _ K m

#print axioms transform_sum
#print axioms coordinates
end ADMath.ExteriorCoordinates
