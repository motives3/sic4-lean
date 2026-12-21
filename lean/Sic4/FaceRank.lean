import Sic4.SignRows
import Sic4.OrientedField
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Three common anchors leave at most two dimensions for a Gram
difference on the observed labels. A flipped triple there has zero
real trace. The other entries of the two systems are unrestricted. -/

namespace Sic4.SIC
open Matrix Finset
open scoped Matrix ComplexOrder

variable (S T : SIC)

/-- Extend the second list off the observed labels so that all three
anchor rows agree globally. The auxiliary columns need not be unit vectors. -/
private theorem face_extension (U A : Finset Label) (three : U.card = 3)
    (agree : ∀ i ∈ U, ∀ j ∈ U ∪ A, S.signGram i j = T.signGram i j) :
    ∃ M : Matrix Label Label ℂ, (S.signGram - M).rank ≤ 2 ∧
      ∀ i ∈ A, ∀ j ∈ A, M i j = T.signGram i j := by
  let B : Matrix (Fin 4) U ℂ := .of fun k i => T.v i.val k
  have sur : Function.Surjective Bᴴ.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    apply (Submodule.finrank_le _).antisymm
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, three]
    change 3 ≤ Bᴴ.rank
    rw [rank_conjTranspose, rank_eq_finrank_span_cols]
    refine (T.trade_span_three U three.ge).trans (Submodule.finrank_mono (Submodule.span_mono ?_))
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
  have ex (j : Label) : ∃ v : Vec, (j ∈ U ∪ A → v = T.v j) ∧
      ∀ i ∈ U, S.signGram i j = overlap (T.v i) v := by
    by_cases hj : j ∈ U ∪ A
    · exact ⟨T.v j, fun _ => rfl, fun i hi => agree i hi j hj⟩
    obtain ⟨v,hv⟩ := sur (fun i : U => S.signGram i.val j)
    exact ⟨v, fun h => (hj h).elim, fun i hi => (congrFun hv ⟨i,hi⟩).symm⟩
  choose v same data using ex
  let L : Matrix (Fin 4) Label ℂ := .of fun k i => v i k
  let M := Lᴴ * L
  have entry (i j) : M i j = overlap (v i) (v j) := rfl
  have rt : M.rank ≤ 4 := by
    unfold M
    rw [rank_conjTranspose_mul_self]
    exact L.rank_le_card_height.trans_eq (Fintype.card_fin _)
  have row (i) (hi : i ∈ U) (j) : S.signGram i j = M i j := by
    rw [entry,same i (mem_union_left _ hi)]
    exact data j i hi
  have rev (x y : Vec) : star (overlap x y) = overlap y x := by
    rw [overlap,overlap,← Matrix.star_dotProduct]
  have col (i) (hi : i ∈ U) (j) : S.signGram j i = M j i := by
    have e : overlap (S.v i) (S.v j) = overlap (v i) (v j) := row i hi j
    rw [entry,← rev,← e,rev]
    rfl
  refine ⟨M,(S.common_rows_rank M rt U row col).1 three.ge,?_⟩
  intro i hi j hj
  rw [entry,same i (mem_union_right _ hi),same j (mem_union_right _ hj)]
  rfl

/-- Three labels flipped against each other have a purely imaginary
triple product if their overlaps with three common anchors agree. -/
theorem face_rank_real_zero (U A : Finset Label) (three : U.card = 3)
    (agree : ∀ i ∈ U, ∀ j ∈ U ∪ A, S.signGram i j = T.signGram i j)
    (flip : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → T.signGram i j = -S.signGram i j)
    (x y z : Label) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : (S.triple x y z).re = 0 := by
  obtain ⟨M,rt,ent⟩ := S.face_extension T U A three agree
  let D := S.signGram - M
  let p : Fin 3 → Label := ![x,y,z]
  have zero : (D.submatrix p p).det = 0 := by
    have hr := rank_submatrix_le p (Equiv.refl Label) D
    have hc := rank_submatrix_le p (Equiv.refl (Fin 3)) (D.submatrix p (Equiv.refl Label))ᵀ
    rw [rank_transpose] at hc
    have h : (D.submatrix p p)ᵀ.rank ≤ 2 := hc.trans (hr.trans rt)
    rw [rank_transpose] at h
    by_contra e
    have unit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr e)
    rw [rank_of_isUnit _ unit,Fintype.card_fin] at h
    exact (by decide : ¬ 3 ≤ 2) h
  have diag (i) (hi : i ∈ A) : D i i = 0 := by
    rw [show D i i = S.signGram i i - M i i from rfl, ent i hi i hi]
    exact sub_eq_zero.mpr ((S.unit i).trans (T.unit i).symm)
  have off (i) (hi : i ∈ A) (j) (hj : j ∈ A) (ij : i ≠ j) :
      D i j = 2 * overlap (S.v i) (S.v j) := by
    rw [show D i j = S.signGram i j - M i j from rfl, ent i hi j hj,flip i hi j hj ij,
      sub_neg_eq_add, two_mul]
    rfl
  rw [det_fin_three] at zero
  change D x x * D y y * D z z - D x x * D y z * D z y - D x y * D y x * D z z +
    D x y * D y z * D z x + D x z * D y x * D z y - D x z * D y y * D z x = 0 at zero
  rw [diag x hx,diag y hy,diag z hz,
    off x hx y hy xy,off x hx z hz xz,off y hy x hx xy.symm,
    off y hy z hz yz,off z hz x hx xz.symm,off z hz y hy yz.symm] at zero
  have e : S.triple x y z + S.triple x z y = 0 := by
    unfold triple
    linear_combination zero / 8
  rw [← S.triple_reverse x y z,Complex.star_def,Complex.add_conj] at e
  have real : 2 * (S.triple x y z).re = 0 := by exact_mod_cast e
  exact (mul_eq_zero.mp real).resolve_left (by norm_num)

end Sic4.SIC
