import Sic4.FlipPolar
import Sic4.FlipSize
import Sic4.GoodEdges

/-! The number of negative triangles on any pair of labels.
Switching signs at vertices makes one column common. The polarized
identity gives the lower bound and the first moment gives the upper bound. -/

namespace Sic4.SIC
open Matrix Finset
open scoped Classical

variable (S : SIC)

private theorem distance_square (M : Matrix Label Label ℂ) (rt : M.rank ≤ 4)
    (diag : ∀ i, M i i = 1) (pair : ∀ i j, i ≠ j → M i j * M j i = 1/5)
    (x y : Label) : (∑ i, M x i * M i y) = 4 * M x y := by
  obtain ⟨R,e⟩ := Reciprocal.of_gram_rank_le M rt diag pair (by norm_num)
  rw [← e]
  exact R.gram_square R.forced_angle x y

private theorem switched_distance (T : Matrix Label Label ℂ) (rt : T.rank ≤ 4)
    (diag : ∀ i, T i i = 1) (pair : ∀ i j, i ≠ j → T i j * T j i = 1/5)
    (sg : ∀ i j, T i j = S.signGram i j ∨ T i j = -S.signGram i j)
    (x y : Label) (xy : x ≠ y) (col : ∀ i, S.signGram i x = T i x)
    (row : ∀ i, S.signGram x i = T x i) :
    let B := univ.filter fun i => S.signGram i y ≠ T i y
    B.card = 0 ∨ (4 ≤ B.card ∧ B.card ≤ 9) := by
  intro B
  by_cases ne : B.Nonempty
  · right
    constructor
    · obtain ⟨unit,eig⟩ := S.flip_polar T rt diag pair sg x col y
      obtain ⟨i,hi⟩ := ne
      refine (S.flip_size B _ ⟨i, hi, ?_⟩ eig).1
      intro z
      have h := unit i hi
      dsimp only at h
      rw [z,map_zero] at h
      exact zero_ne_one h
    · have sub : B ⊆ (univ.erase y).erase x := by
        intro i hi
        have diff := (mem_filter.mp hi).2
        refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
        · rintro rfl
          exact diff (row y)
        · rintro rfl
          exact diff ((S.unit i).trans (diag i).symm)
      have zero : ∑ i ∈ B, S.signGram x i * S.signGram i y = 0 := by
        have eq : (2 : ℂ) * ∑ i ∈ B, S.signGram x i * S.signGram i y =
            (∑ i, S.signGram x i * S.signGram i y) - ∑ i, T x i * T i y := by
          unfold B
          rw [sum_filter, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [← row i]
          split
          · rename_i h
            rw [(sg i y).resolve_left (Ne.symm h)]
            ring
          · rename_i h
            rw [not_ne_iff.mp h,sub_self,mul_zero]
        rw [distance_square S.signGram S.signGram_rank S.unit S.signGram_pair,
          distance_square T rt diag pair,row,sub_self] at eq
        exact (mul_eq_zero.mp eq).resolve_left (by norm_num)
      apply (S.zero_subsum_bounds xy.symm B sub ne ?_).2
      calc
        _ = S.gramPhase y x * (Real.sqrt 5 : ℂ) ^ 2 *
            (∑ i ∈ B, S.signGram x i * S.signGram i y) := by
          rw [mul_sum]
          refine sum_congr rfl fun i hi => ?_
          have ix := (mem_erase.mp (sub hi)).1
          have iy := (mem_erase.mp (mem_erase.mp (sub hi)).2).1
          simp only [trianglePhase,gramPhase,if_neg ix.symm,if_neg iy,signGram,Matrix.of_apply]
          ring
        _ = _ := by rw [zero,mul_zero]
  · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne))

/-- Every pair belongs to zero or between four and nine negative triangles.
The product uses the raw entries: the edge signs are independent of orientation. -/
theorem flip_distance (T : Matrix Label Label ℂ) (rt : T.rank ≤ 4)
    (diag : ∀ i, T i i = 1) (pair : ∀ i j, i ≠ j → T i j * T j i = 1/5)
    (sg : ∀ i j, T i j = S.signGram i j ∨ T i j = -S.signGram i j)
    (x y : Label) (xy : x ≠ y) :
    let B := univ.filter fun i => S.signGram i x * S.signGram i y * S.signGram x y ≠
      T i x * T i y * T x y
    B.card = 0 ∨ (4 ≤ B.card ∧ B.card ≤ 9) := by
  intro B
  let u := fun i => if T i x = S.signGram i x then (1 : ℂ) else -1
  have signs (i) : u i = 1 ∨ u i = -1 := by unfold u; split <;> simp
  have sq (i) : u i * u i = 1 := by rcases signs i with e | e <;> simp [e]
  have atx : u x = 1 := if_pos ((diag x).trans (S.unit x).symm)
  have col (i) : T i x = u i * S.signGram i x := by
    unfold u
    split
    · rename_i e; rw [one_mul,e]
    · rename_i e; rw [neg_one_mul]; exact (sg i x).resolve_left e
  have row (i) : T x i = u i * S.signGram x i := by
    by_cases ix : i = x
    · subst i
      exact col _
    apply mul_right_cancel₀ (show T i x ≠ 0 from
      left_ne_zero_of_mul (by rw [pair i x ix]; norm_num : T i x * T x i ≠ 0))
    rw [pair x i (Ne.symm ix),col,mul_mul_mul_comm,sq,one_mul,S.signGram_pair _ _ (Ne.symm ix)]
  let U := Matrix.diagonal u * T * Matrix.diagonal u
  have ent (i j) : U i j = u i * T i j * u j := by
    rw [show U = Matrix.diagonal u * T * Matrix.diagonal u from rfl,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
  have uc (i) : S.signGram i x = U i x := by
    rw [ent,atx,mul_one,col,← mul_assoc,sq,one_mul]
  have ur (i) : S.signGram x i = U x i := by
    rw [ent,atx,one_mul,row,mul_comm _ (u i),← mul_assoc,sq,one_mul]
  have ud (i) : U i i = 1 := by rw [ent,diag,mul_one,sq]
  have up (i j) (ij : i ≠ j) : U i j * U j i = 1/5 := by
    rw [ent,ent]
    calc
      _ = (u i * u i) * (u j * u j) * (T i j * T j i) := by ring
      _ = _ := by rw [sq,sq,pair i j ij,one_mul,one_mul]
  have us (i j) : U i j = S.signGram i j ∨ U i j = -S.signGram i j := by
    rw [ent]
    rcases signs i with e | e <;> rcases signs j with f | f <;>
      rcases sg i j with g | g <;> simp [e,f,g]
  have rank : U.rank ≤ 4 :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans rt)
  have same : B = univ.filter (fun i => S.signGram i y ≠ U i y) := by
    apply filter_congr
    intro i _
    have nz : S.signGram i x * S.signGram x y ≠ 0 :=
      mul_ne_zero (S.overlap_nonzero i x) (S.overlap_nonzero x y)
    rw [show S.signGram i x * S.signGram i y * S.signGram x y =
          S.signGram i x * S.signGram x y * S.signGram i y by ring,
        show T i x * T i y * T x y = S.signGram i x * S.signGram x y * U i y by
          rw [col,row,ent]; ring]
    exact not_congr (mul_right_inj' nz)
  rw [same]
  exact S.switched_distance U rank ud up us x y xy uc ur

end Sic4.SIC
