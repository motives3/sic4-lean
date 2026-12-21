import Sic4.SignGraph
import Sic4.SignRows

/-! Three unaltered rows rule out a sign discrepancy. The competing
matrix need only satisfy the reciprocal equations and a rank bound. -/
noncomputable section
namespace Sic4.SIC
open Matrix Finset
open scoped Classical

variable (S : SIC)

private theorem compare_square (G : Matrix Label Label ℂ) (r : G.rank ≤ 4)
    (diag : ∀ i, G i i = 1) (pair : ∀ i j, i ≠ j → G i j * G j i = 1/5)
    (i j : Label) : (∑ k, G i k * G k j) = 4 * G i j := by
  obtain ⟨R,e⟩ := Reciprocal.of_gram_rank_le G r diag pair (by norm_num)
  rw [← e]
  exact R.gram_square R.forced_angle i j

theorem signGram_pair (i j : Label) (ij : i ≠ j) :
    S.signGram i j * S.signGram j i = 1/5 := by
  exact (S.overlap_reciprocal i j).trans (if_neg ij)

private theorem degree_two (D : Matrix Label Label ℂ)
    (rev : ∀ i j, D i j ≠ 0 → D j i ≠ 0) (a : Label)
    (ann : ∀ i, (∑ k, D i k * S.signGram k a) = 0)
    (i : Label) (hi : i ∈ flipSupport D) : 2 ≤ (flipNeighbors D i).card := by
  have mem (k : Label) (n : D i k ≠ 0) : k ∈ flipNeighbors D i :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,i,rev _ _ n⟩,n⟩
  obtain ⟨j,ij⟩ := (mem_filter.mp hi).2
  have pos := card_pos.mpr (show (flipNeighbors D i).Nonempty from ⟨j,mem j ij⟩)
  by_contra! h
  obtain ⟨l,e⟩ := card_eq_one.mp (show (flipNeighbors D i).card = 1 by omega)
  have f (k : Label) (n : D i k ≠ 0) : k = l :=
    mem_singleton.mp (e ▸ mem k n)
  have eq := ann i
  rw [sum_eq_single_of_mem j (mem_univ _) (fun k _ ne => by
    have z : D i k = 0 := by
      by_contra hk
      exact ne ((f k hk).trans (f j ij).symm)
    rw [z,zero_mul])] at eq
  exact (mul_ne_zero ij (S.overlap_nonzero j a)) eq

/-- Neither Hermitian symmetry nor positivity is required of T. -/
theorem sign_gram_unique (T : Matrix Label Label ℂ) (rt : T.rank ≤ 4)
    (diag : ∀ i, T i i = 1) (pair : ∀ i j, i ≠ j → T i j * T j i = 1/5)
    (signs : ∀ i j, T i j = S.signGram i j ∨ T i j = -S.signGram i j)
    (s : Finset Label) (three : 3 ≤ s.card) (rows : ∀ i ∈ s, ∀ j, S.signGram i j = T i j) :
    S.signGram = T := by
  let D := S.signGram - T
  have dd (i) : D i i = 0 := by
    change overlap (S.v i) (S.v i) - T i i = 0
    rw [diag,S.unit,sub_self]
  have rev (i j) (n : D i j ≠ 0) : D j i ≠ 0 := by
    have ne : i ≠ j := by rintro rfl; exact n (dd _)
    intro z
    have e : S.signGram j i = T j i := sub_eq_zero.mp z
    apply n
    apply sub_eq_zero.mpr
    apply mul_right_cancel₀ (show S.signGram j i ≠ 0 from S.overlap_nonzero j i)
    rw [S.signGram_pair _ _ ne,e,pair _ _ ne]
  have col (i j) (e : S.signGram i j = T i j) : S.signGram j i = T j i := by
    by_contra h
    exact rev j i (sub_ne_zero.mpr h) (sub_eq_zero.mpr e)
  have rk := (S.common_rows_rank T rt s rows
    (fun i hi j => col _ _ (rows i hi j))).1 three
  by_contra diff
  have large : 10 ≤ (flipSupport D).card := by
    by_contra! h
    let A := (flipSupport D)ᶜ
    have seven : 7 ≤ A.card := by
      unfold A
      rw [card_compl,Fintype.card_fin]
      omega
    have rr (i) (hi : i ∈ A) (j) : S.signGram i j = T i j := by
      by_contra hj
      exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,j,sub_ne_zero.mpr hj⟩)
    exact diff ((S.common_rows_rank T rt A rr (fun i hi j => col _ _ (rr i hi j))).2 seven)
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < s.card by omega)
  refine S.rank_two_flips_impossible D rk dd rev ?_ large (S.degree_two D rev a ?_)
  · intro i j n
    change S.signGram i j - T i j = 2 * S.signGram i j
    rw [(signs i j).resolve_left (fun e => n (sub_eq_zero.mpr e.symm))]
    ring
  · intro i
    have ca (k) : S.signGram k a = T k a := col _ _ (rows a ma k)
    simp only [D, Matrix.sub_apply, sub_mul, sum_sub_distrib]
    rw [compare_square S.signGram S.signGram_rank S.unit S.signGram_pair]
    simp only [ca]
    rw [compare_square T rt diag pair,sub_self]

end Sic4.SIC
