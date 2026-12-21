import Sic4.RankFourPower
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-! Rank bounds for a seven-column isotropic family and an extension by three columns. -/

namespace Sic4.DyadSplit

open Matrix Module

variable {ι F : Type} [Field F] [Fintype ι] [NeZero (2 : F)]

/-- Pair the first three columns with the next three and double the last
column. The resulting matrix has the same column span, while its rows
annihilate the original rows. -/
theorem seven_rank (B : Matrix ι (Fin 7) F)
    (h : ∀ i j, B i 0 * B j 3 + B i 1 * B j 4 + B i 2 * B j 5 +
      B i 3 * B j 0 + B i 4 * B j 1 + B i 5 * B j 2 + 2 * B i 6 * B j 6 = 0) :
    B.rank ≤ 3 := by
  let C : Matrix ι (Fin 7) F :=
    Matrix.of fun i => ![B i 3, B i 4, B i 5, B i 0, B i 1, B i 2, 2 * B i 6]
  have zero : B * Cᵀ = 0 := by
    ext i j
    simp [Matrix.mul_apply, C, Fin.sum_univ_succ]
    linear_combination h i j
  have le : B.rank ≤ C.rank := by
    rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    have mem (j) : C.col j ∈ Submodule.span F (Set.range C.col) :=
      Submodule.subset_span (Set.mem_range_self j)
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact mem 3
    · exact mem 4
    · exact mem 5
    · exact mem 0
    · exact mem 1
    · exact mem 2
    · exact ((Submodule.span F (Set.range C.col)).smul_mem_iff (NeZero.ne (2 : F))).mp
        (mem 6)
  have sum := rank_add_rank_le_card_of_mul_eq_zero zero
  rw [rank_transpose, Fintype.card_fin] at sum
  omega

omit [NeZero (2 : F)] in
/-- Appending three arbitrary columns increases the rank by at most three. -/
theorem append_three (B : Matrix ι (Fin 7) F) (D : Matrix ι (Fin 3) F) (lo : B.rank ≤ 3) :
    (Matrix.fromCols B D).rank ≤ 6 := by
  let U := Submodule.span F (Set.range B.col)
  let V := Submodule.span F (Set.range D.col)
  have sub : Submodule.span F (Set.range (fromCols B D).col) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    cases j with
    | inl j => exact (le_sup_left : U ≤ U ⊔ V) (Submodule.subset_span (Set.mem_range_self j))
    | inr j => exact (le_sup_right : V ≤ U ⊔ V) (Submodule.subset_span (Set.mem_range_self j))
  rw [rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono sub).trans ?_
  have u : finrank F U ≤ 3 := B.rank_eq_finrank_span_cols.symm.le.trans lo
  have v : finrank F V ≤ 3 :=
    D.rank_eq_finrank_span_cols.symm.le.trans (D.rank_le_card_width.trans_eq (Fintype.card_fin _))
  have dim := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

end Sic4.DyadSplit
