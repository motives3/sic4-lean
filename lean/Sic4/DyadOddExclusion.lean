import Sic4.DyadOddPlane
import Sic4.DyadMixed
import Sic4.MixedExclusion

/-! A characteristic-independent exclusion for active matrices.
The constant vector can lie in the evaluation space in positive
characteristic. The two exceptional sizes are retained. -/
noncomputable section
namespace Sic4.DyadSplit
open Matrix Module PoleMoments PolePartition
open scoped Classical
variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {H : Set ι}

/-- The two-step matrices themselves can be used as the moment vectors. -/
theorem local_size (m : Moments N H) :
    2 * finrank F (space N H) ≤ H.toFinset.card ∧
    (2 * finrank F (space N H) = H.toFinset.card → (H.toFinset.card : F) = 0) := by
  let T (i : H) := atom N i.val
  have eq (f : ι → F) : ∑ j : H, f j = ∑ j ∈ H.toFinset, f j :=
    (Finset.sum_subtype H.toFinset (fun _ => Set.mem_toFinset) f).symm
  have van : Vanishing F T := by
    apply of_entries
    · intro a b
      exact (eq (fun i => N a i * N i b)).trans (m.1 a b)
    · intro a b c d
      exact (eq (fun i => N a i * N i b * (N c i * N i d))).trans (m.2 a b c d)
  rw [space,Set.image_eq_range]
  simpa only [Set.toFinset_card] using size_bounds van

variable [NeZero (2 : F)]

private theorem three_min (h : Restrictions N) (hn : H.Nonempty) (m : Moments N H) :
    3 ≤ H.toFinset.card := by
  have bound := h.at_least_two hn m
  have pos : 1 ≤ finrank F (space N H) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro e
    obtain ⟨i,hi⟩ := hn
    obtain ⟨j,hj⟩ := h.col i
    obtain ⟨k,hk⟩ := h.row i
    have mem : atom N i ∈ space N H := Submodule.subset_span ⟨i,hi,rfl⟩
    rw [e, Submodule.mem_bot] at mem
    exact mul_ne_zero hj hk (congrArg (fun t => t j k) mem)
  obtain ⟨le,eq⟩ := local_size m
  by_contra! low
  have bad := eq (by omega)
  rw [show H.toFinset.card = 2 by omega, Nat.cast_ofNat] at bad
  exact NeZero.ne _ bad

variable [NeZero (5 : F)]

private theorem possible_sizes (s n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 13)
    (even : 2*s = n) (z : (n : F) = 0) : n = 6 ∨ n = 12 := by
  have two := NeZero.ne (2 : F)
  have four : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2*2 by ring]
    exact mul_ne_zero two two
  have eight : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2*4 by ring]
    exact mul_ne_zero two four
  have ten : (10 : F) ≠ 0 := by
    rw [show (10 : F) = 2*5 by ring]
    exact mul_ne_zero two (NeZero.ne _)
  rcases (show n = 4 ∨ n = 8 ∨ n = 10 ∨ n = 6 ∨ n = 12 by omega) with e|e|e|e
  · rw [e,Nat.cast_ofNat] at z; exact (four z).elim
  · rw [e,Nat.cast_ofNat] at z; exact (eight z).elim
  · rw [e,Nat.cast_ofNat] at z; exact (ten z).elim
  · exact e

/-- Only the two local cycle obstructions in Restrictions, the presence
of a triangle and the size bound are used. No characteristic-zero
dimension inequality is imposed. -/
theorem odd_exclusion (h : Restrictions N) (tri : PoleCycles.Triangle N)
    (total : Fintype.card ι ≤ 16) : False := by
  obtain ⟨X,Y,fac⟩ := PoleTwoDyads.rank_factor (show N.rank ≤ 4 from h.rank.le)
  have rk := h.rank.trans (Fintype.card_fin 4).symm
  have nil : N * N = 0 := by
    ext i j
    simpa only [Matrix.mul_apply,Matrix.zero_apply,Set.toFinset_univ] using h.moments.1 i j
  have pol (a b c d) : ∑ i, N a i * N i b * (N c i * N i d) = 0 := by
    simpa only [Set.toFinset_univ] using h.moments.2 a b c d
  suffices ∃ H, MixedPlane N H by
    obtain ⟨_,m⟩ := this
    exact m.impossible h
  apply odd_plane h (mandatory_split h tri) total
  intro H hn outside sep factor
  have ds := sandwich_sep fac.symm rk sep
  have m := moments_of_dyad_split fac.symm rk nil pol ds
  have n := moments_of_dyad_split fac.symm rk nil pol (H := Hᶜ)
    (by rw [compl_compl]; exact ds.symm)
  obtain ⟨le,eq⟩ := local_size m
  have lo := three_min h hn m
  have hi : H.toFinset.card ≤ 13 := by
    have low := three_min h outside n
    rw [Set.toFinset_compl,Finset.card_compl] at low
    omega
  have du : 2 * finrank F (space N H) ≤ 13 := le.trans hi
  unfold Bound at factor
  rw [rows_rank,cols_rank] at factor
  have small : (N.submatrix (Subtype.val : H → ι) id).rank ≤ 3 := by
    by_contra! high
    have ub := (Matrix.rank_submatrix_le (Subtype.val : H → ι) (Equiv.refl ι) N).trans_eq h.rank
    have e : (N.submatrix (Subtype.val : H → ι) id).rank = 4 := le_antisymm ub high
    have f := (h.full_iff hn m).mp e
    rw [e,f] at factor
    omega
  have dual := h.proper hn m small
  refine ⟨m,⟨le,fun e => possible_sizes _ _ lo hi e (eq e)⟩,?_,?_⟩
  · rw [rows_rank]
    by_contra! low
    exact (by decide : ¬4 ≤ 3) ((h.row_stable (Nat.le_of_lt_succ low)).symm.le.trans small)
  · rw [cols_rank]
    by_contra! low
    exact (by decide : ¬4 ≤ 3) ((h.col_stable (Nat.le_of_lt_succ low)).symm.le.trans dual)

end Sic4.DyadSplit
