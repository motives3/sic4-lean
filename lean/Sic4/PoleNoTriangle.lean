import Sic4.PoleThreeBlocks
import Sic4.FourierPivot

/-! A triangle-free oriented matrix of rank at most four, with no
inactive labels, has exactly four cyclic classes. A shifted diagonal
pivot recovers every entry and controls the support of each class. -/

namespace Sic4.PolePartition

open Matrix

variable {ι 𝕜 : Type} [Field 𝕜] {N : Matrix ι ι 𝕜}

private theorem positions : ∀ i j : Fin 4,
    j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ i = j + 1 := by decide

private theorem period : ∀ i : Fin 4, i + 1 + 1 + 1 + 1 = i := by decide

private theorem loop_zero (oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0)
    (x : ι) : N x x = 0 := by
  by_contra hn
  exact hn (oriented hn)

/-- In the absence of triangles, the shifted quadrangle pivot is diagonal. -/
private theorem shifted_diagonal (oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0)
    (nt : ¬PoleCycles.Triangle N) (v : Fin 4 → ι)
    (arc : ∀ i, N (v i) (v (i+1)) ≠ 0) :
    N.submatrix v (fun j => v (j+1)) = diagonal (fun i => N (v i) (v (i+1))) := by
  have only (i k : Fin 4) (h : N (v i) (v k) ≠ 0) : k = i+1 := by
    rcases positions i k with he | he | he | he
    · rw [he] at h
      exact (h (loop_zero oriented _)).elim
    · exact he
    · rw [he] at h
      have back := arc (i+1+1+1)
      rw [period] at back
      exact (nt ⟨_, _, _, h, arc (i+1+1), back⟩).elim
    · rw [he] at h
      exact (h (oriented (arc k))).elim
  ext i j
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq]
    rfl
  rw [diagonal_apply_ne _ h]
  by_contra ne
  exact h (add_right_cancel (only i (j+1) ne).symm)

variable [Fintype ι]

/-- An exact interpolation formula, with the denominator given by the
corresponding edge of the directed quadrangle. -/
private theorem interpolate (oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0)
    (rk : N.rank ≤ 4) (nt : ¬PoleCycles.Triangle N) (v : Fin 4 → ι)
    (arc : ∀ i, N (v i) (v (i+1)) ≠ 0) (x y : ι) :
    N x y = ∑ i, N x (v (i+1)) * (N (v i) y / N (v i) (v (i+1))) := by
  let c (i : Fin 4) := v (i+1)
  have hd : N.submatrix v c = diagonal (fun i => N (v i) (v (i+1))) :=
    shifted_diagonal oriented nt v arc
  have hr : N.rank ≤ (N.submatrix v c).rank := by
    have hn : (N.submatrix v c).det ≠ 0 := by
      rw [hd, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => arc i)
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin]
    exact rk
  obtain ⟨a, ha⟩ := FourierPivot.column_lift N v c hr y
  have coeff (i : Fin 4) : a i = N (v i) y / N (v i) (v (i+1)) := by
    have he := ha (v i)
    change (N.submatrix v c *ᵥ a) i = N (v i) y at he
    rw [hd, Matrix.mulVec_diagonal] at he
    exact (eq_div_iff (arc i)).mpr ((mul_comm _ _).trans he)
  rw [← ha x]
  exact Finset.sum_congr rfl fun i _ => congrArg (N x (v (i+1)) * ·) (coeff i)

/-- The two lists of neighbours on the quadrangle have to be offset
by one in the shifted indexing. A match at the same index would give
exactly one nonzero term in the diagonal interpolation. -/
private theorem offset (oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0)
    (rk : N.rank ≤ 4) (nt : ¬PoleCycles.Triangle N) (v : Fin 4 → ι)
    (arc : ∀ i, N (v i) (v (i+1)) ≠ 0)
    (x : ι) (i j : Fin 4) (outgoing : N x (v (i+1)) ≠ 0) (incoming : N (v j) x ≠ 0) :
    i = j+1 := by
  have next : N (v (i+1)) x = 0 := oriented outgoing
  have far : N (v (i+1+1)) x = 0 := by
    by_contra h
    exact nt ⟨_, _, _, outgoing, arc (i+1), h⟩
  rcases positions i j with he | he | he | he
  · subst j
    have hd := interpolate oriented rk nt v arc x x
    rw [loop_zero oriented x, Finset.sum_eq_single i] at hd
    · exact (mul_ne_zero outgoing (div_ne_zero incoming (arc i)) hd.symm).elim
    · intro l _ hl
      rcases positions i l with he | he | he | he
      · exact (hl he).elim
      · rw [he, next, zero_div, mul_zero]
      · rw [he, far, zero_div, mul_zero]
      · rw [← he, oriented incoming, zero_mul]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [he] at incoming
    exact (incoming next).elim
  · rw [he] at incoming
    exact (incoming far).elim
  · exact he

/-- The four classes exhaust the active labels. The entire support and
the four rank-one rectangles are determined without moment assumptions. -/
theorem cyclic_four_of_no_triangle [Nonempty ι]
    (oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0) (rk : N.rank ≤ 4)
    (row : ∀ i, ∃ j, N i j ≠ 0) (col : ∀ j, ∃ i, N i j ≠ 0)
    (nt : ¬PoleCycles.Triangle N) :
    ∃ S : Fin 4 → Set ι, (∀ i, (S i).Nonempty) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧ (∀ x, ∃ i, x ∈ S i) ∧
      (∀ i, Successor N (S i) (S (i+1))) ∧ (∀ i, Rectangle N (S i) (S (i+1))) := by
  have cycle : PoleCycles.Quadrangle N := by
    let a := Classical.arbitrary ι
    obtain ⟨b,ab⟩ := row a
    obtain ⟨c,bc⟩ := row b
    obtain ⟨d,cd⟩ := row c
    obtain ⟨e,de⟩ := row d
    obtain ⟨f,ef⟩ := row e
    exact (PoleCycles.shortCycle rk oriented ab bc cd de ef).resolve_left nt
  obtain ⟨a,b,c,d,ab,bc,cd,da⟩ := cycle
  let v : Fin 4 → ι := ![a,b,c,d]
  have arc (i : Fin 4) : N (v i) (v (i+1)) ≠ 0 := by
    fin_cases i
    · exact ab
    · exact bc
    · exact cd
    · exact da
  have expansion := interpolate oriented rk nt v arc
  have shift := offset oriented rk nt v arc
  let S (i : Fin 4) := {x | N x (v (i+1)) ≠ 0}
  have covered (x : ι) : ∃ i, x ∈ S i := by
    obtain ⟨y,hy⟩ := row x
    by_contra! h
    apply hy
    rw [expansion x y]
    apply Finset.sum_eq_zero
    intro i _
    have hz : N x (v (i+1)) = 0 := by
      by_contra hn
      exact h i hn
    rw [hz, zero_mul]
  have receives (x : ι) : ∃ i, N (v i) x ≠ 0 := by
    obtain ⟨y,hy⟩ := col x
    by_contra! h
    apply hy
    rw [expansion y x]
    exact Finset.sum_eq_zero fun i _ => by rw [h i, zero_div, mul_zero]
  have unique {x : ι} {i j : Fin 4} (hi : x ∈ S i) (hj : x ∈ S j) : i = j := by
    obtain ⟨l,hl⟩ := receives x
    exact (shift x i l hi hl).trans (shift x j l hj hl).symm
  have incoming (i : Fin 4) (x : ι) : N (v i) x ≠ 0 ↔ x ∈ S (i+1) := by
    constructor
    · intro hi
      obtain ⟨j,hj⟩ := covered x
      rw [← shift x j i hj hi]
      exact hj
    · intro hi
      obtain ⟨j,hj⟩ := receives x
      rw [add_right_cancel (shift x (i+1) j hi hj)]
      exact hj
  have formula {x : ι} {i : Fin 4} (hx : x ∈ S i) (y : ι) :
      N x y = N x (v (i+1)) * (N (v i) y / N (v i) (v (i+1))) := by
    rw [expansion x y, Finset.sum_eq_single i]
    · intro l _ hl
      have hz : N x (v (l+1)) = 0 := by
        by_contra hn
        exact hl (unique (show x ∈ S l from hn) hx)
      rw [hz, zero_mul]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have succ (i : Fin 4) : Successor N (S i) (S (i+1)) := by
    intro x hx y
    rw [formula hx, ← incoming]
    constructor
    · intro hn hz
      exact hn (by rw [hz, zero_div, mul_zero])
    · exact fun hn => mul_ne_zero hx (div_ne_zero hn (arc i))
  have sep (i j : Fin 4) (hne : i ≠ j) : Disjoint (S i) (S j) :=
    Set.disjoint_left.mpr fun _ hi hj => hne (unique hi hj)
  refine ⟨S, fun i => ⟨v i, arc i⟩, sep, covered, succ, fun i => ?_⟩
  refine ⟨?_, fun _ hx y hy => (succ i hx y).mpr hy⟩
  intro x hx y hy p _ q _
  rw [formula hx p, formula hy q, formula hx q, formula hy p]
  ring

/-- Every triangle-free active matrix with the two global moments
supplies the same four-block interface as the component reduction. -/
theorem fourBlocks_of_no_triangle [Nonempty ι]
    (oriented : ∀ ⦃i j⦄, N i j ≠ 0 → N j i = 0) (rk : N.rank ≤ 4)
    (row : ∀ i, ∃ j, N i j ≠ 0) (col : ∀ j, ∃ i, N i j ≠ 0)
    (nt : ¬PoleCycles.Triangle N) (m : Moments N Set.univ) :
    ∃ A B C D, FourBlocks N A B C D := by
  obtain ⟨S, occ, sep, _, succ, rect⟩ := cyclic_four_of_no_triangle oriented rk row col nt
  have ab : Successor N (S 0) (S 1) := succ 0
  have bc : Successor N (S 1) (S 2) := succ 1
  have cd : Successor N (S 2) (S 3) := succ 2
  have da : Successor N (S 3) (S 0) := succ 3
  refine ⟨S 0, S 1, S 2, S 3, ⟨occ 0, occ 1, occ 2, occ 3⟩,
    ⟨sep 0 1 (by decide), sep 0 2 (by decide), sep 0 3 (by decide),
      sep 1 2 (by decide), sep 1 3 (by decide), sep 2 3 (by decide)⟩,
    ⟨ab.independent (sep _ _ (by decide)), bc.independent (sep _ _ (by decide)),
      cd.independent (sep _ _ (by decide)), da.independent (sep _ _ (by decide))⟩,
    ⟨rect 0, rect 1, rect 2, rect 3⟩,
    ⟨ab.localizes.transfer m, bc.localizes.transfer m, cd.localizes.transfer m,
      da.localizes.transfer m⟩⟩

end Sic4.PolePartition
