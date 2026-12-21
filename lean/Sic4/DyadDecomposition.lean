import Sic4.DyadGather
import Sic4.DyadFlatten
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The two-factor case of the splitting theorem of Lovitz and Petrov
(Forum Math. Sigma 11 (2023), e27, Theorem 4), for the matrix dyads.
Insertion uses the rank of the projection of the new matrix, so no
choice of a matroid representation or a component oracle is needed. -/
noncomputable section
namespace Sic4.DyadSplit
open Matrix Module Submodule
open scoped Classical
variable {ι F : Type} [Field F] [Fintype ι] {N : Matrix ι ι F} {S : Set ι}

omit [Fintype ι] in
theorem singleton_bound (r : ∀ i, ∃ j, N i j ≠ 0) (c : ∀ j, ∃ i, N i j ≠ 0) (i : ι) :
    Bound N {i} 1 := by
  obtain ⟨j,hj⟩ := r i
  obtain ⟨k,hk⟩ := c i
  have nr : N.row i ≠ 0 := fun h => hj (congrFun h j)
  have nc : N.col i ≠ 0 := fun h => hk (congrFun h k)
  unfold Bound rows cols space
  rw [Set.image_singleton,Set.image_singleton,Set.image_singleton,
    finrank_span_singleton nr,finrank_span_singleton nc,finrank_span_singleton (atom_ne r c i)]

/-- The nonzero projections of a new dyad can be absorbed into a single
leaf. If the dyad is independent it starts a new leaf. -/
theorem Tree.insert_atom (t : Tree N S)
    (r : ∀ i, ∃ j, N i j ≠ 0) (c : ∀ j, ∃ i, N i j ≠ 0) (i : ι) :
    Tree N (insert i S) := by
  by_cases inside : atom N i ∈ space N S
  · obtain ⟨U,W,rfl,dis,h,b,t'⟩ := t.gather inside
    obtain ⟨a,d⟩ := factors_of_mem r c h
    have es : space N (insert i U) = space N U := by
      unfold space
      rw [Set.image_insert_eq,span_insert_eq_span h]
    have er : rows N (insert i U) = rows N U := by
      unfold rows
      rw [Set.image_insert_eq,span_insert_eq_span a]
    have ec : cols N (insert i U) = cols N U := by
      unfold cols
      rw [Set.image_insert_eq,span_insert_eq_span d]
    rw [← Set.insert_union]
    apply Tree.join _ t' (by rwa [es])
    apply Tree.leaf
    unfold Bound
    rw [es,er,ec]
    rwa [atom_rank r c] at b
  · have hd : Disjoint (space N S) (space N {i}) := by
      unfold space
      rw [Set.image_singleton]
      exact disjoint_span_singleton_of_notMem inside
    rw [← Set.singleton_union]
    exact .join (.leaf (singleton_bound r c i)) t hd.symm

theorem decompose (r : ∀ i, ∃ j, N i j ≠ 0) (c : ∀ j, ∃ i, N i j ≠ 0)
    (S : Set ι) : Tree N S := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => exact .leaf (empty_bound _ _)
  | @insert i H _ _ ih => exact ih.insert_atom r c i

/-- If the sum of factor dimensions is too large, the split has two
nonempty sides. In particular every connected label set has the bound. -/
theorem split_of_excess (r : ∀ i, ∃ j, N i j ≠ 0) (c : ∀ j, ∃ i, N i j ≠ 0)
    (ex : ¬Bound N S 1) :
    ∃ U W : Set ι, S = U ∪ W ∧ U.Nonempty ∧ W.Nonempty ∧
      Disjoint (space N U) (space N W) := by
  have t := decompose r c S
  induction t with
  | leaf b => exact (ex b).elim
  | @join H G _ _ dis left right =>
    rcases H.eq_empty_or_nonempty with h|h
    · rw [h,Set.empty_union] at ex ⊢
      exact right ex
    rcases G.eq_empty_or_nonempty with g|g
    · rw [g,Set.union_empty] at ex ⊢
      exact left ex
    exact ⟨H,G,rfl,h,g,dis⟩

end Sic4.DyadSplit
