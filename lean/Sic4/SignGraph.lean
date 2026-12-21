import Sic4.SignPivot
import Sic4.SignIncidence
import Mathlib.Tactic.FinCases

/-! The changed entries of a rank-two sign difference form a complete
multipartite graph on their active labels. The Gram incidence bounds
prevent this graph from covering ten vertices. -/
noncomputable section
namespace Sic4.SIC
open Matrix Finset
open scoped Classical

variable (S : SIC) (D : Matrix Label Label ℂ)

/-- Vertices incident to at least one changed entry. -/
def flipSupport : Finset Label := univ.filter (fun i => ∃ j, D i j ≠ 0)

def flipNeighbors (i : Label) : Finset Label :=
  (flipSupport D).filter (fun j => D i j ≠ 0)

private theorem shrink_flips (A : Finset Label) (i : Label)
    (sub : A ⊆ flipSupport D)
    (bound : ((flipSupport D).filter (fun k => D i k = 0)).card ≤ 2) :
    A.card ≤ (A.filter (fun k => D i k ≠ 0)).card + 2 := by
  have b := (card_le_card (filter_subset_filter (fun k => D i k = 0) sub)).trans bound
  have z := filter_card_add_filter_neg_card_eq_card (s := A) (fun k => D i k = 0)
  change A.card ≤ (A.filter (fun k => ¬ D i k = 0)).card + 2
  omega

private theorem flip_clique
    (rk : D.rank ≤ 2) (diag : ∀ i, D i i = 0)
    (prod : ∀ i j, D i j ≠ 0 → D i j * D j i = 4/5)
    (large : 10 ≤ (flipSupport D).card)
    (bound : ∀ i ∈ flipSupport D, ((flipSupport D).filter (fun k => D i k = 0)).card ≤ 2) :
    False := by
  have symm (i j : Label) (h : D i j ≠ 0) : D j i ≠ 0 := by
    intro z
    have e := prod i j h
    rw [z,mul_zero] at e
    norm_num at e
  let A := flipSupport D
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card from lt_of_lt_of_le (by decide : 0 < 10) large)
  let B := A.filter (fun k => D i k ≠ 0)
  have b : A.card ≤ B.card + 2 := shrink_flips D A i (Subset.refl _) (bound i hi)
  have sB : B ⊆ A := filter_subset _ _
  change 10 ≤ A.card at large
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < B.card by omega)
  let C := B.filter (fun k => D j k ≠ 0)
  have c : B.card ≤ C.card + 2 := shrink_flips D B j sB (bound j (sB hj))
  have sC : C ⊆ B := filter_subset _ _
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < C.card by omega)
  let E := C.filter (fun l => D k l ≠ 0)
  have d : C.card ≤ E.card + 2 := shrink_flips D C k (sC.trans sB) (bound k (sB (sC hk)))
  have sE : E ⊆ C := filter_subset _ _
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < E.card by omega)
  have ij : D i j ≠ 0 := (mem_filter.mp hj).2
  have ik : D i k ≠ 0 := (mem_filter.mp (sC hk)).2
  have il : D i l ≠ 0 := (mem_filter.mp (sC (sE hl))).2
  have jk : D j k ≠ 0 := (mem_filter.mp hk).2
  have jl : D j l ≠ 0 := (mem_filter.mp (sE hl)).2
  have kl : D k l ≠ 0 := (mem_filter.mp hl).2
  apply no_four_flip D rk diag ![i,j,k,l]
  intro x y ne
  apply prod
  fin_cases x <;> fin_cases y <;> first | exact (ne rfl).elim | assumption | (apply symm; assumption)

/-- The nonzero entries are twice the corresponding Gram entries.
Only the support, the rank and the lower degree bound are used. -/
theorem rank_two_flips_impossible (rk : D.rank ≤ 2) (diag : ∀ i, D i i = 0)
    (rev : ∀ i j, D i j ≠ 0 → D j i ≠ 0)
    (val : ∀ i j, D i j ≠ 0 → D i j = 2 * overlap (S.v i) (S.v j))
    (large : 10 ≤ (flipSupport D).card)
    (many : ∀ i ∈ flipSupport D, 2 ≤ (flipNeighbors D i).card) : False := by
  refine flip_clique D rk diag ?_ large ?_
  · intro i j ij
    have ne : i ≠ j := by rintro rfl; exact ij (diag _)
    have h := S.overlap_reciprocal i j
    rw [if_neg ne] at h
    rw [val _ _ ij,val _ _ (rev _ _ ij)]
    linear_combination 4 * h
  intro i hi
  let r := (flipSupport D).filter (fun k => D i k = 0)
  let c := flipNeighbors D i
  obtain ⟨j,ij⟩ := (mem_filter.mp hi).2
  have split (k) (hk : k ∈ r) (l) :
      D k l = D k j * D i l / D i j := by
    have z : D k i = 0 := by
      by_contra n
      exact rev _ _ n (mem_filter.mp hk).2
    rw [flip_cross D rk diag ij (rev _ _ ij) k l,z,zero_mul,zero_div,add_zero]
  have entry (k) (hk : k ∈ r) (x) (hx : x ∈ c) :
      2 * overlap (S.v k) (S.v x) = D k j * D i x / D i j := by
    obtain ⟨l,h⟩ := (mem_filter.mp (mem_filter.mp hk).1).2
    have n : D k j ≠ 0 := by
      intro z
      apply h
      rw [split k hk,z,zero_mul,zero_div]
    have nz : D k x ≠ 0 := by
      rw [split k hk]
      exact div_ne_zero (mul_ne_zero n (mem_filter.mp hx).2) ij
    rw [← val k x nz, split k hk]
  have rect := S.rank_one_rectangle r c (many i hi) (by
    intro x hx y hy
    refine ⟨D i x / D i y,fun k hk => ?_⟩
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    rw [entry k hk x hx,mul_left_comm,entry k hk y hy]
    have iy : D i y ≠ 0 := (mem_filter.mp hy).2
    field_simp)
  have size : r.card + c.card = (flipSupport D).card :=
    filter_card_add_filter_neg_card_eq_card (s := flipSupport D) (fun k => D i k = 0)
  exact rect.2 (by have := rect.1; omega)

end Sic4.SIC
