import Sic4.FlipDistance
import Sic4.FlipIncidence

/-! Distinct flip neighborhoods of size five are disjoint. -/
noncomputable section
namespace Sic4.SIC
open Finset
open scoped Classical

private theorem signs_compare {u v w u' v' w' : ℂ}
    (nu : u ≠ 0) (nv : v ≠ 0) (nw : w ≠ 0)
    (hu : u' = u ∨ u' = -u) (hv : v' = v ∨ v' = -v) (hw : w' = w ∨ w' = -w) :
    (u * v * w ≠ u' * v' * w') ↔ (((u ≠ u') ∨ (v ≠ v')) ∧ ¬ (u ≠ u' ∧ v ≠ v') ↔ w = w') := by
  have neg (z : ℂ) (nz : z ≠ 0) : z ≠ -z := by
    intro e
    apply nz
    linear_combination e / 2
  have prod := neg _ (mul_ne_zero (mul_ne_zero nu nv) nw)
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;>
    simp [neg _ nu, neg _ nv, neg _ nw, prod]

namespace SignPair
variable {S : SIC} {T : Matrix Label Label ℂ} {a b : Label}
    (h : SignPair S T a b)

include h

theorem same_or_disjoint (x y : Label)
    (sx : (S.changes T x).card = 5) (sy : (S.changes T y).card = 5)
    (ne : S.changes T x ≠ S.changes T y) : Disjoint (S.changes T x) (S.changes T y) := by
  have xy : x ≠ y := fun e => ne (congrArg (S.changes T) e)
  apply disjoint_left.mpr
  intro k hx hy
  let X := S.changes T x
  let Y := S.changes T y
  let D := (X ∪ Y) \ (X ∩ Y)
  have size : D.card ≤ 2 := by
    have le : (X ∪ Y).card ≤ 6 := h.small_union x y sx.le sy.le k hx hy
    have eq := card_union_add_card_inter X Y
    have sub : X ∩ Y ⊆ X ∪ Y := inter_subset_left.trans subset_union_left
    change X.card = 5 at sx
    change Y.card = 5 at sy
    rw [show D = (X ∪ Y) \ (X ∩ Y) from rfl,card_sdiff_of_subset sub]
    omega
  have live : D.Nonempty := by
    by_contra no
    apply ne
    have sub : X ∪ Y ⊆ X ∩ Y := by
      intro i hi
      by_contra n
      exact no ⟨i,mem_sdiff.mpr ⟨hi,n⟩⟩
    exact Subset.antisymm ((subset_union_left.trans sub).trans inter_subset_right)
      ((subset_union_right.trans sub).trans inter_subset_left)
  let C := univ.filter fun i => S.signGram i x * S.signGram i y * S.signGram x y ≠
    T i x * T i y * T x y
  have dist : C.card = 0 ∨ (4 ≤ C.card ∧ C.card ≤ 9) :=
    S.flip_distance T h.rank h.diag h.pair h.sg x y xy
  have rel (i) : i ∈ C ↔ (i ∈ D ↔ S.signGram x y = T x y) := by
    simp only [C, D, X, Y, changes, mem_filter, mem_univ, true_and, mem_sdiff, mem_union, mem_inter]
    exact signs_compare (S.overlap_nonzero i x) (S.overlap_nonzero i y)
      (S.overlap_nonzero x y) (h.sg i x) (h.sg i y) (h.sg x y)
  by_cases e : S.signGram x y = T x y
  · have eq : C = D := Finset.ext fun i => by simp [rel i,e]
    rw [eq] at dist
    have pos := card_pos.mpr live
    omega
  · have eq : C = Dᶜ := Finset.ext fun i => by simp [rel i,e]
    rw [eq,card_compl,Fintype.card_fin] at dist
    omega

end SignPair
end Sic4.SIC
