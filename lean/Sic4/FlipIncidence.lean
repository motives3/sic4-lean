import Sic4.FlipFlat
import Sic4.FlipPolar
import Sic4.SignLink

/-! Proportional columns on small sets of changes. -/
noncomputable section
namespace Sic4.SIC
open Finset
open scoped Classical

def changes (S : SIC) (T : Matrix Label Label ℂ) (x : Label) : Finset Label :=
  univ.filter fun i => S.signGram i x ≠ T i x

namespace SignPair
variable {S : SIC} {T : Matrix Label Label ℂ} {a b : Label}
    (h : SignPair S T a b)

include h

theorem changes_sub (x : Label) : S.changes T x ⊆ others a b := by
  intro i hi
  have n := (mem_filter.mp hi).2
  exact mem_erase.mpr ⟨fun e => n (e.symm ▸ (h.rows x).2),
    mem_erase.mpr ⟨fun e => n (e.symm ▸ (h.rows x).1),mem_univ _⟩⟩

theorem changes_live (diff : S.signGram ≠ T) {x : Label} (hx : x ∈ others a b) :
    (S.changes T x).Nonempty := by
  by_contra empty
  have column (i) : S.signGram i x = T i x := by
    by_contra n
    exact empty ⟨i,mem_filter.mpr ⟨mem_univ _,n⟩⟩
  have xa := (mem_erase.mp (mem_erase.mp hx).2).1
  have xb := (mem_erase.mp hx).1
  apply diff
  refine S.sign_gram_unique T h.rank h.diag h.pair h.sg {a,b,x} ?_ ?_
  · simp [h.ne,xa.symm,xb.symm]
  · intro i hi j
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact (h.rows _).1
    · exact (h.rows _).2
    · exact (h.reverse (column j).symm).symm

theorem anchor_ratio (x : Label) (small : (S.changes T x).card ≤ 5) :
    ∃ t : ℂ, ∀ i ∈ S.changes T x, S.signGram i a = t * S.signGram i b := by
  obtain ⟨af,ae⟩ := S.flip_polar T h.rank h.diag h.pair h.sg a (fun i => (h.cols i).1) x
  obtain ⟨bf,be⟩ := S.flip_polar T h.rank h.diag h.pair h.sg b (fun i => (h.cols i).2) x
  obtain ⟨t,eq⟩ := S.flip_flat _ small _ _ af bf ae be
  refine ⟨t,fun i hi => ?_⟩
  apply mul_right_cancel₀ (show S.signGram i x ≠ 0 from S.overlap_nonzero i x)
  linear_combination eq i hi / 5

theorem common_changes (x y : Label) (small : (S.changes T x).card ≤ 5)
    (same : S.changes T x = S.changes T y) :
    ∃ t : ℂ, ∀ i ∈ S.changes T x, S.signGram i x = t * S.signGram i y := by
  obtain ⟨af,ae⟩ := S.flip_polar T h.rank h.diag h.pair h.sg a (fun i => (h.cols i).1) x
  obtain ⟨bf,be⟩ := S.flip_polar T h.rank h.diag h.pair h.sg a (fun i => (h.cols i).1) y
  unfold changes at same
  rw [← same] at bf be
  obtain ⟨t,eq⟩ := S.flip_flat _ small _ _ af bf ae be
  refine ⟨t,fun i hi => ?_⟩
  apply mul_left_cancel₀ (show S.signGram i a ≠ 0 from S.overlap_nonzero i a)
  linear_combination eq i hi / 5

/-- Two intersecting small neighborhoods lie in a single level of the
ratio of the common columns. Their union has at most six elements. -/
theorem small_union (x y : Label) (sx : (S.changes T x).card ≤ 5)
    (sy : (S.changes T y).card ≤ 5) (k : Label)
    (hx : k ∈ S.changes T x) (hy : k ∈ S.changes T y) :
    (S.changes T x ∪ S.changes T y).card ≤ 6 := by
  obtain ⟨t,p⟩ := h.anchor_ratio x sx
  obtain ⟨u,q⟩ := h.anchor_ratio y sy
  have eq : t = u := mul_right_cancel₀ (show S.signGram k b ≠ 0 from S.overlap_nonzero k b)
    ((p k hx).symm.trans (q k hy))
  subst u
  have prop (i) (hi : i ∈ S.changes T x ∪ S.changes T y) :
      S.signGram i a = t * S.signGram i b :=
    (mem_union.mp hi).elim (p i) (q i)
  have nz : t ≠ 0 := by
    intro z
    apply S.overlap_nonzero k a
    change S.signGram k a = 0
    rw [p k hx,z,zero_mul]
  refine (S.rank_one_rectangle _ {a,b} (by rw [card_pair h.ne]) ?_).1
  intro i hi j hj
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact ⟨1,fun _ _ => (one_mul _).symm⟩
  · exact ⟨t,prop⟩
  · refine ⟨t⁻¹,fun l hl => ?_⟩
    change S.signGram l _ = t⁻¹ * S.signGram l _
    rw [prop l hl,inv_mul_cancel_left₀ nz]
  · exact ⟨1,fun _ _ => (one_mul _).symm⟩

theorem changes_fiber (B A : Finset Label) (sz : B.card = 5)
    (same : ∀ i ∈ A, S.changes T i = B) : A.card ≤ 2 := by
  by_contra! large
  have le : B.card ≤ 2 := by
    refine (S.rank_one_rectangle B A (by omega) ?_).2 (by omega)
    intro i hi j hj
    have e := h.common_changes i j (by rw [same _ hi,sz]) ((same _ hi).trans (same _ hj).symm)
    rw [same _ hi] at e
    exact e
  omega

end SignPair
end Sic4.SIC
