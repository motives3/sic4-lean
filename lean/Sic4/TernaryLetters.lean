import Sic4.TernaryMove
import Sic4.TernaryWordBox
import Mathlib.Data.Set.Card

/-! A uniform scalar alphabet for the entries of all marked copies
of a single physical system and its conjugate. -/
noncomputable section
namespace Sic4.SIC
open Finset
open scoped Classical

private def triplesFirst : Finset (Label × Label × Label) :=
  univ.filter fun p => p.1 < p.2.1 ∧ p.1 < p.2.2 ∧ p.2.1 ≠ p.2.2

set_option maxHeartbeats 1600000 in
private theorem triplesFirst_card : triplesFirst.card = 1120 := by
  decide +kernel

private theorem cyclic (S : SIC) (x y z : Label) : S.triple x y z = S.triple y z x := by
  unfold triple
  ring

private theorem first (S : SIC) (x y z : Label) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ p ∈ triplesFirst, S.triple p.1 p.2.1 p.2.2 = S.triple x y z := by
  rcases lt_or_gt_of_ne xy with a|a <;> rcases lt_or_gt_of_ne xz with b|b
  · exact ⟨(x,y,z),mem_filter.mpr ⟨mem_univ _,a,b,yz⟩,rfl⟩
  · exact ⟨(z,x,y),mem_filter.mpr ⟨mem_univ _,b,b.trans a,xy⟩,cyclic S z x y⟩
  · exact ⟨(y,z,x),mem_filter.mpr ⟨mem_univ _,a.trans b,a,xz.symm⟩,(cyclic S x y z).symm⟩
  · rcases lt_or_gt_of_ne yz with c|c
    · exact ⟨(y,z,x),mem_filter.mpr ⟨mem_univ _,c,a,xz.symm⟩,(cyclic S x y z).symm⟩
    · exact ⟨(z,x,y),mem_filter.mpr ⟨mem_univ _,b,c,xy⟩,cyclic S z x y⟩

def letterBound (a : Label) (l : Letter) : ℕ :=
  if l.1 = a ∨ l.2 = a ∨ l.1 = l.2 then 0 else 1119

private theorem constant_letter (a : Label) (l : Letter)
    (d : l.1 = a ∨ l.2 = a ∨ l.1 = l.2) (X Y : shapeChart a) :
    X.val l.1 l.2 = Y.val l.1 l.2 := by
  rcases d with d|d|d
  · rw [d,X.property.2.2.2,Y.property.2.2.2]
  · rw [d]
    by_cases h : a = l.1
    · rw [← h,X.property.2.1,Y.property.2.1]
    have x := X.property.2.2.1 _ _ h
    have y := Y.property.2.2.1 _ _ h
    rw [X.property.2.2.2,one_mul] at x
    rw [Y.property.2.2.2,one_mul] at y
    exact x.trans y.symm
  · rw [d,X.property.2.1,Y.property.2.1]

theorem letter_bound (S : SIC) (a : Label) (l : Letter) :
    (Set.range (fun p : Orientation => (copyChart S a p).val l.1 l.2)).ncard ≤
      letterBound a l + 1 := by
  unfold letterBound
  split
  · rename_i h
    let Y := copyChart S a (false,1)
    have sub : (Set.range fun p : Orientation => (copyChart S a p).val l.1 l.2) ⊆
        ({Y.val l.1 l.2} : Set ℂ) := by
      rintro _ ⟨i,rfl⟩
      exact constant_letter a l h _ _
    exact (Set.ncard_le_ncard sub (Set.finite_singleton _)).trans (by simp)
  · rename_i h
    push_neg at h
    let T (p : Label × Label × Label) := 5 * S.triple p.1 p.2.1 p.2.2
    have sub : (Set.range fun p : Orientation => (copyChart S a p).val l.1 l.2) ⊆
        (↑(triplesFirst.image T) : Set ℂ) := by
      rintro _ ⟨⟨b,e⟩,rfl⟩
      have aux (x y : Label) (hx : x ≠ a) (hy : y ≠ a) (xy : x ≠ y) :
          S.chartGram (e a) (e x) (e y) ∈ triplesFirst.image T := by
        obtain ⟨p,hp,r⟩ := first S _ _ _ (e.injective.ne hx.symm)
          (e.injective.ne hy.symm) (e.injective.ne xy)
        refine mem_image.mpr ⟨p,hp,?_⟩
        unfold T
        rw [r,chart_triple,if_neg (e.injective.ne hy.symm)]
        ring
      cases b
      · exact aux _ _ h.1 h.2.1 h.2.2
      · have rev := flip_copy S a false e l
        simp only [reverseLetter,h.1,h.2.1,or_self,if_false,Bool.not_false] at rev
        dsimp only
        rw [← rev]
        exact aux _ _ h.2.1 h.1 h.2.2.symm
    exact (Set.ncard_le_ncard sub).trans (by rw [Set.ncard_coe_finset]; exact card_image_le.trans triplesFirst_card.le)

set_option maxHeartbeats 800000 in
theorem letter_total (a : Label) : ∑ l, letterBound a l = 234990 := by
  let e := Equiv.swap a (0 : Label)
  calc
    _ = ∑ l, letterBound 0 l := by
      refine Fintype.sum_equiv (Equiv.prodCongr e e) _ _ ?_
      intro l
      have s (x : Label) : e x = 0 ↔ x = a := by
        rw [← show e a = 0 from Equiv.swap_apply_left a 0,e.injective.eq_iff]
      simp only [letterBound,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,s,e.injective.eq_iff]
    _ = 234990 := by decide +kernel

def halfBound (a : Label) (l : Letter) : ℕ :=
  if l.1 = a ∨ l.2 = a ∨ l.1 = l.2 then 0 else 560

theorem scalar_width (S : SIC) (a : Label) (l : Letter) :
    (Set.range (fun p : Orientation => (copyChart S a p).val l.1 l.2)).ncard ≤
      2 * halfBound a l + 1 := by
  apply (letter_bound S a l).trans
  unfold halfBound letterBound
  split <;> decide

theorem half_total (a : Label) : ∑ l, halfBound a l = 117600 := by
  have eq (l) : 1119 * halfBound a l = 560 * letterBound a l := by
    unfold halfBound letterBound
    split <;> decide
  have h := congrArg (fun x : ℕ => 560*x) (letter_total a)
  change 560 * ∑ l, letterBound a l = 560 * 234990 at h
  rw [mul_sum] at h
  simp only [← eq,← mul_sum] at h
  omega

theorem half_length (a : Label) (w : List Letter) (bound : ∀ l, w.count l ≤ halfBound a l)
    (single : ∀ l, w.count l = 0 ∨ w.count l.swap = 0) : w.length ≤ 58800 := by
  have pair (l : Letter) : w.count l + w.count l.swap ≤ halfBound a l := by
    rcases single l with h|h
    · have eq : halfBound a l.swap = halfBound a l := by
        simp only [halfBound,Prod.fst_swap,Prod.snd_swap,eq_comm (a := l.2) (b := l.1),
          ← or_assoc,(or_comm : l.2 = a ∨ l.1 = a ↔ l.1 = a ∨ l.2 = a)]
      rw [h,zero_add,← eq]
      exact bound _
    · rw [h,add_zero]
      exact bound _
  have sub := sum_le_sum (s := univ) (fun l _ => pair l)
  have ex : ∑ l : Letter, w.count l.swap = ∑ l, w.count l :=
    Equiv.sum_comp (Equiv.prodComm _ _) (fun l => w.count l)
  have sc (v : List Letter) : ∑ l, v.count l = v.length := by
    induction v with
    | nil => simp
    | cons l v ih =>
      simp only [List.count_cons,beq_iff_eq,sum_add_distrib,ih,sum_ite_eq,mem_univ,
        if_true,List.length_cons]
  rw [sum_add_distrib,ex,sc,half_total] at sub
  omega

end Sic4.SIC
