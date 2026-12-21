import Sic4.TightFaceCount
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

noncomputable section
namespace Sic4.TwoGraph
open Finset
open scoped Classical

variable {F : Coloring} {b : Bool}

private theorem incid (L R : Finset (Finset Label)) (w : Finset Label → ℕ) :
    (∑ e ∈ L, (above R e).card * w e) =
      ∑ t ∈ R, ∑ e ∈ L with e ⊆ t, w e := by
  have step (e) : (above R e).card * w e =
      ∑ _t ∈ R with e ⊆ _t, w e := by rw [sum_const,smul_eq_mul]; rfl
  rw [sum_congr rfl (fun e _ => step e)]
  simp only [sum_filter]
  rw [sum_comm]

private theorem contained (t : Finset Label) :
    ((collection 2).filter fun e => e ⊆ t) = t.powersetCard 2 := by
  ext
  simp [collection,mem_powersetCard,and_comm]

theorem edge_sum (F : Coloring) (b : Bool) :
    (∑ e ∈ collection 2, (above (triangles F b) e).card) =
      3 * (triangles F b).card := by
  have eq := incid (collection 2) (triangles F b) (fun _ => 1)
  simp only [mul_one,contained,sum_const,smul_eq_mul] at eq
  rw [eq]
  have h (t) (ht : t ∈ triangles F b) : (t.powersetCard 2).card = 3 := by
    rw [card_powersetCard,(mem_triangles.mp ht).1]; rfl
  rw [sum_congr rfl h,sum_const,smul_eq_mul,mul_comm]

private theorem degree_total {e : Finset Label} (F : Coloring) (he : e ∈ collection 2) :
    (above (triangles F true) e).card + (above (triangles F false) e).card = 14 := by
  have two := (mem_powersetCard.mp he).2
  rw [lift_count _ 2 (fun u => F u = true) (fun u => mem_triangles) e two,
      lift_count _ 2 (fun u => F u = false) (fun u => mem_triangles) e two]
  simpa only [Bool.not_eq_true, card_sdiff_of_subset (subset_univ e),card_univ,
    Fintype.card_fin,two] using
    filter_card_add_filter_neg_card_eq_card (s := univ \ e) (fun x => F (insert x e) = true)

theorem per_color (par : Parity F) (col : Bool) :
    (∑ e ∈ collection 2, (above (triangles F col) e).card ^ 2) =
      16 * (triangles F col).card + 2 * ∑ t ∈ triangles F col, (candidates F col t).card := by
  have eq := incid (collection 2) (triangles F col) (fun e => (above (triangles F col) e).card)
  simp only [contained] at eq
  simp_rw [sq]
  rw [eq,sum_congr rfl (fun t ht => per_face par ht),sum_add_distrib,← mul_sum,
    sum_const,smul_eq_mul,mul_comm (triangles F col).card]

theorem corner_lower (par : Parity F) (no : NoFive F) (col : Bool) :
    (∑ t ∈ triangles F col, (candidates F col t).card) ≤
      2 * (triangles F col).card + (corners F col).card := by
  have le (t) (ht : t ∈ triangles F col) :
      (candidates F col t).card ≤ 2 + if (candidates F col t).card = 3 then 1 else 0 := by
    have := candidates_cap par no (mem_triangles.mp ht).1 col
    split <;> omega
  have bound := sum_le_sum le
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ 2,sum_boole,Nat.cast_id] at bound
  exact bound

theorem corner_bound (par : Parity F) (no : NoFive F) :
    (corners F false).card ≤ (corners F true).card := by
  have cv {t} (ht : t ∈ corners F false) :
      F (candidates F false t) = true ∧ candidates F true (candidates F false t) = t :=
    candidates_dual par no (mem_triangles.mp (mem_filter.mp ht).1).1 (mem_filter.mp ht).2
  apply card_le_card_of_injOn (candidates F false)
  · intro t ht
    apply mem_filter.mpr
    refine ⟨mem_triangles.mpr ⟨(mem_filter.mp ht).2,(cv ht).1⟩,?_⟩
    rw [(cv ht).2]
    exact (mem_triangles.mp (mem_filter.mp ht).1).1
  intro t ht u hu e
  exact (cv ht).2.symm.trans ((congrArg _ e).trans (cv hu).2)

private theorem triangle_cover (F : Coloring) :
    (triangles F true).card + (triangles F false).card = 560 := by
  have n : (collection 3).card = 560 := by
    rw [collection,card_powersetCard,card_univ,Fintype.card_fin]; rfl
  simpa only [triangles,faces,Bool.not_eq_true] using
    (filter_card_add_filter_neg_card_eq_card (s := collection 3) (fun t => F t = true)).trans n

/-- No triangle has degree seven at all three pairs. Assigning an
exceptional pair to each triangle and counting all fourteen triangles
above a pair shows that at least 40 pairs contribute to the variance. -/
theorem off_center (par : Parity F) (col : Bool) :
    40 ≤ ∑ e ∈ collection 2, if (above (triangles F col) e).card = 7 then 0 else 1 := by
  let w := fun e => if (above (triangles F col) e).card = 7 then (0 : ℕ) else 1
  have ct (e) (he : e ∈ collection 2) : (above (collection 3) e).card = 14 := by
    have mem (u : Finset Label) : u ∈ collection 3 ↔ u.card = 2+1 ∧ True := by
      simp [collection,mem_powersetCard]
    have two := (mem_powersetCard.mp he).2
    rw [lift_count _ 2 (fun _ => True) mem e two]
    simp [card_sdiff_of_subset (subset_univ e),two]
  have lt (t) (ht : t ∈ collection 3) : 1 ≤ ∑ e ∈ t.powersetCard 2, w e := by
    by_contra! h
    have n : (∑ e ∈ t.powersetCard 2, w e) = 0 := by omega
    have sz := (mem_powersetCard.mp ht).2
    have all (e) (he : e ∈ t.powersetCard 2) :
        (above (triangles F (F t)) e).card = 7 := by
      have et : e ∈ collection 2 := mem_powersetCard.mpr
        ⟨subset_univ _,(mem_powersetCard.mp he).2⟩
      have h7 : (above (triangles F col) e).card = 7 := by
        have z := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp n e he
        by_contra hne
        simp [w,hne] at z
      have eq := degree_total F et
      cases col <;> cases F t <;> omega
    have sz3 : (t.powersetCard 2).card = 3 := by rw [card_powersetCard,sz];rfl
    have f := per_face par (mem_triangles.mpr (show t.card = 3 ∧ F t = F t from ⟨sz,rfl⟩))
    rw [sum_congr rfl all,sum_const,smul_eq_mul,sz3] at f
    omega
  have eq := incid (collection 2) (collection 3) w
  rw [sum_congr rfl (fun e he => congrArg (· * w e) (ct e he)), ← mul_sum] at eq
  simp only [contained] at eq
  have n : (collection 3).card = 560 := by
    rw [collection,card_powersetCard,card_univ,Fintype.card_fin]; rfl
  have h := sum_le_sum lt
  rw [sum_const,smul_eq_mul,n,← eq] at h
  change 40 ≤ ∑ e ∈ collection 2, w e
  omega

/-- Summing the tangent inequality for the square at degree seven
with a unit gain away from seven gives a lower bound for extensions. -/
theorem extension_lower (par : Parity F) (col : Bool) :
    13 * (triangles F col).card ≤
    (∑ t ∈ triangles F col, (candidates F col t).card) + 2920 := by
  have edges : (collection 2).card = 120 := by
    rw [collection,card_powersetCard,card_univ,Fintype.card_fin]; rfl
  have square (d : ℕ) : 14 * d + (if d = 7 then 0 else 1) ≤ d^2 + 49 := by
    split
    · subst d; decide
    · rename_i h
      rcases lt_or_gt_of_ne h with h|h
      · have : d ≤ 6 := by omega
        nlinarith
      · have : 8 ≤ d := by omega
        nlinarith
  have h := sum_le_sum (s := collection 2)
    (fun e _ => square (above (triangles F col) e).card)
  rw [sum_add_distrib,← mul_sum, edge_sum, sum_add_distrib, per_color par, sum_const, edges,
    smul_eq_mul] at h
  have diff := off_center par col
  omega

/-- At least 160 negative triangles extend in three ways. -/
theorem many_corners (par : Parity F) (no : NoFive F) :
    160 ≤ (corners F true).card := by
  have e := triangle_cover F
  have a := extension_lower par true
  have b := extension_lower par false
  have c := corner_lower par no true
  have d := corner_lower par no false
  have f := corner_bound par no
  omega

theorem quartet_sum (F : Coloring) (b : Bool) :
    (∑ t ∈ triangles F b, (candidates F b t).card) = 4 * (quartets F b).card := by
  have eq := incid (triangles F b) (quartets F b) (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at eq
  have ct (t) (ht : t ∈ triangles F b) :
      (above (quartets F b) t).card = (candidates F b t).card :=
    lift_count _ 3 (Mono F b) (fun _ => mem_quartets) _ (mem_triangles.mp ht).1
  have cq (q) (hq : q ∈ quartets F b) :
      ((triangles F b).filter fun t => t ⊆ q).card = 4 := by
    have e : ((triangles F b).filter fun t => t ⊆ q) = faces F b q := by
      ext t
      simp [triangles,faces,mem_powersetCard,and_assoc,and_comm]
    rw [e]
    exact (face_cap (mem_quartets.mp hq).1).mpr (mem_quartets.mp hq).2
  rw [sum_congr rfl ct,sum_congr rfl cq,sum_const,smul_eq_mul,mul_comm _ 4] at eq
  exact eq

/-- The negative quartets with three or four faces that each have
three extensions to negative quartets. -/
def rich (F : Coloring) : Finset (Finset Label) :=
  (quartets F true).filter fun q => 3 ≤ ((corners F true).filter fun t => t ⊆ q).card

private theorem corner_incidence (F : Coloring) :
    3 * (corners F true).card ≤ 2 * (quartets F true).card + 2 * (rich F).card := by
  have eq := incid (corners F true) (quartets F true) (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at eq
  have ct (t) (ht : t ∈ corners F true) :
      (above (quartets F true) t).card = 3 :=
    (lift_count _ 3 (Mono F true) (fun _ => mem_quartets) t
      (mem_triangles.mp (mem_filter.mp ht).1).1).trans (mem_filter.mp ht).2
  let m := fun q : Finset Label => ((corners F true).filter fun t => t ⊆ q).card
  have le (q) (hq : q ∈ quartets F true) :
      m q ≤ 2 + 2 * (if 3 ≤ m q then 1 else 0) := by
    have sub : ((corners F true).filter fun t => t ⊆ q) ⊆ q.powersetCard 3 := by
      intro t ht
      obtain ⟨mem,inc⟩ := mem_filter.mp ht
      exact mem_powersetCard.mpr ⟨inc,(mem_triangles.mp (mem_filter.mp mem).1).1⟩
    have cap : m q ≤ 4 :=
      (card_le_card sub).trans_eq (by rw [card_powersetCard,(mem_quartets.mp hq).1]; rfl)
    split <;> omega
  have bound := sum_le_sum le
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ 2,← mul_sum,sum_boole,Nat.cast_id] at bound
  rw [sum_congr rfl ct,sum_const,smul_eq_mul,mul_comm _ 3] at eq
  exact eq.trans_le bound

/-- In a two-graph on sixteen vertices without a homogeneous five-set,
at least 60 negative quartets have three or more faces with three
extensions each. -/
theorem many_rich (par : Parity F) (no : NoFive F) :
    60 ≤ (rich F).card := by
  have low := many_corners par no
  have ci := corner_incidence F
  have n := extension_lower par true
  have c := corner_lower par no true
  have q := quartet_sum F true
  omega

theorem tight_quartet (par : Parity F) (no : NoFive F) :
    ∃ q : Finset Label, q.card = 4 ∧ Mono F true q ∧
      3 ≤ ((corners F true).filter fun t => t ⊆ q).card := by
  have m := many_rich par no
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (rich F).card by omega)
  obtain ⟨mem,size⟩ := mem_filter.mp hq
  exact ⟨q,(mem_quartets.mp mem).1,(mem_quartets.mp mem).2,size⟩


/-- Two distinct negative quartets, each with at least three tight faces,
share a tight face. No hypothesis about the realization of the signs
by complex lines is needed. -/
theorem rich_overlap (par : Parity F) (no : NoFive F) :
    ∃ q ∈ rich F, ∃ r ∈ rich F, q ≠ r ∧ ∃ t ∈ corners F true, t ⊆ q ∧ t ⊆ r := by
  by_contra! bad
  have small (t) (ht : t ∈ corners F true) : (above (rich F) t).card ≤ 1 := by
    apply card_le_one.mpr
    intro q hq r hr
    obtain ⟨qm,qt⟩ := mem_filter.mp hq
    obtain ⟨rm,rt⟩ := mem_filter.mp hr
    exact of_not_not fun h => bad q qm r rm h t ht qt rt
  have eq := incid (corners F true) (rich F) (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at eq
  have low := sum_le_sum (s := rich F) (fun q hq => (mem_filter.mp hq).2)
  have up := sum_le_sum small
  rw [sum_const,smul_eq_mul,mul_comm _ 3,← eq] at low
  rw [sum_const,smul_eq_mul,mul_one] at up
  have n := extension_lower par true
  have c := corner_lower par no true
  have q := quartet_sum F true
  have many := many_corners par no
  have ci := corner_incidence F
  omega

end Sic4.TwoGraph
