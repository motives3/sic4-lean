import Sic4.TightFace
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

noncomputable section
namespace Sic4.TwoGraph
open Finset
open scoped Classical

abbrev collection (n : ℕ) := (univ : Finset Label).powersetCard n
abbrev triangles (F : Coloring) (b : Bool) := faces F b univ
def quartets (F : Coloring) (b : Bool) := (collection 4).filter (Mono F b)
def corners (F : Coloring) (b : Bool) :=
  (triangles F b).filter fun t => (candidates F b t).card = 3

def above (W : Finset (Finset Label)) (e : Finset Label) :=
  W.filter fun u => e ⊆ u

variable {F : Coloring} {b : Bool} {t : Finset Label}

theorem mem_triangles : t ∈ triangles F b ↔ t.card = 3 ∧ F t = b := by
  simp [triangles,faces,mem_powersetCard]

theorem mem_quartets : t ∈ quartets F b ↔ t.card = 4 ∧ Mono F b t := by
  simp [quartets,collection,mem_powersetCard]

theorem lift_count (W : Finset (Finset Label)) (k : ℕ)
    (Q : Finset Label → Prop) [DecidablePred Q]
    (hw : ∀ u, u ∈ W ↔ u.card = k+1 ∧ Q u)
    (e : Finset Label) (he : e.card = k) :
    (above W e).card = ((univ \ e).filter fun x => Q (insert x e)).card := by
  symm
  apply card_bij (fun x _ => insert x e)
  · intro x hx
    have out := (mem_sdiff.mp (mem_filter.mp hx).1).2
    exact mem_filter.mpr ⟨(hw _).mpr ⟨by rw [card_insert_of_notMem out,he],
      (mem_filter.mp hx).2⟩,subset_insert _ _⟩
  · intro x hx y _ hy
    exact (mem_insert.mp (hy ▸ (mem_insert_self x e))).resolve_right
      (mem_sdiff.mp (mem_filter.mp hx).1).2
  · intro u hu
    obtain ⟨mem,sub⟩ := mem_filter.mp hu
    obtain ⟨sz,p⟩ := (hw u).mp mem
    have one : (u \ e).card = 1 := by rw [card_sdiff_of_subset sub,he,sz]; omega
    obtain ⟨x,hx⟩ := card_eq_one.mp one
    have out : x ∉ e := (mem_sdiff.mp (show x ∈ u \ e by rw [hx];simp)).2
    have eq : insert x e = u := by
      rw [← singleton_union,← hx,sdiff_union_of_subset sub]
    exact ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,out⟩,eq.symm ▸ p⟩,eq⟩

private theorem color_step {x : Label} (hx : x ∉ t) (ht : t.card = 3) (col : F t = b) :
    (faces F b (insert x t)).card =
    ((t.powersetCard 2).filter fun e => F (insert x e) = b).card + 1 := by
  have self : t.powersetCard 3 = {t} := by
    simpa only [ht] using powersetCard_self t
  let L := (t.powersetCard 2).filter fun e => F (insert x e) = b
  have ne (u) (hu : u ∈ L) : x ∉ u := fun h =>
    hx ((mem_powersetCard.mp (mem_filter.mp hu).1).1 h)
  have no : t ∉ L.image (insert x) := by
    intro h
    obtain ⟨u,_,e⟩ := mem_image.mp h
    exact hx (e ▸ mem_insert_self x u)
  have inj : Set.InjOn (fun u : Finset Label => insert x u) ↑L := by
    intro a ha c hc ee
    have t' := congrArg (fun z : Finset Label => z.erase x) ee
    simpa only [erase_insert (ne _ ha), erase_insert (ne _ hc)] using t'
  unfold faces
  rw [powersetCard_succ_insert hx 2,self,filter_union,filter_image,filter_singleton,
    if_pos col,singleton_union]
  exact (card_insert_of_notMem no).trans (congrArg (· + 1) (card_image_of_injOn inj))

private theorem edge_step (col : F t = b) {e : Finset Label}
    (ht : t.card = 3) (he : e ∈ t.powersetCard 2) :
    (above (triangles F b) e).card =
      (∑ x ∈ univ \ t, if F (insert x e) = b then 1 else 0) + 1 := by
  obtain ⟨et,sz⟩ := mem_powersetCard.mp he
  rw [lift_count _ 2 (fun u => F u = b) (fun u => mem_triangles) e sz]
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (t \ e).card = 1 by
    rw [card_sdiff_of_subset et,ht,sz])
  have de : insert y e = t := by rw [← singleton_union,← hy,sdiff_union_of_subset et]
  have yt : y ∈ t := de ▸ mem_insert_self y e
  have rest : (univ \ e) = insert y (univ \ t) := by
    ext x
    have yn : y ∉ e := (mem_sdiff.mp (show y ∈ t \ e by rw [hy];simp)).2
    rw [← de]
    simp only [mem_sdiff,mem_univ,mem_insert]
    by_cases h : x = y
    · simp [h,yn]
    tauto
  rw [rest,filter_insert,if_pos (show F (insert y e) = b by rw [de,col]),
    card_insert_of_notMem (by simp [yt]),sum_boole,Nat.cast_id]

theorem per_face (par : Parity F) (ht : t ∈ triangles F b) :
    (∑ e ∈ t.powersetCard 2, (above (triangles F b) e).card) =
      16 + 2 * (candidates F b t).card := by
  obtain ⟨sz,col⟩ := mem_triangles.mp ht
  have n : (t.powersetCard 2).card = 3 := by rw [card_powersetCard,sz];rfl
  have m : (univ \ t).card = 13 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,sz]
  have atx (x) (hx : x ∈ univ \ t) :
      (∑ e ∈ t.powersetCard 2, if F (insert x e) = b then 1 else 0) =
      1 + 2 * (if Mono F b (insert x t) then 1 else 0) := by
    have out := (mem_sdiff.mp hx).2
    have four : (insert x t).card = 4 := by rw [card_insert_of_notMem out,sz]
    have h := color_step out sz col
    have eq := par _ four b
    rw [sum_boole,Nat.cast_id,← face_cap four]
    split <;> omega
  rw [sum_congr rfl (fun e he => edge_step col sz he),sum_add_distrib,
    sum_const,smul_eq_mul,n,sum_comm,sum_congr rfl atx,sum_add_distrib,
    sum_const,smul_eq_mul,m,← mul_sum,sum_boole,Nat.cast_id]
  unfold candidates
  omega

end Sic4.TwoGraph
