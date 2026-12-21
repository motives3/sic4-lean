import Sic4.TernaryDouble
import Sic4.TernaryPack
import Sic4.TernarySmall

/-! No odd functional can first appear on fifteen or sixteen labels.
After adjoining two new labels, their degree-one and degree-two path
sums suffice for every symmetric expression in the two labels. -/
namespace Sic4.SIC
open Finset
variable {a : Label} {g : List Letter → ZMod 3}

private theorem lives_append {A : Finset Label} {u v : List Letter}
    (hu : LivesOn A u) (hv : LivesOn A v) : LivesOn A (u ++ v) := by
  intro e he
  exact (List.mem_append.mp he).elim (hu e) (hv e)

private theorem vanishing_prefix (h : OddMoments a g) {A : Finset Label} {x : Label}
    (p : List Letter) (w : List Letter) (hw : LivesOn A w)
    (dead : ∀ v, LivesOn A v → g (pathBlocks x p ++ v) = 0)
    (q : List Letter) (hq : LivesOn A q) :
    g (q ++ (pathBlocks x p ++ w)) = 0 := by
  have perm : (q ++ (pathBlocks x p ++ w)).Perm (pathBlocks x p ++ (q ++ w)) := by
    rw [← List.append_assoc,← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  rw [h.1.1 _ _ perm]
  exact dead _ (lives_append hq hw)

theorem OddMoments.last_labels (h : OddMoments a g) {A : Finset Label} (root : a ∈ A)
    {x : Label} (fresh : x ∉ A) (kill : ∀ v, LivesOn A v → g v = 0)
    {w : List Letter} (base : LivesOn (insert x A) w) (nz : g w ≠ 0) : A.card ≤ 13 := by
  by_contra! lo
  have hi : A.card ≤ 15 := by
    have le := card_le_univ (insert x A)
    rw [card_insert_of_notMem fresh,Fintype.card_fin] at le
    omega
  have ex : ∃ n : ℕ, ∃ p v : List Letter, p.length = n ∧ LivesOn A p ∧ LivesOn A v ∧
      g (pathBlocks x p ++ v) ≠ 0 := by
    obtain ⟨p,v,hp,hv,e⟩ := h.pack root fresh base nz
    exact ⟨p.length,p,v,rfl,hp,hv,e⟩
  classical
  obtain ⟨p,v,len,hp,hv,live⟩ := Nat.find_spec ex
  have dead (q u : List Letter) (s : q.length < Nat.find ex)
      (hq : LivesOn A q) (hu : LivesOn A u) : g (pathBlocks x q ++ u) = 0 := by
    by_contra e
    exact s.not_ge (Nat.find_min' ex ⟨q,u,rfl,hq,hu,e⟩)
  rcases p with _|⟨⟨i,j⟩,p⟩
  · exact live (kill _ hv)
  obtain ⟨⟨hi',hj⟩,hp⟩ := livesOn_cons.mp hp
  have old (q) (hq : LivesOn A q) : g (q ++ (pathBlocks x p ++ v)) = 0 :=
    vanishing_prefix h p v hv (fun u hu => dead p u (by rw [← len]; simp) hp hu) q hq
  change g ((i,x)::(x,j)::(pathBlocks x p ++ v)) ≠ 0 at live
  by_cases full : A.card = 15
  · have c : Aᶜ = {x} := by
      have m := card_compl A
      rw [Fintype.card_fin,full] at m
      exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_compl.mpr fresh))
        (by rw [card_singleton,m]) |>.symm
    have e := h.1.2.2.2.2.1 i j (pathBlocks x p ++ v)
    have z (u) (hu : u ∈ A) : g ((i,u)::(u,j)::(pathBlocks x p ++ v)) = 0 := old [(i,u),(u,j)] (by simp [hi',hj,hu,LivesOn])
    rw [← sum_add_sum_compl A, sum_eq_zero z,zero_add,c,sum_singleton,
      show g ((i,j)::(pathBlocks x p ++ v)) = 0 from old [(i,j)] (by simp [hi',hj,LivesOn]),
      mul_zero] at e
    exact live e
  have count : ((Aᶜ).erase x).card = 1 := by
    rw [card_erase_of_mem (mem_compl.mpr fresh),card_compl,Fintype.card_fin]
    omega
  obtain ⟨y,ey⟩ := card_eq_one.mp count
  have xy : x ≠ y := by
    intro e
    exact notMem_erase x Aᶜ (ey.symm ▸ (show x ∈ ({y} : Finset Label) by simp [e]))
  have cover : Aᶜ = {x,y} := by
    rw [← ey,insert_erase (mem_compl.mpr fresh)]
  rcases p with _|⟨⟨k,l⟩,q⟩
  · have eq := h.contract_one root fresh kill hv hi' hj live
    have m : A.card = 14 := by omega
    rw [m] at eq
    exact (by decide : ¬ (16 - 14) % 3 = 0) eq
  obtain ⟨⟨hk,hl⟩,hq⟩ := livesOn_cons.mp hp
  apply live
  refine h.double_kill cover xy (pathBlocks x q ++ v) ?_ ?_ hi' hj hk hl
  · exact vanishing_prefix h q v hv (fun u hu => dead q u (by rw [← len,List.length_cons,List.length_cons]; omega) hq hu)
  · intro r hr b hb c hc
    let z := (b,c) :: q
    have hz : LivesOn A z := livesOn_cons.mpr ⟨⟨hb,hc⟩,hq⟩
    have result := dead z (r ++ v) (by rw [← len]; simp [z]) hz (lives_append hr hv)
    change g ((b,x)::(x,c)::(pathBlocks x q ++ (r ++ v))) = 0 at result
    have perm : (r ++ (pathBlocks x q ++ v)).Perm (pathBlocks x q ++ (r ++ v)) := by
      rw [← List.append_assoc,← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    exact (h.1.1 _ _ (perm.cons _ |>.cons _)).trans result

end Sic4.SIC
