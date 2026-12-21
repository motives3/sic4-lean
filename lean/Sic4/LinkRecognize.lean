import Sic4.LinkAngles
import Sic4.LinkBorder
import Sic4.LinkPigeon
import Sic4.LinkTriangle

/-! A positive triangle with the five allowed real parts on all three
incident edges forces a positive quartet. -/
noncomputable section
namespace Sic4.Link
open Finset

def allowed (S : SIC) (a b : Label) : Prop :=
  ∀ k ∈ away a b, palette (x S a b k)

variable {S : SIC} {a b c : Label}

theorem allowed.two (h : allowed S a b) (ab : a ≠ b) :
    ((away a b).filter fun k => x S a b k = 1).card = 2 :=
  (palette_counts _ _ (away_card a b ab) h (sum_x S a b ab) (sum_x_sq S a b ab)).1

private theorem rows (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : x S a b c = 1) (p : allowed S a b) :
    counts ((away a b).erase c) (x S a b) := by
  obtain ⟨one,zero⟩ := palette_counts _ _ (away_card a b ab) p
    (sum_x S a b ab) (sum_x_sq S a b ab)
  have hc : c ∈ away a b := by simp [away,ac.symm,bc.symm]
  constructor
  · rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨hc,h⟩),one]
  · have no : c ∉ (away a b).filter (fun k => x S a b k = 0) := by simp [h]
    rw [filter_erase,erase_eq_of_notMem no,zero]

private theorem pairs (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : x S a b c = 1) (p : allowed S a b) (q : allowed S b c) (r : allowed S c a) :
    goodPair ((away a b).erase c) (x S a b) (x S b c) (x S c a) := by
  have eq : away a b = away b a := erase_right_comm
  constructor
  · rw [eq,← sum_x_mul S b a c ab.symm bc ac]
    exact sum_congr rfl fun k _ => congrArg (· * x S b c k) (x_swap_left S a b k)
  have f (k : Label) (hk : k ∈ (away a b).erase c) :
      (x S a b k = g → x S b c k = g → x S c a k = 1) ∧
      (x S a b k = 0 → x S b c k = 0 → x S c a k = 1) := by
    obtain ⟨ck,bk,ak⟩ : k ≠ c ∧ k ≠ b ∧ k ≠ a := by simpa [away] using hk
    exact link_angles _ _ _ (phase_normSq S a b k ab ak.symm bk.symm)
      (phase_normSq S b c k bc bk.symm ck.symm) (phase_normSq S c a k ac.symm ck.symm ak.symm)
      (fan_prod S a b c k ak.symm bk.symm ck.symm ab ac bc h)
      (p k (by simp [away,bk,ak])) (q k (by simp [away,ck,bk])) (r k (by simp [away,ak,ck]))
  exact ⟨fun i hi => (f i hi).1, fun i hi => (f i hi).2⟩

private theorem complete (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : x S a b c = 1) {k : Label} (ak : a ≠ k) (bk : b ≠ k) (ck : c ≠ k)
    (u : x S a b k = 1) (v : x S b c k = 1) : S.IsStandard := by
  have e := link_one _ _ _ (phase_normSq S a b k ab ak bk) (phase_normSq S b c k bc bk ck)
    (phase_normSq S c a k ac.symm ck ak) (fan_prod S a b c k ak bk ck ab ac bc h) u
  exact standard_fan S a b c k ak bk ck ab ac bc h u v (e.symm.trans v)

/-- All three edges are tested on the same triangle. The proof does not
assume full spark or a group action. -/
theorem triangle_standard (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : x S a b c = 1) (p : allowed S a b) (q : allowed S b c) (r : allowed S c a) :
    S.IsStandard := by
  have h' := (x_cyclic S a b c).symm.trans h
  have h'' := (x_cyclic S b c a).symm.trans h'
  have e : (away a b).erase c = (away b c).erase a := by
    ext; simp only [away,mem_erase]; tauto
  have f : (away a b).erase c = (away c a).erase b := by
    ext; simp only [away,mem_erase]; tauto
  have size : ((away a b).erase c).card = 13 := by
    rw [card_erase_of_mem (by simp [away,ac.symm,bc.symm]),away_card _ _ ab]
  obtain ⟨k,hk,hits⟩ := common_one _ (x S a b) (x S b c) (x S c a) size
    (rows ab ac bc h p) (e.symm ▸ rows bc ab.symm ac.symm h' q)
    (f.symm ▸ rows ac.symm bc.symm ab h'' r)
    (fun i hi => p i (mem_of_mem_erase hi))
    (fun i hi => q i (mem_of_mem_erase (e ▸ hi)))
    (fun i hi => r i (mem_of_mem_erase (f ▸ hi)))
    (pairs ab ac bc h p q r)
    (e.symm ▸ pairs bc ab.symm ac.symm h' q r p)
    (f.symm ▸ pairs ac.symm bc.symm ab h'' r p q)
  obtain ⟨ck,bk,ak⟩ : k ≠ c ∧ k ≠ b ∧ k ≠ a := by simpa [away] using hk
  rcases hits with ⟨u,v⟩ | ⟨v,w⟩ | ⟨w,u⟩
  · exact complete ab ac bc h ak.symm bk.symm ck.symm u v
  · exact complete bc ab.symm ac.symm h' bk.symm ck.symm ak.symm v w
  · exact complete ac.symm bc.symm ab h'' ck.symm ak.symm bk.symm w u

end Sic4.Link
