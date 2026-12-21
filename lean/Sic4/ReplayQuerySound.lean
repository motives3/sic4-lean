import Sic4.ReplayQueryCost
import Sic4.AnchorErrorsSlotLedger

/-! # Soundness of the lower-triangle tests

No mathematical hypothesis is placed on the second SIC in these
checks, and the lookup index of the reflected entry is checked as well.
-/
namespace Sic4.Anchor.Replay.Queries

open Graph

set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {b : Fin 12}

private theorem lower (S : SIC) (i j : Fin (Data.size b)) (h : correct b i j = true) :
    Data.request b i j < 11792 ∧ Data.request b i j = Data.request b j i ∧
    (realGram (Data.tables S b) - realGram (Data.tables standard b)) i j =
      value S (canonical (Data.request b i j)) := by
  simp only [correct, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨lt,sym⟩,sz⟩,eq⟩ := h
  let q : Fin 11792 := ⟨Data.request b i j,lt⟩
  let w := hint b i j
  obtain ⟨f,g,ag⟩ := assignment (Data.block b i).fill (Data.block b j).fill
    (aux q.val) (w >>> 1) (canonical_size q) sz
  refine ⟨lt,sym,(Data.identity S b i j).trans ?_⟩
  apply value_eq S q (w%2 == 1) (Data.query b i j) f g (Slots.query_size b i j)
  rw [← ag, Data.query, cost_ok]
  exact eq

private theorem symmetric (S : SIC) (i j : Fin (Data.size b)) :
    realGram (Data.tables S b) i j = realGram (Data.tables S b) j i := by
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem row_sound (S : SIC) (i j : Fin (Data.size b)) (ok : ∀ i, rowOK b i) :
    Data.request b i j < 11792 ∧
    (realGram (Data.tables S b) - realGram (Data.tables standard b)) i j =
      value S (canonical (Data.request b i j)) := by
  rcases le_total j i with h|h
  · have t := lower (b := b) S i j (ok i ⟨j.val,Nat.lt_succ_of_le h⟩)
    exact ⟨t.1,t.2.2⟩
  obtain ⟨lt,e,a⟩ := lower (b := b) S j i (ok j ⟨i.val,Nat.lt_succ_of_le h⟩)
  rw [← e]
  refine ⟨lt,?_⟩
  simp only [Pi.sub_apply] at a ⊢
  rw [symmetric S i j,symmetric standard i j,a]

end Sic4.Anchor.Replay.Queries
