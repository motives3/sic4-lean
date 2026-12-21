import Sic4.AnchorCode
import Sic4.AnchorNorm

/-! Exact equality from a residue and the coefficient bound. -/
namespace Sic4.Anchor.Wide
open Link.WalshCheck Weight

set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1200

def test (a : C) (k : ℕ) : Prop :=
  wC a ≤ 2^85 ∧ red a = (k : Z)

instance (a : C) (k : ℕ) : Decidable (test a k) := by unfold test; infer_instance

theorem Code.exact {z : ℂ} {k : ℕ} (h : Code z k (2^85)) {a : C}
    (chk : test a k) : evalC a = z := by
  obtain ⟨v,hv,hr,hw⟩ := h
  have neg : wC (-v) = wC v := by simp [wC,wR,wQ]
  have bound : wC (a + -v) ≤ 2^90 :=
    (addC_le a (-v)).trans ((add_le_add chk.1 (neg.trans_le hw)).trans (by decide +kernel))
  have small : smallC (a + -v) := by
    obtain ⟨e,f,g,l,i,j,m,n⟩ := coeffC (a + -v)
    exact ⟨⟨⟨e.trans bound,f.trans bound⟩,⟨g.trans bound,l.trans bound⟩⟩,
      ⟨⟨i.trans bound,j.trans bound⟩,⟨m.trans bound,n.trans bound⟩⟩⟩
  have eq : a + -v = 0 := small_injective big red redInt red_mul small (by
    rw [red_add,red_neg,hr,chk.2,add_neg_cancel])
  rw [← sub_eq_add_neg,sub_eq_zero] at eq
  rw [eq,hv]

end Sic4.Anchor.Wide
