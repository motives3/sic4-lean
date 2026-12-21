import Sic4.AnchorPivotData

/-! The coordinates in the short diagonal certificate are concatenated
in block order, without reordering the kernel columns within a block. -/
namespace Sic4.Anchor.Diag
open Pivots

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

abbrev Point := Σ b : Fin 12, Fin (extra b)

def offset : Fin 12 → ℕ := ![0,172,324,430,516,567,581,610,619,620,630,633]

theorem intervals : ∀ b : Fin 12, offset b + extra b ≤ 637 ∧
    ∀ c : Fin 12, b < c → offset b + extra b ≤ offset c := by decide +kernel

def number (p : Point) : Fin 637 :=
  ⟨offset p.1 + p.2.val, (Nat.add_lt_add_left p.2.isLt _).trans_le (intervals p.1).1⟩

theorem ordered (i j : Point) (h : i.1 < j.1) : number i < number j := by
  show offset i.1 + i.2.val < offset j.1 + j.2.val
  exact ((Nat.add_lt_add_left i.2.isLt _).trans_le ((intervals i.1).2 j.1 h)).trans_le
    (Nat.le_add_right _ _)

theorem one_to_one : Function.Injective number := by
  rintro ⟨b,i⟩ ⟨c,j⟩ eq
  have e : b = c := by
    rcases lt_trichotomy b c with l|u|r
    · exact False.elim ((ordered ⟨b,i⟩ ⟨c,j⟩ l).ne eq)
    · exact u
    · exact False.elim ((ordered ⟨c,j⟩ ⟨b,i⟩ r).ne eq.symm)
  subst c
  have d : offset b + i.val = offset b + j.val := congrArg Fin.val eq
  have : i = j := Fin.ext (Nat.add_left_cancel d)
  subst j
  rfl

noncomputable def index : Point ≃ Fin 637 :=
  Equiv.ofBijective number ((Fintype.bijective_iff_injective_and_card number).mpr
    ⟨one_to_one,total_size.trans (Fintype.card_fin _).symm⟩)

end Sic4.Anchor.Diag
