import Sic4.ReplayLinearCheck

/-! # Joining verified ranges of a row checker -/
namespace Sic4.Anchor.Replay.Linear
set_option Elab.async false

def Holds (P : ℕ → Bool) (lo hi : ℕ) : Prop := ∀ k, lo ≤ k → k < hi → P k = true

variable {P : ℕ → Bool} {a b c : ℕ}

theorem Holds.concat (l : Holds P a b) (r : Holds P b c) : Holds P a c := by
  intro k hk hk'
  rcases lt_or_ge k b with h | h
  · exact l k hk h
  · exact r k h hk'

private theorem of_run (n : ℕ) (h : run P a n = true) : Holds P a (a+n) := by
  induction n with
  | zero => intro k hk h'; omega
  | succ n ih =>
    rw [run, Bool.and_eq_true_iff] at h
    intro k hk h'
    rcases lt_or_eq_of_le (show k ≤ a+n by omega) with ht|ht
    · exact ih h.1 k hk ht
    · exact ht.symm ▸ h.2

theorem Span.holds (h : Span P a b) : Holds P a b := by
  intro k hk hk'
  exact of_run (P:=P) (a:=a) (b-a) h k hk (by omega)

end Sic4.Anchor.Replay.Linear
