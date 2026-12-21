import Sic4.ReplayGraph

/-! A pointer outside the certified portion returns the empty graph.
Every subsequent use must check equality of the entire graph key. -/
namespace Sic4.Anchor.Replay.Roots
open Slots GraphTrace Elim

def get (T : GraphTrace.Tape) (ptr : ℕ) : Slots.Record :=
  if 0 < address ptr ∧ address ptr ≤ 1090840 then output T ptr else empty

theorem get_good {T : GraphTrace.Tape} (h : Ready T 1090840) (S : SIC) (ptr : ℕ) :
    Good (moments T.dict S) S (get T ptr) := by
  dsimp only [get]
  split
  · rename_i ok
    exact h.good S ptr ok.1 ok.2
  exact small (by decide)

end Sic4.Anchor.Replay.Roots
