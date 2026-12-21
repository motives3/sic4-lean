import Sic4.ReplayGraph

/-!
# Concatenating independently checked intervals of a graph trace

The interval (first, first+count] is one-based. Splitting it does not
discard child references to earlier intervals.
-/
namespace Sic4.Anchor.Replay.GraphTrace

def batch (T : Tape) (first : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => batch T first m && check T (first + m + 1)

def Range (T : Tape) (first count : ℕ) : Prop :=
  ∀ j, first < j → j ≤ first + count → check T j = true

variable {T : Tape} {first count m n : ℕ}

theorem verified (h : batch T first count = true) : Range T first count := by
  induction count with
  | zero =>
    intro j lt le
    omega
  | succ k ih =>
    rw [batch,Bool.and_eq_true_iff] at h
    intro j lt le
    rcases eq_or_lt_of_le le with e|e
    · subst j
      exact h.2
    · exact ih h.1 j lt (by omega)

theorem Range.append (a : Range T first m) (b : Range T (first + m) n) :
    Range T first (m + n) := by
  intro j lo hi
  rcases le_or_gt j (first + m) with h|h
  · exact a j lo h
  · exact b j h (by omega)

theorem Range.ready (h : Range T 0 n) : Ready T n := by
  intro j lo hi
  exact h j lo (by omega)

theorem Ready.append (a : Ready T m) (b : Range T m n) : Ready T (m + n) := by
  intro j lo hi
  rcases le_or_gt j m with h|h
  · exact a j lo h
  · exact b j h hi

theorem Range.trim {small : ℕ} (a : Range T first count) (h : small ≤ count) :
    Range T first small := by
  intro j lo hi
  exact a j lo (by omega)

end Sic4.Anchor.Replay.GraphTrace
