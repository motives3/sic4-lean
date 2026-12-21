import Sic4.ReplayGraphKeys
import Sic4.ReplayGraphStage2

/-! Separate checks of the local arithmetic and the graph transitions. -/
namespace Sic4.Anchor.Replay.GraphTrace
open Elim Slots

set_option maxHeartbeats 45000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800
set_option Elab.async false

def frame (T : Tape) (i : ℕ) : Bool :=
  let w := T.nodes i
  legal i w && allowed (directEntry T w).key (cachedRead T i w) (action w)

def integerRow (T : Tape) (i : ℕ) : Bool :=
  let w := T.nodes i
  let data := directEntry T w
  Radix.matchesRow 32 (Radix.quick 32 (answer data.key (cachedRead T i w) (action w)))
    (Radix.quick 32 data.row)

def sequence (pred : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => sequence pred start n && pred (start+n+1)

theorem sequence_ok {pred : ℕ → Bool} {start n : ℕ} (h : sequence pred start n = true) :
    ∀ j, start < j → j ≤ start+n → pred j = true := by
  induction n with
  | zero => intro j lo hi; omega
  | succ k ih =>
    rw [sequence,Bool.and_eq_true_iff] at h
    intro j lo hi
    by_cases e : j = start+k+1
    · exact e.symm ▸ h.2
    exact ih h.1 j lo (by omega)

theorem parts {T : Tape} {start n : ℕ} (h : sequence (frame T) start n = true)
    (r : sequence (integerRow T) start n = true) : Range T start n := by
  intro j lo hi
  rw [← cachedCheck_eq,cachedCheck]
  obtain ⟨le,k⟩ := Bool.and_eq_true_iff.mp (sequence_ok h j lo hi)
  exact Bool.and_eq_true_iff.mpr ⟨le,Bool.and_eq_true_iff.mpr ⟨k,sequence_ok r j lo hi⟩⟩

#time theorem frames1088 : sequence (frame fixed) 1088 256 = true := by decide +kernel
#time theorem rows1088 : sequence (integerRow fixed) 1088 256 = true := by decide +kernel

theorem ready1344 : Ready fixed 1344 := ready1088.append (parts frames1088 rows1088)

end Sic4.Anchor.Replay.GraphTrace
