import Sic4.ReplayLinearDigits
import Mathlib.Tactic.Eval

/-! Cached packed graph rows. The kernel compares these literals with
the sparse source rows before using the linear identities. -/
namespace Sic4.Anchor.Replay.Linear
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 24000

def page7 : List (List (ℤ × ℕ)) := eval%
  ((List.range 32).map fun i => (List.range 32).map fun j =>
    let t := pack (bank (7168 + 32*i + j))
    (t.code, t.mass))

def page8 : List (List (ℤ × ℕ)) := eval%
  ((List.range 32).map fun i => (List.range 32).map fun j =>
    let t := pack (bank (8192 + 32*i + j))
    (t.code, t.mass))

def page9 : List (List (ℤ × ℕ)) := eval%
  ((List.range 32).map fun i => (List.range 32).map fun j =>
    let t := pack (bank (9216 + 32*i + j))
    (t.code, t.mass))

end Sic4.Anchor.Replay.Linear
