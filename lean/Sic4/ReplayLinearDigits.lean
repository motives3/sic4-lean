import Sic4.ReplayLinearRows
import Sic4.ReplayLinearGoals

/-!
# A signed Kronecker encoding of graph rows

The local graph numbers in a row are increasing. Packing from the
right uses only the successive gaps between positions. For a sum of
rows the absolute mass bounds every signed coefficient independently.
-/

namespace Sic4.Anchor.Replay.Linear
open Elim Finset
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

structure Score where
  code : ℤ
  mass : ℕ
  deriving DecidableEq

def zero : Score := ⟨0, 0⟩
def atom (k : ℕ) (v : ℤ) : Score := ⟨v <<< (62*k), v.natAbs⟩
def plus (a b : Score) : Score := ⟨a.code+b.code, a.mass+b.mass⟩
def times (v : ℤ) (a : Score) : Score := ⟨v*a.code, v.natAbs*a.mass⟩

def packTerms : ℕ → ℕ → Score
  | 0, _ => zero
  | n+1, z =>
    let s := packTerms n (z >>> 56)
    let v := signed (z >>> 13)
    ⟨(v + s.code) <<< (62*(z % 8192)), v.natAbs + s.mass⟩

def pack (z : ℕ) : Score := packTerms (z % 2048) (z >>> 11)

def bank (k : ℕ) : ℕ := if k < 8194 then startCode k else goalCode (k-8194)

def clean (s : Score) : Bool := s.code == 0 && s.mass < 2^62

end Sic4.Anchor.Replay.Linear
