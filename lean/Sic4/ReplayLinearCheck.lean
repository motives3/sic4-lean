import Sic4.ReplayLinearCache0
import Sic4.ReplayLinearCache1
import Sic4.ReplayLinearCache2
import Sic4.ReplayLinearCache3
import Sic4.ReplayLinearCache4
import Sic4.ReplayLinearCache5
import Sic4.ReplayLinearCache6
import Sic4.ReplayLinearUses

/-! # Exact checks of the triangular elimination record -/

namespace Sic4.Anchor.Replay.Linear
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def cached (k : ℕ) : Score :=
  let p := ([page0, page1, page2, page3, page4, page5, page6, page7, page8, page9, page10, page11, page12, page13, page14, page15, page16, page17] :
    List (List (List (ℤ × ℕ)))).getD (k / 1024) []
  let q := (p.getD (k / 32 % 32) []).getD (k % 32) (0,0)
  ⟨q.1,q.2⟩

/-- Only references to earlier rows contribute to a recipe. -/
def prior (n k : ℕ) : Score := if k < n then cached k else zero

def combination (t : ℕ) : ℕ → ℕ → Score
  | 0, _ => zero
  | n+1, z =>
    plus (times (signed (z >>> 15)) (prior t (z % 32768)))
      (combination t n (z >>> 58))

def factor (z : ℕ) : ℤ := ((max 1 (z % 2^24) : ℕ) : ℤ)

def verify (n : ℕ) (s : Score) (z : ℕ) : Bool :=
  clean (plus (times (factor z) s) (combination n ((z >>> 24) % 2048) (z >>> 35)))

def test (i : ℕ) : Bool :=
  decide (cached i = pack (bank i)) &&
    (if i < 8194 then true else verify i (cached i) (useCode (i - 8194)))

def run (P : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => run P start n && P (start+n)

def Span (P : ℕ → Bool) (lo hi : ℕ) : Prop := run P lo (hi-lo) = true

instance (P : ℕ → Bool) (lo hi : ℕ) : Decidable (Span P lo hi) := by
  unfold Span
  infer_instance

end Sic4.Anchor.Replay.Linear
