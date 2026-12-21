import Sic4.ReplayLinearCheck
import Sic4.ReplayLinearFinal
import Sic4.AnchorQueryRows

/-!
# Lifting the 539 parameters to 541 graph coordinates

The two repeated columns contribute the same coefficient to both graph
coordinates. The corresponding parameters are sums of graph values.
-/
namespace Sic4.Anchor.Replay.Linear
open Data
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def parameterSum (y : ℕ → ℝ) (i : Fin 539) : ℝ :=
  y i.val + (if i.val = 245 then y 539 else if i.val = 256 then y 540 else 0)

def targetTerm (k : ℕ) (a : ℤ) : Score :=
  if k < 539 then
    plus (atom k a) (if k = 245 then atom 539 a else if k = 256 then atom 540 a else zero)
  else zero

def targetTerms : ℕ → ℕ → Score
  | 0, _ => zero
  | n+1, z =>
    plus (targetTerm (z % 1024) ((((z >>> 10) % 2^39 : ℕ) : ℤ) - 2^38))
      (targetTerms n (z >>> 49))

def target (z : ℕ) : Score := targetTerms ((z >>> 14) % 256) (z >>> 22)

def desired (q : ℕ) : Score :=
  plus (times (Data.decode (rowNumber q)).den (pack (rawCode q)))
    (times (-1) (target (rowNumber q)))

def finalTest (q : ℕ) : Bool := verify 17937 (desired q) (finalCode q)

end Sic4.Anchor.Replay.Linear
