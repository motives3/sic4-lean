import Sic4.ReplayQueryHints
import Sic4.ReplayQueryData
import Sic4.AnchorErrorsSlots
import Sic4.AnchorQueryRows

/-! # Local check for a pair of rows

The signed multiplicities on the rim are net exponents. The spokes of
the two fillings are placed on separate auxiliary vertices. Only the
second filling reverses direction before the optional global reversal.
-/
namespace Sic4.Anchor.Replay.Queries
open Graph

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192

def width : Filling → ℕ
  | .empty => 0
  | .single _ => 1
  | .pair _ _ _ => 2

def image (p k : ℕ) := Fin.ofNat 7 ((p >>> (3*k)) % 8)

def tick (r : Bool) (x y : Fin 7) := if r then Slots.arc (y,x) else Slots.arc (x,y)

def signed (r : Bool) (x y : Fin 7) (m : ℤ) :=
  if m = 0 then 0 else
    m.natAbs * (if 0 ≤ m then tick r x y else tick r y x)

def spokeCost (p : ℕ) (r : Bool) (t : ℕ) (s : Spoke) :=
  signed r (image p 0) (image p t) s.x +
    signed r (image p 1) (image p t) s.y +
    signed r (image p 2) (image p t) s.z

def bodyCost (p : ℕ) (r : Bool) (t : ℕ) : Filling → ℕ
  | .empty => 0
  | .single s => spokeCost p r t s
  | .pair s u k => spokeCost p r t s + spokeCost p r (t+1) u +
      k * tick r (image p t) (image p (t+1))

def cost (p : ℕ) (r : Bool) (d e : Diagram) :=
  bodyCost p r 3 d.fill + bodyCost p (!r) (3+width d.fill) e.fill +
    (signed r (image p 0) (image p 1) (towardB d - towardB e) +
     signed r (image p 0) (image p 2) (towardC d - towardC e) +
     signed r (image p 1) (image p 2) (d.power - e.power))

def correct (b : Fin 12) (i j : Fin (Data.size b)) : Bool :=
  let q := Data.request b i j
  let d := Data.block b i
  let e := Data.block b j
  let w := hint b i j
  q < 11792 && (q == Data.request b j i) &&
    (width d.fill + width e.fill == aux q) &&
    (cost (select (aux q) (w >>> 1)) (w % 2 == 1) d e == cached q)

def before {m : ℕ} (i : Fin m) (j : Fin (i.val+1)) : Fin m := ⟨j.val, by omega⟩

def rowOK (b : Fin 12) (i : Fin (Data.size b)) : Prop :=
  ∀ j : Fin (i.val+1), correct b i (before i j) = true

instance (b i) : Decidable (rowOK b i) := by unfold rowOK; infer_instance

end Sic4.Anchor.Replay.Queries
