import Sic4.AnchorRawCode
import Sic4.AnchorUpper
import Sic4.AnchorLift

/-! Compare packed integral table entries in natural-number arithmetic.
Each of the eight 40-bit digits carries the same bias. The comparison
adds its residue back to the computed value. -/
namespace Sic4.Anchor.Wide
open Correction Weight Link.WalshCheck

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false

def slot (z : ℕ) (j : Fin 70) (k : ℕ) : ℕ :=
  ((z >>> (320*j.val)) >>> (40*k)) % 1099511627776

def biased (z : ℕ) (j : Fin 70) : ℕ :=
  let v := slot z j
  ((v 0 + v 1 * q) + (v 2 + v 3 * q) * t) +
    ((v 4 + v 5 * q) + (v 6 + v 7 * q) * t) * u

def offset : ℕ := 549755813888 * (1+q) * (1+t) * (1+u)

def fast (z : ℕ) (j : Fin 70) (a : ℕ) : Prop :=
  biased z j % modulus = (offset + a) % modulus

instance (z : ℕ) (j : Fin 70) (a : ℕ) : Decidable (fast z j a) := by
  unfold fast
  infer_instance

private theorem slot_bound (z : ℕ) (j : Fin 70) (k : ℕ) :
    |(slot z j k : ℤ) - 549755813888| ≤ 549755813888 := by
  have h : slot z j k < 1099511627776 := Nat.mod_lt _ (by decide)
  rw [abs_le]
  omega

theorem decoded_bound (z : ℕ) (j : Fin 70) : wC (decodeRow z j) ≤ 2^85 := by
  let v := fun k => |(slot z j k : ℤ) - 549755813888|
  change v 0 + 3*v 1 + 3*(v 2 + 3*v 3) + (v 4 + 3*v 5 + 3*(v 6+3*v 7)) ≤ _
  have h : ∀ i, v i ≤ 549755813888 := slot_bound z j
  linarith only [h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7]

private theorem biased_red (z : ℕ) (j : Fin 70) :
    (biased z j : Z) = offset + red (decodeRow z j) := by
  let v := fun k => (slot z j k : ℤ) - 549755813888
  change _ = _ + red (((v 0,v 1),(v 2,v 3)),((v 4,v 5),(v 6,v 7)))
  simp only [red,redR,redQ,biased,offset,v]
  push_cast
  ring

theorem fast.test {z a : ℕ} {j : Fin 70} (h : fast z j a) : test (decodeRow z j) a := by
  have e := congrArg (fun x : ℕ => (x : Z)) h
  change (↑(biased z j % modulus) : Z) = ↑((offset+a)%modulus) at e
  rw [ZMod.natCast_mod, ZMod.natCast_mod, biased_red, Nat.cast_add] at e
  exact ⟨decoded_bound _ _,add_left_cancel e⟩

end Sic4.Anchor.Wide
