import Sic4.AnchorRank
import Sic4.AnchorTransport

/-! The dephased edge table at the reference mark zero modulo 181.
The digits are checked against the sixteen four-coordinate vectors. -/
namespace Sic4.Anchor.Finite
open Link.WalshCheck

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def chart (i j : Label) : ℕ :=
  (0x1b1388832671515a5a51b319832da201a21b832d515a19b32671515a83881301044c1ba2ad51b3261d5a26b34cb113014cb1131bb3265a1db326ad514c04a2015126715a1b2d83a25119b35a13838801adb32651b11b134cb35a1d26a24c0401261d5ab34ca21b04adb32651134cb101b35a51191383881b26515a71a2832d01b351195a265a71511b83a22d8813830126adb3511db35a264c1b04a2b1134c015a2651715a1951b313881b832da283011db35a26b35126adb1134c1b04a24c014c4c8383a213a213042db1881b010101b1042d884c83834ca2a21313011b010113a2a21304882db14c834c8301011b010101010101010101010101010101011b
    >>> (8 * (i.val * 16 + j.val))) % 256

def raw (i j : Label) : ZMod 181 := 97 * mod181 (entry i j)

theorem entries : ∀ i j : Label, (chart i j : ZMod 181) =
    (if 0 = i then 1 else raw 0 i) * raw i j * (if 0 = j then 1 else raw j 0) := by
  decide +kernel

/-- Boundary powers with negative exponent use the reverse arc. -/
def directedCode (i j : Label) (m : ℤ) : ℕ :=
  (if 0 ≤ m then chart i j else chart j i) ^ m.natAbs % 181

def spokes (s : Spoke) (b c k : Label) : ℕ :=
  directedCode 0 k s.x * directedCode b k s.y * directedCode c k s.z % 181

def total (f : Label → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15

theorem total_cast (f : Label → ℕ) :
    (total f : ZMod 181) = ∑ i, (f i : ZMod 181) := by
  simp only [total, Nat.cast_add, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [add_assoc,add_zero]
  rfl

def inside (b c : Label) : Filling → ℕ
  | .empty => 1
  | .single u => total (spokes u b c)
  | .pair u v n => total fun i => spokes u b c i *
      total (fun j => spokes v b c j * (chart i j ^ n % 181))

def evaluate (d : Diagram) (p : Triple) : ℕ :=
  inside p.b p.c d.fill * directedCode p.b p.c d.power % 181

theorem mark : ∀ j, (orbitReps j).a = 0 := by decide +kernel

end Sic4.Anchor.Finite
