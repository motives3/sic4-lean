import Sic4.AnchorErrorsSlotPad

/-!
# Compact seven-slot records

The decoder accepts arbitrary unsigned input. The decoded graph keys,
actions and output lists must pass the ordinary slot checks. A forward
reference cannot be represented, even if an input integer is malformed.
-/

namespace Sic4.Anchor.Slots.Concrete
open Elim Graph

/-- Some dictionary graphs occur with additional isolated slots. The
factor of sixteen is transferred from the hole count to the sparse row. -/
def seed (D : ℕ → Stored) (g e : ℕ) (h : (D g).size ≤ 7) : Record :=
  ⟨key (pad h (D g).edges) (7-(D g).size-e),[(g,16^e)]⟩

theorem seed_good (D : ℕ → Stored) (g e : ℕ) (h : (D g).size ≤ 7)
    (bound : e ≤ 7-(D g).size) (S : SIC) :
    Good (moments D S) S (seed D g e h) := by
  apply from_key
  rw [delta_pad]
  simp only [seed,value,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Int.cast_pow,Int.cast_ofNat,moments]
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel bound]

/-- Low to high within each 40-bit term are 14 index bits and
26 coefficient bits. All reduction rows before alternation are nonnegative. -/
def terms : ℕ → ℕ → Sparse ℕ
  | 0, _ => []
  | n+1, w => (w % 16384, ((w >>> 14) % 67108864 : ℕ)) :: terms n (w >>> 40)

/-- The first 400 bits store the graph key. The next 248 store the
sparse output with an eight-bit term count. -/
def node (w : ℕ) : Record :=
  ⟨⟨w % (1 <<< 392), (w >>> 392) % 32, (w >>> 397) % 8⟩,
    terms ((w >>> 400) % 256) (w >>> 408)⟩

variable {s n : ℕ} [NeZero s]

/-- Even codes name earlier steps. Odd codes name sources. -/
def link (i : Fin n) (j : ℕ) : Fin s ⊕ Fin i.val :=
  if h : j % 2 = 0 ∧ j / 2 < i.val then .inr ⟨j/2,h.2⟩
  else .inl (Fin.ofNat s (j/2))

/-- The instruction occupies the last 248 bits. The two references
have 25 bits each. A graph fragment can contain up to 24 edges. -/
def operation (i : Fin n) (w : ℕ) : Op (Fin s ⊕ Fin i.val) :=
  let z := w >>> 648
  let a := fun k : ℕ => Fin.ofNat 7 ((z >>> (3 + 3*k)) % 8)
  let u := link i ((z >>> 18) % 33554432)
  let v := link i ((z >>> 43) % 33554432)
  let f : Segment := ⟨z >>> 73, (z >>> 68) % 32⟩
  match z % 8 with
  | 0 => .short
  | 1 => .loop (a 0) u
  | 2 => .one (a 0) (a 1) (a 2) u
  | 3 => .two (a 0) (a 1) (a 2) (a 3) (a 4) u v
  | 4 => .pair (a 0) (a 1) f u v
  | _ => .reuse f ((z >>> 3) % 8192) (((z >>> 16) % 2) == 1) u

def program (words : Fin n → ℕ) : Plan (Fin s) n where
  nodes i := node (words i)
  actions i := operation i (words i)

theorem sound {D : ℕ → Stored} {seeds : Fin s → Record} {bits : ℕ}
    (words : Fin n → ℕ) (checked : (program words).valid bits seeds)
    (base : ∀ i, ∀ S : SIC, Good (moments D S) S (seeds i))
    (i : Fin n) (S : SIC) : Good (moments D S) S (node (words i)) :=
  (program words).sound (fun j => base j S) checked i

end Sic4.Anchor.Slots.Concrete
