import Sic4.ReplayQueryWords

/-! # Three anchors and at most four auxiliary vertices

The vertices of each circuit occur once as sources and once as
targets. Isolated vertices still belong to the assignment type.
-/
namespace Sic4.Anchor.Replay.Queries

open Graph

set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def aux (q : ℕ) := min (word q % 8) 4
def degree (q : ℕ) := min ((word q >>> 3) % 32) 24
def circuit₂ (q : ℕ) := min ((word q >>> 8) % 32) (degree q)
def cached (q : ℕ) := word q >>> 80

abbrev Vert (n : ℕ) := Fin 3 ⊕ Fin n

def vertex (n z : ℕ) : Vert n :=
  if h : z % 8 < 3 then .inl ⟨z % 8,h⟩
  else if g : z % 8 - 3 < n then .inr ⟨z % 8 - 3,g⟩
  else .inl 0

def close (n : ℕ) (u : Vert n) : Vert n → ℕ → ℕ → Arcs (Vert n)
  | v, 0, _ => [(v,u)]
  | v, k+1, z => (v,vertex n z)::close n u (vertex n z) k (z >>> 3)

def circuit (n : ℕ) : ℕ → ℕ → Arcs (Vert n)
  | 0, _ => []
  | k+1, z => close n (vertex n z) (vertex n z) k (z >>> 3)

def canonical (q : ℕ) : Arcs (Vert (aux q)) :=
  let m := degree q - circuit₂ q
  circuit (aux q) m (word q >>> 13) ++
    circuit (aux q) (circuit₂ q) (word q >>> (13 + 3*m))

private theorem path (n : ℕ) (u v : Vert n) (k z : ℕ) :
    (close n u v k z).map Prod.fst ++ [u] =
    v :: (close n u v k z).map Prod.snd := by
  induction k generalizing v z with
  | zero => rfl
  | succ k ih =>
    simp only [close, List.map_cons, List.cons_append, ih]

theorem circuit_bal (n k z : ℕ) : Balanced (circuit n k z) := by
  cases k with
  | zero => exact List.Perm.refl _
  | succ k =>
    rw [circuit, Balanced]
    have h := path n (vertex n z) (vertex n z) k (z >>> 3)
    exact List.Perm.cons_inv (List.perm_append_comm.trans (List.Perm.of_eq h))

theorem circuit_len (n k z : ℕ) : (circuit n k z).length = k := by
  have h (u v : Vert n) (m p : ℕ) : (close n u v m p).length = m+1 := by
    induction m generalizing v p with
    | zero => rfl
    | succ k ih => rw [close, List.length_cons, ih]
  cases k with
  | zero => rfl
  | succ k => rw [circuit,h]

theorem canonical_length (q : ℕ) : (canonical q).length = degree q := by
  simp only [canonical,List.length_append,circuit_len]
  exact Nat.sub_add_cancel (min_le_right _ _)

theorem canonical_len (q : Fin 11792) : (canonical q.val).length ≤ 24 := by
  rw [canonical_length]
  exact min_le_right _ _

theorem canonical_bal (q : Fin 11792) : Balanced (canonical q.val) := by
  simp only [canonical,Balanced,List.map_append]
  exact (circuit_bal _ _ _).append (circuit_bal _ _ _)

theorem canonical_size (q : Fin 11792) : 3 + aux q.val ≤ 7 :=
  Nat.add_le_add_left (min_le_right _ _) 3

end Sic4.Anchor.Replay.Queries
