import Sic4.AnchorErrorsSlotProgram

/-!
# Conversion between finite graphs and seven fixed slots

A dictionary entry uses its vertex labels in increasing order. Any
other type of at most seven vertices may be identified with these
positions using an explicit equivalence.
-/

namespace Sic4.Anchor.Slots
open Graph Elim

variable {n : ℕ}

def pad (h : n ≤ 7) (E : Arcs (Fin n)) : Edges :=
  E.map (Prod.map (Fin.castLE h) (Fin.castLE h))

private theorem add_last (S : SIC) (E : Arcs (Fin n)) :
    delta S (E.map (Prod.map Fin.castSucc Fin.castSucc)) = 16 * delta S E := by
  rw [← delta_relabel S (finSuccEquiv' (Fin.last n))]
  have eq : (E.map (Prod.map Fin.castSucc Fin.castSucc)).map
      (Prod.map (finSuccEquiv' (Fin.last n)) (finSuccEquiv' (Fin.last n))) = retain E := by
    rw [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    cases p
    simp
  rw [eq,delta_isolate]

theorem delta_pad (S : SIC) (h : n ≤ 7) (E : Arcs (Fin n)) :
    delta S (pad h E) = 16^(7-n) * delta S E := by
  induction h using Nat.decreasingInduction with
  | self =>
    have eq : pad (Nat.le_refl 7) E = E := by
      unfold pad
      change List.map id E = E
      rw [List.map_id]
    rw [eq,Nat.sub_self,pow_zero,one_mul]
  | @of_succ m le ih =>
    have eq : pad (Nat.le_of_succ_le le) E =
        pad le (E.map (Prod.map Fin.castSucc Fin.castSucc)) := by
      unfold pad
      rw [List.map_map]
      rfl
    rw [eq,ih,add_last,← mul_assoc,← pow_succ,show 7-(m+1)+1 = 7-m by omega]

/-- Initial value for any graph in the dictionary. -/
def source (D : ℕ → Stored) (i : ℕ) (h : (D i).size ≤ 7) : Record :=
  ⟨key (pad h (D i).edges) (7-(D i).size),[(i,1)]⟩

theorem source_good (D : ℕ → Stored) (i : ℕ) (h : (D i).size ≤ 7) (S : SIC) :
    Good (moments D S) S (source D i h) := by
  apply from_key
  simpa [value,moments,source] using delta_pad S h (D i).edges

variable {U : Type} [Fintype U]

def target (f : U ≃ Fin n) (h : n ≤ 7) (E : Arcs U) : Key :=
  key (pad h (E.map (Prod.map f f))) (7-n)

theorem read_target {x : ℕ → ℝ} {S : SIC} {u : Record}
    (good : Good x S u) (f : U ≃ Fin n) (h : n ≤ 7) (E : Arcs U)
    (link : u.key = target f h E) (len : E.length ≤ 24) (bal : Balanced E) :
    delta S E = value x u.row := by
  unfold Good at good
  rw [link,target] at good
  have t := at_key good (by simpa [pad] using len) ((bal.map f).map (Fin.castLE h))
  rw [delta_pad,delta_relabel] at t
  exact mul_left_cancel₀ (by positivity : (16 : ℝ)^(7-n) ≠ 0) t

theorem read_fin {x : ℕ → ℝ} {S : SIC} {u : Record}
    (good : Good x S u) (h : n ≤ 7) (E : Arcs (Fin n))
    (link : u.key = key (pad h E) (7-n)) (len : E.length ≤ 24) (bal : Balanced E) :
    delta S E = value x u.row := by
  unfold Good at good
  rw [link] at good
  have t := at_key good (by simpa [pad] using len) (bal.map (Fin.castLE h))
  rw [delta_pad] at t
  exact mul_left_cancel₀ (by positivity : (16 : ℝ)^(7-n) ≠ 0) t

end Sic4.Anchor.Slots
