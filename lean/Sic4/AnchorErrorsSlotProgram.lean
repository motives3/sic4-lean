import Sic4.AnchorErrorsSlotUpdates
import Sic4.AnchorErrorsOrder

/-!
# A reflected straight-line checker

All keys, indices, sparse coefficients and instructions are data. A
transition reads at most two earlier records. For contractions and
digons the only supplied arcs are those touching the eliminated slot.
Reorientation is optional and has a separate instruction.
-/

namespace Sic4.Anchor.Slots
open Graph Elim

def key (E : Edges) (holes : ℕ) : Key := ⟨code E,E.length,holes⟩

theorem at_key {x : ℕ → ℝ} {S : SIC} {E : Edges} {holes : ℕ} {r : Sparse ℕ}
    (h : Computes x S (key E holes) r) (le : E.length ≤ 24) (bal : Balanced E) :
    delta S E = 16^holes * value x r :=
  h E rfl rfl le bal

theorem from_key {x : ℕ → ℝ} {S : SIC} {E : Edges} {holes : ℕ} {r : Sparse ℕ}
    (h : delta S E = 16^holes * value x r) :
    Computes x S (key E holes) r := by
  intro F hc hs le _
  have bound : E.length ≤ 24 := (show F.length = E.length from hs) ▸ le
  exact (delta_perm S (perm_of_code le bound hc)).trans h

private theorem reverse_bal {E : Edges} (h : Balanced E) : Balanced (E.map Prod.swap) := by
  unfold Balanced at h ⊢
  simp only [List.map_map]
  exact h.symm

theorem reuse {x : ℕ → ℝ} {S : SIC} {q : Key} {u : Record}
    (E : Edges) (f : Equiv.Perm V) (rev : Bool)
    (h : Good x S u) (k : q = key E q.holes)
    (l : u.key = key (act f rev E) q.holes) : Computes x S q u.row := by
  intro F hc hs le bal
  have he := congrArg Key.size k
  change q.size = E.length at he
  have bound : E.length ≤ 24 := by omega
  have p := perm_of_code le bound (hc.trans (congrArg Key.word k))
  have b := bal.perm p
  have r : Balanced (act f rev E) := by
    apply Balanced.map
    split
    · exact reverse_bal b
    · exact b
  have w : (act f rev E).length ≤ 24 := by
    unfold act
    split <;> simpa
  unfold Good at h
  rw [l] at h
  have t := at_key h w r
  unfold act at t
  rw [delta_relabel] at t
  rw [delta_perm S p]
  split at t
  · rwa [delta_reverse] at t
  · exact t

/-- Arcs for the two instructions with variable-length incidences.
A pair occupies six bits in the external code. -/
structure Segment where
  word : ℕ
  length : ℕ

def Segment.edges (s : Segment) : Edges := arcs 7 s.word s.length

inductive Op (δ : Type*) where
  | short
  | loop (a : V) (u : δ)
  | one (z a b : V) (u : δ)
  | two (z a b c d : V) (u v : δ)
  | pair (z i : V) (contacts : Segment) (u v : δ)
  | reuse (source : Segment) (perm : ℕ) (rev : Bool) (u : δ)

variable {δ : Type*}

def allowed (q : Key) (read : δ → Record) : Op δ → Bool
  | .short => decide (q.size < 9)
  | .loop a u => has q.word [(a,a)] &&
      decide ((read u).key = replaceFront q [(a,a)] [] 0)
  | .one z a b u =>
      decide (a ≠ z ∧ b ≠ z) && detached q [(a,z),(z,b)] z &&
      decide ((read u).key = replaceFront q [(a,z),(z,b)] [(a,b)] 1)
  | .two z a b c d u v =>
      let P := [(a,z),(z,b),(c,z),(z,d)]
      decide (a ≠ z ∧ b ≠ z ∧ c ≠ z ∧ d ≠ z) && detached q P z &&
      decide ((read u).key = replaceFront q P [(a,b),(c,d)] 1) &&
      decide ((read v).key = replaceFront q P [(a,d),(c,b)] 1)
  | .pair z i s u v =>
      let P := (z,i)::(i,z)::s.edges
      decide (i ≠ z) && detached q P z &&
      decide ((read u).key = replaceFront q P s.edges 0) &&
      decide ((read v).key = replaceFront q P (moved z i s.edges) 1)
  | .reuse s perm rev u =>
      decide (q = key s.edges q.holes ∧
        (read u).key = key (act (movement 7 perm) rev s.edges) q.holes)

def answer (q : Key) (read : δ → Record) : Op δ → Sparse ℕ
  | .short => []
  | .loop _ u => scale (loopFactor q) (read u).row
  | .one _ _ _ u => scale (oneFactor q) (read u).row
  | .two _ _ _ _ _ u v => forkRow (read u).row (read v).row
  | .pair _ _ _ u v => pairedRow (read u).row (read v).row
  | .reuse _ _ _ u => (read u).row

theorem allowed_sound {x : ℕ → ℝ} {S : SIC} {q : Key} {read : δ → Record}
    (prior : ∀ i, Good x S (read i)) (op : Op δ) (ok : allowed q read op = true) :
    Computes x S q (answer q read op) := by
  cases op with
  | short => exact small (of_decide_eq_true ok)
  | loop a u =>
    obtain ⟨p,h⟩ := Bool.and_eq_true_iff.mp ok
    exact loop a (prior u) p (of_decide_eq_true h)
  | one z a b u =>
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨ha,hb⟩,p⟩,h⟩ := ok
    exact one z a b ha hb (prior u) p h
  | two z a b c d u v =>
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨ha,hb,hc,hd⟩,p⟩,h⟩,k⟩ := ok
    exact two z a b c d ha hb hc hd (prior u) (prior v) p h k
  | pair z i s u v =>
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hi,p⟩,h⟩,k⟩ := ok
    exact pair z i s.edges hi (prior u) (prior v) p h k
  | reuse s perm rev u =>
    obtain ⟨k,l⟩ := of_decide_eq_true ok
    exact reuse s.edges (movement 7 perm) rev (prior u) k l

def verify (bits : ℕ) (node : Record) (read : δ → Record) (op : Op δ) : Bool :=
  allowed node.key read op &&
  Radix.matchesRow bits (Radix.quick bits (answer node.key read op)) (Radix.quick bits node.row)

theorem verify_sound {x : ℕ → ℝ} {S : SIC} {bits : ℕ} {node : Record} {read : δ → Record}
    (prior : ∀ i, Good x S (read i)) (op : Op δ) (ok : verify bits node read op = true) :
    Good x S node := by
  obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp ok
  exact collect (allowed_sound prior op h)
    (Radix.matchesRow_sound bits (Radix.quick_eq _ _) (Radix.quick_eq _ _) k)

/-- Every instruction refers to the source records or a strictly earlier
instruction. The graph representation is fixed throughout. -/
structure Plan (δ : Type*) (n : ℕ) where
  nodes : Fin n → Record
  actions : ∀ i : Fin n, Op (δ ⊕ Fin i.val)

variable {n : ℕ}

def Plan.read (p : Plan δ n) (source : δ → Record) (i : Fin n) : δ ⊕ Fin i.val → Record :=
  Sum.elim source (fun j => p.nodes ⟨j.val,j.isLt.trans i.isLt⟩)

def Plan.valid (p : Plan δ n) (bits : ℕ) (source : δ → Record) : Prop :=
  ∀ i, verify bits (p.nodes i) (p.read source i) (p.actions i) = true

instance (p : Plan δ n) (bits : ℕ) (source : δ → Record) : Decidable (p.valid bits source) := by
  unfold Plan.valid
  infer_instance

theorem Plan.sound {x : ℕ → ℝ} {S : SIC} (p : Plan δ n)
    {bits : ℕ} {source : δ → Record} (src : ∀ i, Good x S (source i))
    (ok : p.valid bits source) : ∀ i, Good x S (p.nodes i) := by
  rintro ⟨i,hi⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    apply verify_sound _ _ (ok ⟨i,hi⟩)
    rintro (a|j)
    · exact src a
    · exact ih j.val j.isLt (j.isLt.trans hi)

end Sic4.Anchor.Slots
