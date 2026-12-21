import Sic4.AnchorErrorsSlotPad

/-!
# Determinant and query outputs of a fixed-slot program

Each hit identifies a specific record and supplies the numbering of the
graph vertices in that record. Its value follows from the program
invariant and the factor for unused slots.
-/

namespace Sic4.Anchor.Slots
open Graph Elim

structure Run (dict : ℕ → Stored) where
  inputs : ℕ
  steps : ℕ
  bits : ℕ
  ids : Fin inputs → ℕ
  fits : ∀ i, (dict (ids i)).size ≤ 7
  plan : Plan (Fin inputs) steps
  checked : plan.valid bits (fun i => source dict (ids i) (fits i))

variable {dict : ℕ → Stored}

abbrev Run.Index (p : Run dict) := Fin p.inputs ⊕ Fin p.steps

def Run.output (p : Run dict) : p.Index → Record :=
  Sum.elim (fun i => source dict (p.ids i) (p.fits i)) p.plan.nodes

theorem Run.good (p : Run dict) (S : SIC) :
    ∀ i, Good (moments dict S) S (p.output i) := by
  have input (i : Fin p.inputs) := source_good dict (p.ids i) (p.fits i) S
  rintro (a|j)
  · exact input a
  · exact p.plan.sound input p.checked j

variable {ι : Type*} {U : Type} {output : ι → Record}

structure Hit (output : ι → Record) (E : Arcs U) where
  id : ι
  n : ℕ
  labels : U ≃ Fin n
  fits : n ≤ 7
  link : (output id).key = target labels fits E

def Hit.row {E : Arcs U} (h : Hit output E) := (output h.id).row

theorem Hit.correct [Fintype U] {S : SIC} {x : ℕ → ℝ} {E : Arcs U}
    (h : Hit output E) (good : ∀ i, Good x S (output i))
    (len : E.length ≤ 24) (bal : Balanced E) :
    delta S E = value x h.row :=
  read_target (good h.id) h.labels h.fits E h.link len bal

structure Minor (output : ι → Record) (row : Sparse ℕ) where
  base : Stored
  u : Fin 5 → Fin base.size
  v : Fin 5 → Fin base.size
  length : base.edges.length + 5 ≤ 24
  closed : ∀ i, Balanced (base.edges ++ columnMinor u v (order5 i))
  terms : ∀ i, Hit output (base.edges ++ columnMinor u v (order5 i))
  check : same (signed order5 (fun i => (terms i).row)) row = true

theorem Minor.vanish {row : Sparse ℕ} {S : SIC} {x : ℕ → ℝ}
    (m : Minor output row) (good : ∀ i, Good x S (output i)) :
    value x row = 0 := by
  rw [← same_value _ m.check,signed,value_flatten,List.map_ofFn,List.sum_ofFn]
  refine Eq.trans ?_ (delta_minor_columns S m.base.edges m.u m.v)
  refine Fintype.sum_equiv order5 _ _ fun i => ?_
  have t := (m.terms i).correct good (by simpa [columnMinor] using m.length) (m.closed i)
  simp only [Function.comp_apply,value_scale,t]

structure Query (output : ι → Record) (E : Arcs (Fin 3 ⊕ U)) (raw : Sparse ℕ) (rad : ℕ) where
  unrestricted : Hit output E
  first : Hit output (mergeAnchors collapse01 E)
  second : Hit output (mergeAnchors collapse02 E)
  third : Hit output (mergeAnchors collapse12 E)
  all : Hit output (mergeAnchors collapseAll E)
  check : same (combineFive unrestricted.row first.row second.row third.row all.row) raw = true
  parity : rad = radicand E

theorem Query.sound [Fintype U] {E : Arcs (Fin 3 ⊕ U)} {raw : Sparse ℕ} {rad : ℕ}
    {x : ℕ → ℝ} {S : SIC} (q : Query output E raw rad) (good : ∀ i, Good x S (output i))
    (len : E.length ≤ 24) (bal : Balanced E) :
    (Real.sqrt 5)^(E.length % 2) * deltaDistinct S E =
    Real.sqrt rad * value x raw := by
  have root : (Real.sqrt 5)^(E.length % 2) = Real.sqrt rad := by
    rw [q.parity,radicand]
    rcases (show E.length % 2 = 0 ∨ E.length % 2 = 1 by omega) with h|h <;> simp [h]
  have lt {n : ℕ} (f : Fin 3 → Fin n) : (mergeAnchors f E).length ≤ 24 := by
    simpa [mergeAnchors] using len
  have ok {n : ℕ} (f : Fin 3 → Fin n) : Balanced (mergeAnchors f E) :=
    bal.map (Sum.map f id)
  rw [root,deltaDistinct_eq,q.unrestricted.correct good len bal,
    q.first.correct good (lt _) (ok _),q.second.correct good (lt _) (ok _),
    q.third.correct good (lt _) (ok _),q.all.correct good (lt _) (ok _),
    ← same_value _ q.check]
  simp only [combineFive,value_append,value_scale,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
  ring

end Sic4.Anchor.Slots
