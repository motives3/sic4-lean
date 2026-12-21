import Sic4.AnchorErrorsSlotOutput
import Sic4.AnchorLedger

/-!
# Passing a seven-slot program to the fixed comparison

The twelve Gram tables and all proposed reduced rows are the original
ones. A single finite straight-line program accounts for determinant
identities and all five partitions of each diagram query.
-/

namespace Sic4.Anchor.Slots
open Graph Elim

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

theorem query_size (b : Fin 12) (i j : Fin (Data.size b)) :
    (Data.query b i j).length ≤ 24 := by
  have a := Data.original_size b i
  have c := Data.original_size b j
  simp only [Data.query,glued,original,rim,both,inset,bundle,List.length_append,
    List.length_map,List.length_replicate] at a c ⊢
  omega

structure Reduction where
  dict : ℕ → Stored
  run : Run dict
  records : ℕ
  steps : ℕ
  start : Fin records → Sparse ℕ
  minors : ∀ l, Slots.Minor run.output (start l)
  tape : Tape ℕ (Fin records) steps
  valid : tape.valid start
  indices : List (Fin 539 × ℕ)
  raw : ∀ b, Fin (Data.size b) → Fin (Data.size b) → Sparse ℕ
  queries : ∀ b i j, Slots.Query run.output (Data.query b i j) (raw b i j)
    (Data.rationalRows b i j).rad
  recipes : ∀ b, Fin (Data.size b) → Fin (Data.size b) → Recipe (Fin records ⊕ Fin steps)
  check : ∀ b i j, checkEntry (tape.allRows start) indices (raw b i j)
    (Data.rationalRows b i j) (recipes b i j) = true

theorem Reduction.span (g : Reduction) (S : SIC) :
    ∃ w, ∀ b, realGram (Data.tables S b) - realGram (Data.tables standard b) =
      Round.rowMap Data.rationalRows w b := by
  have ok := g.run.good S
  refine g.tape.span g.start g.indices g.raw Data.rationalRows g.recipes g.valid g.check
      (moments g.dict S) (fun l => (g.minors l).vanish ok)
      (Data.tables S) (Data.tables standard) ?_
  intro b i j
  exact (Data.identity S b i j).trans ((g.queries b i j).sound ok (query_size b i j)
    (glued_balanced (Data.closed b i) (Data.closed b j)))

theorem Reduction.gram_eq (g : Reduction) (k : Data.Kernels) (h : Data.Comparisons) (S : SIC) :
    ∀ b, realGram (Data.tables S b) = realGram (Data.tables standard b) :=
  (Data.integerData k h).gram_eq (Data.tables S) (g.span S)

/-- The input SIC is arbitrary. All graph, rank and integer evidence
belongs to the fixed reference and the twelve diagram lists. -/
theorem Reduction.witness (g : Reduction) (k : Data.Kernels) (h : Data.Comparisons) (S : SIC) :
    S.IsStandard :=
  Data.standard_of_grams S (g.gram_eq k h S 0) (g.gram_eq k h S 1)

end Sic4.Anchor.Slots
