import Sic4.AnchorErrorsTree

/-!
# The graph and separation certificate

The certificate contains only reference data and combinatorial or
arithmetic evidence shared by all inputs. Its soundness theorem takes
the identities for the diagram Gram differences separately.
-/

namespace Sic4.Anchor.Elim

open Graph Round

variable {β : Type*} {I : β → Type*} {A : Type*} [Fintype β] [∀ b, Fintype (I b)]

structure Certificate (F₀ : ∀ b, Matrix (I b) A ℂ)
    (U : ∀ b, I b → I b → Type) [∀ b i j, Fintype (U b i j)]
    (E : ∀ b i j, Arcs (Fin 3 ⊕ U b i j)) where
  dict : ℕ → Stored
  records : ℕ
  steps : ℕ
  params : ℕ
  order : Fin 120 ≃ Perm5
  start : Fin records → Sparse ℕ
  minors : ∀ l, Minor dict order (start l)
  tape : Tape ℕ (Fin records) steps
  valid : tape.valid start
  indices : List (Fin params × ℕ)
  raw : ∀ b, I b → I b → Sparse ℕ
  rows : ∀ b, I b → I b → Row (Fin params)
  queries : ∀ b i j, Query dict (E b i j) (raw b i j) (rows b i j).rad
  recipes : ∀ b, I b → I b → Recipe (Fin records ⊕ Fin steps)
  check : ∀ b i j, checkEntry (tape.allRows start) indices (raw b i j)
    (rows b i j) (recipes b i j) = true
  integer : Integral F₀ rows

variable [Fintype A] {F₀ : ∀ b, Matrix (I b) A ℂ} {U : ∀ b, I b → I b → Type}
  [∀ b i j, Fintype (U b i j)] {E : ∀ b i j, Arcs (Fin 3 ⊕ U b i j)}

/-- The coordinates supplied by determinant reduction are common to
all blocks, even when the same graph occurs in several queries. -/
theorem Certificate.span (e : Certificate F₀ U E) (S : SIC)
    (F : ∀ b, Matrix (I b) A ℂ)
    (identity : ∀ b i j, (realGram (F b) - realGram (F₀ b)) i j =
      (Real.sqrt 5)^((E b i j).length % 2) * deltaDistinct S (E b i j)) :
    ∃ w, ∀ b, realGram (F b) - realGram (F₀ b) = rowMap e.rows w b :=
  e.tape.span e.start e.indices e.raw e.rows e.recipes e.valid e.check
    (moments e.dict S) (fun l => (e.minors l).vanish S) F F₀
    (fun b i j => (identity b i j).trans ((e.queries b i j).sound S))

theorem Certificate.gram_eq (e : Certificate F₀ U E) (S : SIC)
    (F : ∀ b, Matrix (I b) A ℂ)
    (identity : ∀ b i j, (realGram (F b) - realGram (F₀ b)) i j =
      (Real.sqrt 5)^((E b i j).length % 2) * deltaDistinct S (E b i j)) :
    ∀ b, realGram (F b) = realGram (F₀ b) :=
  e.integer.gram_eq F (e.span S F identity)

/-- Variant accepting the unscaled distinct-label sums. -/
theorem Certificate.gram_from_sums (e : Certificate F₀ U E) (S : SIC)
    (F : ∀ b, Matrix (I b) A ℂ)
    (identity : ∀ b i j, (realGram (F b) - realGram (F₀ b)) i j =
      (Real.sqrt 5)^(E b i j).length *
        (homDistinct S (E b i j) - homDistinct standard (E b i j)).re) :
    ∀ b, realGram (F b) = realGram (F₀ b) :=
  e.gram_eq S F fun b i j =>
    (identity b i j).trans (scaled_distinct S (E b i j))

end Sic4.Anchor.Elim
