import Sic4.AnchorErrorsEliminate
import Sic4.AnchorSmall
import Sic4.AnchorDistinct

/-!
# Reduction trees for balanced graph differences

Each rule carries the sparse integer result of reducing its graph.
Common subproofs may be shared. Reordering edges, reversing the whole
graph and renaming vertices are exact operations on real differences.
-/

namespace Sic4.Anchor.Elim

open Graph

structure Stored where
  size : ℕ
  edges : Arcs (Fin size)

variable {γ : Type*}

noncomputable def moments (dict : γ → Stored) (S : SIC) (g : γ) : ℝ :=
  delta S (dict g).edges

variable [DecidableEq γ]

/-- Equality of integer rows, allowing arbitrary ordering or collection
of terms. This only tests graph identifiers occurring in one of them. -/
def same (r s : Sparse γ) : Bool := cancels (r ++ scale (-1) s)

theorem same_value (x : γ → ℝ) {r s : Sparse γ} (test : same r s = true) :
    value x r = value x s := by
  have eq := value_zero x _ test
  rw [value_append,value_scale,Int.cast_neg,Int.cast_one,neg_one_mul,
    ← sub_eq_add_neg,sub_eq_zero] at eq
  exact eq

/-- Each constructor corresponds to a single reduction rule. -/
inductive Tree (dict : γ → Stored) :
    {V : Type} → [Fintype V] → Arcs V → Sparse γ → Prop where
  | leaf (g : γ) : Tree dict (dict g).edges [(g,1)]
  | empty {V : Type} [Fintype V] : Tree dict ([] : Arcs V) []
  | short {V : Type} [Fintype V] {E : Arcs V} (h : Balanced E)
      (small : E.length < 9 ∨ Fintype.card V < 3) : Tree dict E []
  | collect {V : Type} [Fintype V] {E : Arcs V} {r s : Sparse γ}
      (h : Tree dict E r) (test : same r s = true) : Tree dict E s
  | reorder {V : Type} [Fintype V] {E F : Arcs V} {r : Sparse γ}
      (h : Tree dict E r) (p : E.Perm F) : Tree dict F r
  | reverse {V : Type} [Fintype V] {E : Arcs V} {r : Sparse γ}
      (h : Tree dict E r) : Tree dict (E.map Prod.swap) r
  | relabel {V W : Type} [Fintype V] [Fintype W] {E : Arcs V} {r : Sparse γ}
      (f : V ≃ W) (h : Tree dict E r) : Tree dict (E.map (Prod.map f f)) r
  | loop {V : Type} [Fintype V] {E : Arcs V} {r : Sparse γ}
      (i : V) (h : Tree dict E r) :
      Tree dict ((i,i)::E) (scale (5^((E.length+1)/2 - E.length/2)) r)
  | isolate {V : Type} [Fintype V] {E : Arcs V} {r : Sparse γ}
      (h : Tree dict E r) : Tree dict (retain E) (scale 16 r)
  | one {V : Type} [Fintype V] {E : Arcs V} {r : Sparse γ}
      (a b : V) (h : Tree dict ((a,b)::E) r) :
      Tree dict ((some a,none)::(none,some b)::retain E)
        (scale (if (E.length + 2) % 2 = 0 then 20 else 4) r)
  | two {V : Type} [Fintype V] {E : Arcs V} {r s : Sparse γ}
      (a b c d : V) (h : Tree dict ((a,b)::(c,d)::E) r)
      (k : Tree dict ((a,d)::(c,b)::E) s) :
      Tree dict ((some a,none)::(none,some b)::(some c,none)::(none,some d)::retain E)
        (scale 4 (r ++ s))
  | pair {V : Type} [Fintype V] {E : Arcs (Option V)} {r s : Sparse γ}
      (i : V) (m : ℕ) (h : Tree dict E r) (k : Tree dict (join i E) s) :
      Tree dict (digons i E m) (r ++ scale (5^m - 1) s)

theorem Tree.sound {dict : γ → Stored} {V : Type} [Fintype V] {E : Arcs V} {r : Sparse γ}
    (h : Tree dict E r) (S : SIC) :
    delta S E = value (moments dict S) r := by
  induction h with
  | leaf => simp [value,moments]
  | empty => simp [delta,hom,term,value]
  | short h small => rw [delta_small S _ h small]; simp [value]
  | collect _ test ih => exact ih.trans (same_value _ test)
  | reorder _ p ih => exact (delta_perm S p).symm.trans ih
  | reverse _ ih => exact (delta_reverse S _).trans ih
  | relabel f _ ih => exact (delta_relabel S f _).trans ih
  | loop _ _ ih => rw [delta_loop,ih,value_scale]; push_cast; rfl
  | isolate _ ih => rw [delta_isolate,ih,value_scale]; norm_num
  | one _ _ _ ih => rw [delta_one_path,ih,value_scale]; split <;> norm_num
  | two _ _ _ _ _ _ ih ik =>
    rw [delta_two_paths,ih,ik,value_scale,value_append]
    norm_num
  | pair _ _ _ _ ih ik =>
    rw [delta_digons,ih,ik,value_append,value_scale]
    push_cast
    rfl

omit [DecidableEq γ] in
theorem value_flatten (x : γ → ℝ) (rs : List (Sparse γ)) :
    value x rs.flatten = (rs.map (value x)).sum := by
  induction rs with
  | nil => simp [value]
  | cons r rs ih => rw [List.flatten_cons,value_append,ih,List.map_cons,List.sum_cons]

abbrev Perm5 := Equiv.Perm (Fin 5)

/-- An ordering of the signed determinant terms can be shared by all
minors. A bijection accounts for each of the 120 terms exactly once. -/
def signed (order : Fin 120 ≃ Perm5) (terms : Fin 120 → Sparse γ) : Sparse γ :=
  (List.ofFn fun i => scale (Equiv.Perm.sign (order i) : ℤ) (terms i)).flatten

structure Minor (dict : γ → Stored) (order : Fin 120 ≃ Perm5) (row : Sparse γ) where
  base : Stored
  u : Fin 5 → Fin base.size
  v : Fin 5 → Fin base.size
  terms : Fin 120 → Sparse γ
  reduced : ∀ i, Tree dict (base.edges ++ columnMinor u v (order i)) (terms i)
  check : same (signed order terms) row = true

theorem Minor.vanish {dict : γ → Stored} {order : Fin 120 ≃ Perm5} {row : Sparse γ}
    (m : Minor dict order row) (S : SIC) :
    value (moments dict S) row = 0 := by
  rw [← same_value _ m.check,signed,value_flatten,List.map_ofFn,List.sum_ofFn]
  refine Eq.trans ?_ (delta_minor_columns S m.base.edges m.u m.v)
  refine Fintype.sum_equiv order _ _ fun i => ?_
  simp only [Function.comp_apply,value_scale,(m.reduced i).sound S]

/-- Three-anchor inclusion-exclusion on the five partitions. -/
def combineFive (r₀ r₁ r₂ r₃ r₄ : Sparse γ) : Sparse γ :=
  r₀ ++ scale (-1) r₁ ++ scale (-1) r₂ ++ scale (-1) r₃ ++ scale 2 r₄

def radicand {U : Type} (E : Arcs (Fin 3 ⊕ U)) : ℕ := if E.length % 2 = 0 then 1 else 5

structure Query (dict : γ → Stored) {U : Type} [Fintype U]
    (E : Arcs (Fin 3 ⊕ U)) (raw : Sparse γ) (rad : ℕ) where
  r₀ : Sparse γ
  r₁ : Sparse γ
  r₂ : Sparse γ
  r₃ : Sparse γ
  r₄ : Sparse γ
  unrestricted : Tree dict E r₀
  first : Tree dict (mergeAnchors collapse01 E) r₁
  second : Tree dict (mergeAnchors collapse02 E) r₂
  third : Tree dict (mergeAnchors collapse12 E) r₃
  all : Tree dict (mergeAnchors collapseAll E) r₄
  check : same (combineFive r₀ r₁ r₂ r₃ r₄) raw = true
  parity : rad = radicand E

theorem Query.sound {dict : γ → Stored} {U : Type} [Fintype U]
    {E : Arcs (Fin 3 ⊕ U)} {raw : Sparse γ} {rad : ℕ}
    (q : Query dict E raw rad) (S : SIC) :
    (Real.sqrt 5)^(E.length % 2) * deltaDistinct S E =
    Real.sqrt rad * value (moments dict S) raw := by
  have root : (Real.sqrt 5)^(E.length % 2) = Real.sqrt rad := by
    rw [q.parity,radicand]
    rcases (show E.length % 2 = 0 ∨ E.length % 2 = 1 by omega) with h|h <;> simp [h]
  rw [root,deltaDistinct_eq,q.unrestricted.sound,q.first.sound,q.second.sound,
    q.third.sound,q.all.sound,← same_value _ q.check]
  simp only [combineFive,value_append,value_scale,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
  ring

end Sic4.Anchor.Elim
