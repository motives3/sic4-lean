import Sic4.SignComparison
import Mathlib.Tactic.FinCases

/-! With two common rows, consider the graph of unchanged off-diagonal
entries on the remaining fourteen labels. -/
noncomputable section
namespace Sic4.SIC
open Matrix Finset
open scoped Classical

def others (a b : Label) : Finset Label := (univ.erase a).erase b

theorem others_card {a b : Label} (ab : a ≠ b) : Fintype.card (others a b) = 14 := by
  rw [Fintype.card_coe,others,card_erase_of_mem (by simp [ab.symm]),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

structure SignPair (S : SIC) (T : Matrix Label Label ℂ) (a b : Label) : Prop where
  ne : a ≠ b
  rank : T.rank ≤ 4
  diag : ∀ i, T i i = 1
  pair : ∀ i j, i ≠ j → T i j * T j i = 1/5
  sg : ∀ i j, T i j = S.signGram i j ∨ T i j = -S.signGram i j
  rows : ∀ j, S.signGram a j = T a j ∧ S.signGram b j = T b j

/-- Only the pivot identity for the first matrix is needed below. -/
def SignPivotProperty (S : SIC) (T : Matrix Label Label ℂ) : Prop :=
  ∀ p : Fin 4 → Label, Function.Injective p →
    (∀ i j, T (p i) (p j) = S.signGram (p i) (p j)) →
    ∀ (x y : Label) (α : ℂ), (∀ i, T x (p i) = α * S.signGram x (p i)) →
      (∀ i, T (p i) y = S.signGram (p i) y) → T x y = α * S.signGram x y

namespace SignPair
variable {S : SIC} {T : Matrix Label Label ℂ} {a b : Label}
    (h : SignPair S T a b)

include h in
theorem reverse {i j : Label} (eq : T i j = S.signGram i j) :
    T j i = S.signGram j i := by
  by_cases ne : i = j
  · exact ne ▸ eq
  apply mul_left_cancel₀ (show S.signGram i j ≠ 0 from S.overlap_nonzero i j)
  rw [S.signGram_pair i j ne,← eq,h.pair i j ne]

include h in
theorem cols (j : Label) : S.signGram j a = T j a ∧ S.signGram j b = T j b :=
  ⟨(h.reverse (h.rows j).1.symm).symm,(h.reverse (h.rows j).2.symm).symm⟩

include h in
theorem diagonal (j : Label) : T j j = S.signGram j j :=
  (h.diag j).trans (S.unit j).symm

def link (S : SIC) (T : Matrix Label Label ℂ) {a b : Label} (i j : others a b) : Prop :=
  i ≠ j ∧ T i j = S.signGram i j

include h in
theorem cross {i j : others a b} (ij : i ≠ j) (edge : T i j = S.signGram i j)
    (pivot : SignPivotProperty S T)
    (x y : Label) (xi : T x i = S.signGram x i) (xj : T x j = S.signGram x j)
    (yi : T y i = S.signGram y i) (yj : T y j = S.signGram y j) :
    T x y = S.signGram x y := by
  let p : Fin 4 → Label := ![a,b,i.val,j.val]
  have ia := (mem_erase.mp (mem_erase.mp i.property).2).1
  have ib := (mem_erase.mp i.property).1
  have ja := (mem_erase.mp (mem_erase.mp j.property).2).1
  have jb := (mem_erase.mp j.property).1
  have ab := h.ne
  have d : i.val ≠ j.val := fun e => ij (Subtype.ext e)
  have inj : Function.Injective p := by
    intro l r e
    fin_cases l <;> fin_cases r <;>
      first
        | rfl | exact False.elim (ab e) | exact False.elim (ab e.symm)
        | exact False.elim (ia e) | exact False.elim (ia e.symm)
        | exact False.elim (ib e) | exact False.elim (ib e.symm)
        | exact False.elim (ja e) | exact False.elim (ja e.symm)
        | exact False.elim (jb e) | exact False.elim (jb e.symm)
        | exact False.elim (d e) | exact False.elim (d e.symm)
  have block (u v) : T (p u) (p v) = S.signGram (p u) (p v) := by
    fin_cases u
    · exact (h.rows _).1.symm
    · exact (h.rows _).2.symm
    · fin_cases v
      · exact (h.cols _).1.symm
      · exact (h.cols _).2.symm
      · exact h.diagonal _
      · exact edge
    · fin_cases v
      · exact (h.cols _).1.symm
      · exact (h.cols _).2.symm
      · exact h.reverse edge
      · exact h.diagonal _
  rw [← one_mul (S.signGram x y)]
  refine pivot p inj block x y 1 ?_ ?_
  · intro l
    rw [one_mul]
    fin_cases l
    · exact (h.cols _).1.symm
    · exact (h.cols _).2.symm
    · exact xi
    · exact xj
  · intro l
    fin_cases l
    · exact (h.rows _).1.symm
    · exact (h.rows _).2.symm
    · exact h.reverse yi
    · exact h.reverse yj

include h in
theorem diamond (pivot : SignPivotProperty S T) (i j k l : others a b)
    (ij : link S T i j) (ik : link S T i k) (jk : link S T j k)
    (il : link S T i l) (jl : link S T j l) (kl : k ≠ l) : link S T k l :=
  ⟨kl,h.cross ij.1 ij.2 pivot k l (h.reverse ik.2) (h.reverse jk.2)
    (h.reverse il.2) (h.reverse jl.2)⟩

include h in
theorem clique_bound (pivot : SignPivotProperty S T) (diff : S.signGram ≠ T)
    (C : Finset (others a b))
    (complete : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → link S T i j) : C.card ≤ 4 := by
  by_contra! large
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < C.card by omega)
  have ex : ∃ x : Label, T x y ≠ S.signGram x y := by
    by_contra! same
    have ya := (mem_erase.mp (mem_erase.mp y.property).2).1
    have yb := (mem_erase.mp y.property).1
    apply diff
    refine S.sign_gram_unique T h.rank h.diag h.pair h.sg {a,b,y.val} ?_ ?_
    · simp [h.ne,ya.symm,yb.symm]
    · intro i hi j
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact (h.rows _).1
      · exact (h.rows _).2
      · exact (h.reverse (same j)).symm
  obtain ⟨x,n⟩ := ex
  have within (i j) (hi : i ∈ C) (hj : j ∈ C) : T i j = S.signGram i j := by
    by_cases ne : i = j
    · subst j
      exact h.diagonal _
    exact (complete _ hi _ hj ne).2
  let A := C.filter fun i : others a b => T x i = S.signGram x i
  have small : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra d
    obtain ⟨ip,ei⟩ := mem_filter.mp hi
    obtain ⟨jp,ej⟩ := mem_filter.mp hj
    exact n (h.cross d (within _ _ ip jp) pivot x y ei ej (within _ _ hy ip) (within _ _ hy jp))
  let B := C.filter fun i : others a b => ¬ T x i = S.signGram x i
  have split : A.card + B.card = C.card :=
    filter_card_add_filter_neg_card_eq_card (s := C) (fun i => T x i = S.signGram x i)
  have bound : Fintype.card (Fin 4) ≤ Fintype.card B := by
    rw [Fintype.card_fin,Fintype.card_coe]
    omega
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le bound
  let q : Fin 4 → Label := fun i => (p i).val.val
  have inj : Function.Injective q :=
    fun _ _ e => p.injective (Subtype.ext (Subtype.ext e))
  have sub (i) := mem_filter.mp (p i).property
  have eq := pivot q inj (fun i j => within _ _ (sub i).1 (sub j).1) x a (-1)
    (fun i => by rw [neg_one_mul]; exact (h.sg _ _).resolve_left (sub i).2)
    (fun i => (h.cols _).1.symm)
  rw [← (h.cols x).1,neg_one_mul] at eq
  have bad : S.signGram x a = 0 := by linear_combination eq / 2
  exact S.overlap_nonzero x a bad

end SignPair
end Sic4.SIC
