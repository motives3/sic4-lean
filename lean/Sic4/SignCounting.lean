import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! Edge counts in the agreement graph of fourteen unmarked labels.
When the common neighbors of each edge form a clique, the edge lies in
a unique maximal clique. Deleting one such clique reduces the degree bound. -/

namespace Sic4.SIC
open Finset

variable {I : Type} (R : I → I → Prop) [DecidableRel R]
    (symm : ∀ i j, R i j → R j i)

include symm in
private theorem count_reverse (A B : Finset I) (f : I → ℕ) :
    (∑ i ∈ A, ∑ j ∈ B.filter (R i), f j) =
      ∑ j ∈ B, (A.filter (R j)).card * f j := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ i ∈ A.filter (R j), f j := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      simp only [show R i j = R j i from propext ⟨symm i j, symm j i⟩]
    _ = _ := by simp

include symm in
private theorem count_degree (A : Finset I) (b : ℕ)
    (bound : ∀ i j, R i j → (A.filter (R i)).card + (A.filter (R j)).card ≤ b) :
    28 * (∑ i ∈ A, (A.filter (R i)).card) ≤
      b * (∑ i ∈ A, (A.filter (R i)).card) + 98 * A.card := by
  let d := fun i => (A.filter (R i)).card
  have localDeg : (∑ i ∈ A, ∑ j ∈ A.filter (R i), (d i + d j)) ≤
      ∑ i ∈ A, ∑ _j ∈ A.filter (R i), b :=
    sum_le_sum fun i _ => sum_le_sum fun j hj => bound i j (mem_filter.mp hj).2
  simp only [sum_add_distrib] at localDeg
  rw [count_reverse R symm A A d] at localDeg
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, ← sum_mul] at localDeg
  have hs : (∑ i ∈ A, 28 * d i) ≤ ∑ i ∈ A, (d i * d i + d i * d i + 98) := by
    refine sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg ((d i : ℤ) - 7)]
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at hs
  change 28 * (∑ i ∈ A, d i) ≤ b * (∑ i ∈ A, d i) + 98 * A.card
  rw [mul_comm b, mul_comm 98]
  exact hs.trans (Nat.add_le_add_right localDeg _)

variable [DecidableEq I] [Fintype I] (irr : ∀ i, ¬ R i i)
    (diamond : ∀ i j k l, R i j → R i k → R j k → R i l → R j l → k ≠ l → R k l)

private def joint (i j : I) := (univ.filter (R i)) ∩ (univ.filter (R j))

include symm irr diamond in
private theorem edge_clique (i j : I) (ij : R i j) :
    ∃ C : Finset I, C.card = (joint R i j).card + 2 ∧
      (∀ k ∈ C, ∀ l ∈ C, k ≠ l → R k l) ∧
      (∀ x ∉ C, (C.filter (R x)).card ≤ 1) := by
  let C := insert i (insert j (joint R i j))
  have ne : i ≠ j := by rintro rfl; exact irr i ij
  have hi : i ∉ insert j (joint R i j) := by simp [joint, ne, irr]
  have hj : j ∉ joint R i j := by simp [joint, irr]
  have cl (k) (hk : k ∈ C) (l) (hl : l ∈ C) (kl : k ≠ l) : R k l := by
    simp only [C, mem_insert, joint, mem_inter, mem_filter, mem_univ, true_and] at hk hl
    rcases hk with rfl | rfl | ⟨ki, kj⟩ <;> rcases hl with rfl | rfl | ⟨li, lj⟩
    · exact (kl rfl).elim
    · exact ij
    · exact li
    · exact symm _ _ ij
    · exact (kl rfl).elim
    · exact lj
    · exact symm _ _ ki
    · exact symm _ _ kj
    · exact diamond _ _ _ _ ij ki kj li lj kl
  refine ⟨C, by unfold C; rw [card_insert_of_notMem hi, card_insert_of_notMem hj], cl, ?_⟩
  intro x hx
  apply card_le_one.mpr
  intro k hk l hl
  obtain ⟨kc,xk⟩ := mem_filter.mp hk
  obtain ⟨lc,xl⟩ := mem_filter.mp hl
  by_contra kl
  have every (y) (yc : y ∈ C) : R y x := by
    by_cases yk : y = k
    · exact yk.symm ▸ symm _ _ xk
    by_cases yl : y = l
    · exact yl.symm ▸ symm _ _ xl
    exact diamond k l y x (cl _ kc _ lc kl) (cl _ kc _ yc (Ne.symm yk))
      (cl _ lc _ yc (Ne.symm yl)) (symm _ _ xk) (symm _ _ xl)
      (fun e => hx (e ▸ yc))
  exact hx (mem_insert_of_mem (mem_insert_of_mem
    (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, every i (by simp [C])⟩,
      mem_filter.mpr ⟨mem_univ _, every j (by simp [C])⟩⟩)))

private theorem count_union (A : Finset I) (i j : I) :
    (A.filter (R i)).card + (A.filter (R j)).card ≤ A.card + (joint R i j).card := by
  rw [← card_union_add_card_inter]
  refine Nat.add_le_add (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))
    (card_le_card ?_)
  intro x hx
  simp only [mem_inter, mem_filter, joint, mem_univ, true_and] at hx ⊢
  exact ⟨hx.1.2, hx.2.2⟩

include symm irr diamond in
/-- The directed agreement count is strictly below 102. -/
theorem sign_directed_lt
    (clique : ∀ C : Finset I, (∀ i ∈ C, ∀ j ∈ C, i ≠ j → R i j) → C.card ≤ 4)
    (size : Fintype.card I = 14) : (∑ i, (univ.filter (R i)).card) < 102 := by
  by_cases low : ∀ i j, R i j → (univ.filter (R i)).card + (univ.filter (R j)).card ≤ 14
  · have h := count_degree R symm univ 14 low
    rw [card_univ, size] at h
    omega
  push Not at low
  obtain ⟨i,j,ij,high⟩ := low
  obtain ⟨C,sz,cl,ext⟩ := edge_clique R symm irr diamond i j ij
  have lower : 3 ≤ C.card := by
    have h := count_union R univ i j
    rw [card_univ, size] at h
    omega
  have upper := clique C cl
  have count := card_add_card_compl C
  rw [size] at count
  have outside := count_degree R symm Cᶜ 13 (by
    intro k l kl
    obtain ⟨B,hB,cB,_⟩ := edge_clique R symm irr diamond k l kl
    have h := clique B cB
    have e := count_union R Cᶜ k l
    omega)
  have cross : (∑ x ∈ Cᶜ, (C.filter (R x)).card) ≤ Cᶜ.card := by
    simpa using sum_le_sum (s := Cᶜ) (fun x hx => ext x (mem_compl.mp hx))
  have inner : (∑ x ∈ C, (C.filter (R x)).card) ≤ C.card * (C.card - 1) := by
    have h (x) (hx : x ∈ C) : (C.filter (R x)).card ≤ C.card - 1 := by
      have hlt : (C.filter (R x)).card < C.card := card_lt_card
        ⟨filter_subset _ _, fun inc => irr x (mem_filter.mp (inc hx)).2⟩
      omega
    simpa using sum_le_sum (s := C) h
  have rev : (∑ x ∈ C, (Cᶜ.filter (R x)).card) = ∑ x ∈ Cᶜ, (C.filter (R x)).card := by
    simpa using count_reverse R symm C Cᶜ (fun _ => 1)
  have split (x : I) : (univ.filter (R x)).card =
      (C.filter (R x)).card + (Cᶜ.filter (R x)).card := by
    have h := (sum_add_sum_compl C (fun y => if R x y then (1 : ℕ) else 0)).symm
    rw [sum_boole (R x), sum_boole (R x), sum_boole (R x)] at h
    exact h
  rw [← sum_add_sum_compl C]
  simp only [split, sum_add_distrib, rev]
  have cases : C.card = 3 ∨ C.card = 4 := by omega
  rcases cases with h | h <;> rw [h] at inner <;> omega

end Sic4.SIC
