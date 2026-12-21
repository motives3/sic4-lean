import Sic4.AnchorScale

/-! A common denominator and grouping by the fourteen-bit row selector.
Rows outside the stored table decode to the zero form of denominator
one, so no additional restriction on the selector is needed. -/
namespace Sic4.Anchor.Data

open Finset

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem get_all {α : Type} (P : α → Bool) (x : α)
    (L : List α) (k : ℕ) (base : P x = true) (check : L.all P = true) :
    P (L.getD k x) = true := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hk : k < L.length
  · rw [List.getElem?_eq_getElem hk,Option.getD_some]
    exact List.all_eq_true.mp check _ (List.getElem_mem hk)
  rw [List.getElem?_eq_none_iff.mpr (le_of_not_gt hk),Option.getD_none]
  exact base

private theorem div_lookup (groups : List (List ℕ)) (i j : ℕ)
    (check : groups.all (fun l => l.all (fun z => decide ((decode z).den ∣ 4320))) = true) :
    (decode ((groups.getD i []).getD j 0)).den ∣ 4320 := by
  let P := fun z => decide ((decode z).den ∣ 4320)
  have good := get_all (fun l => List.all l P) [] groups i rfl check
  exact of_decide_eq_true (get_all P 0 _ j (by unfold P; decide +kernel) good)

theorem den_divides (b : Fin 12) (i j : Fin (size b)) :
    (rationalRows b i j).den ∣ 4320 := by
  rw [rationalRows,rowNumber]
  apply div_lookup
  decide +kernel

def scaleValue (t : Fin 16384) : ℤ :=
  let r := decode (rowNumber t.val)
  (r.rad : ℤ) * ((4320 / r.den : ℕ) : ℤ)^2 * ∑ a, (r.dot parameter a)^2

def scaleWeight (b : Fin 12) (t : Fin 16384) : ℤ :=
  ∑ i, ∑ j, if request b i j = t.val then
    (4 : ℤ)^(Pivots.shift b i + Pivots.shift b j) else 0

theorem scaleTerm_group (b : Fin 12) (i j : Fin (size b)) :
    scaleTerm b i j = ∑ t : Fin 16384, (if request b i j = t.val then
      (4 : ℤ)^(Pivots.shift b i + Pivots.shift b j) else 0) * scaleValue t := by
  let u : Fin 16384 := ⟨request b i j,Nat.mod_lt _ (by decide)⟩
  rw [sum_eq_single u]
  · rw [if_pos (show request b i j = u.val from rfl)]
    unfold scaleTerm scaleValue
    simp only [u,rationalRows]
    ring
  · intro t _ h
    rw [if_neg (show request b i j ≠ t.val from fun he => h (Fin.ext he.symm)),zero_mul]
  · simp

theorem grouped_scale (b : Fin 12) :
    (∑ i, ∑ j, scaleTerm b i j) = ∑ t, scaleWeight b t * scaleValue t := by
  simp only [scaleTerm_group,scaleWeight,sum_mul]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem scale_of_grouped (b : Fin 12)
    (h : (∑ t, scaleWeight b t * scaleValue t) ≤ 350^2 * 4320^2 * 2^192) :
    Round.estimate (fixedInput b) ≤ (512 * 2^12)^2 :=
  scale_of_bound b (den_divides b) ((grouped_scale b).trans_le h)

end Sic4.Anchor.Data
