import Sic4.TernaryWindow
import Sic4.TernaryRename

/-! Deleting letters incident to a mark preserves nonvanishing.
The incoming letter contributes a nonzero factor in characteristic three. -/

namespace Sic4.SIC

def piece (a i x j : Label) : List Letter :=
  (if i = a then [] else [(i, x)]) ++ (if j = a then [] else [(x, j)])

def clearMark (a : Label) (w : List Letter) : List Letter :=
  w.filter (fun l => decide (l.1 ≠ a ∧ l.2 ≠ a))

variable {a : Label} {g : List Letter → ZMod 3}

private theorem incoming_ne (h : OddMoments a g) (i : Label) (w : List Letter) :
    g ((i, a) :: w) ≠ 0 ↔ g w ≠ 0 := by
  have nz : (if i = a then 1 else 5 : ZMod 3) ≠ 0 := by split <;> decide
  exact ⟨fun hn => (h.attach i w) ▸ mul_ne_zero nz hn,
    fun hn => right_ne_zero_of_mul (by rwa [h.attach i w])⟩

theorem OddMoments.piece_ne (h : OddMoments a g) (i x j : Label) (w : List Letter) :
    g (piece a i x j ++ w) ≠ 0 ↔ g ((i, x) :: (x, j) :: w) ≠ 0 := by
  by_cases hi : i = a
  · subst i
    rw [h.1.2.2.1]
    by_cases hj : j = a
    · subst j
      simpa [piece] using (incoming_ne h x w).symm
    · simp [piece, hj]
  · by_cases hj : j = a
    · subst j
      have e := h.1.1 _ _ (List.Perm.swap (x, a) (i, x) w)
      rw [e]
      simpa [piece, hi] using (incoming_ne h x ((i, x) :: w)).symm
    · simp [piece, hi, hj]

theorem OddMoments.clear_append_ne (h : OddMoments a g) (w u : List Letter) :
    g (clearMark a w ++ u) ≠ 0 ↔ g (w ++ u) ≠ 0 := by
  induction w generalizing u with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨i, j⟩ := l
    by_cases hi : i = a
    · subst i
      simpa [clearMark, h.1.2.2.1] using ih u
    by_cases hj : j = a
    · subst j
      simpa [clearMark] using (ih u).trans (incoming_ne h i (w ++ u)).symm
    simp only [clearMark, List.filter_cons, hi, hj, ne_eq, not_false_eq_true,
      and_self, decide_true, if_true, List.cons_append]
    have move (v : List Letter) : g ((i, j) :: (v ++ u)) = g (v ++ (i, j) :: u) :=
      h.1.1 _ _ List.perm_middle.symm
    rw [move, move]
    exact ih ((i, j) :: u)

theorem OddMoments.clear_ne (h : OddMoments a g) (w : List Letter) :
    g (clearMark a w) ≠ 0 ↔ g w ≠ 0 := by
  simpa only [List.append_nil] using h.clear_append_ne w []

end Sic4.SIC
