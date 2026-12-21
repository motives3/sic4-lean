import Sic4.TernaryLocal

/-! Swapping the mark with the center of a directed star reverses its
edges after removing the two extra letters at the mark. -/
noncomputable section
namespace Sic4.SIC

theorem OddMoments.star_vanish {a : Label} {g : List Letter → ZMod 3}
    (h : OddMoments a g) (w : List Letter) (c : Label) (ca : c ≠ a)
    (star : ∀ l ∈ w, l.1 = c ∧ l.2 ≠ a ∧ l.2 ≠ c) : g w = 0 := by
  let σ := Equiv.swap a c
  have slide (r s : List Letter) (e : Letter) :
      g (r ++ e :: s) = g (e :: (r ++ s)) := h.1.1 _ _ List.perm_middle
  have remove (u v : List Letter) (hu : ∀ l ∈ u, l.1 = c ∧ l.2 ≠ a ∧ l.2 ≠ c) :
      (edgeFactor a u : ZMod 3) * g (reroot a σ u ++ v) =
        g (u.map (reverseLetter a) ++ v) := by
    induction u generalizing v with
    | nil => simp [edgeFactor, reroot]
    | cons l u ih =>
      obtain ⟨i,j⟩ := l
      obtain ⟨ei,ja,jc⟩ : i = c ∧ j ≠ a ∧ j ≠ c := hu _ List.mem_cons_self
      subst i
      have tail : ∀ l ∈ u, l.1 = c ∧ l.2 ≠ a ∧ l.2 ≠ c :=
        fun l hl => hu l (List.mem_cons_of_mem _ hl)
      have scale : ((if j = a then 1 else 5 : ℕ) : ZMod 3) =
          (if c = a then 1 else 5) := by simp [ja, ca]
      have fix : σ j = j := Equiv.swap_apply_of_ne_of_ne ja jc
      have rev : reverseLetter a (c,j) = (j,c) := by simp [reverseLetter, ca, ja]
      change (↑((if j = a then 1 else 5 : ℕ) * edgeFactor a u) : ZMod 3) *
        g ((σ a,σ c)::(σ c,σ j)::(σ j,σ a)::(reroot a σ u ++ v)) =
        g (reverseLetter a (c,j)::(u.map (reverseLetter a) ++ v))
      rw [Nat.cast_mul, scale, show σ a = c from Equiv.swap_apply_left a c,
        show σ c = a from Equiv.swap_apply_right a c, fix, rev,
        mul_comm _ (edgeFactor a u : ZMod 3), mul_assoc, h.attach, h.1.2.2.1,
        ← slide (reroot a σ u), ih _ tail, slide]
  have e := remove w [] star
  rw [List.append_nil, List.append_nil, h.2.2 σ w, h.2.1] at e
  exact (show ∀ x : ZMod 3, x = -x → x = 0 by decide) _ e

end Sic4.SIC
