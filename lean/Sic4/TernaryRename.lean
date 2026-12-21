import Sic4.TernaryWindow

/-! Relabelling words while keeping the marked label fixed.
The moment functional need not be multiplicative, so we keep a free
suffix when removing the extra edges introduced by rerooting. -/

namespace Sic4.SIC

variable {a : Label} {g : List Letter → ZMod 3}

/-- An edge entering the mark contributes the reciprocal of five,
except for the diagonal edge, which contributes one. -/
theorem OddMoments.attach (h : OddMoments a g) (i : Label) (w : List Letter) :
    (if i = a then 1 else 5) * g ((i,a)::w) = g w := by
  by_cases e : i = a
  · rw [if_pos e, e, one_mul, h.1.2.1]
  have pair := h.1.2.2.2.1 a i w (Ne.symm e)
  rw [h.1.2.2.1] at pair
  rw [if_neg e]
  exact pair

/-- The rerooting law restricts to ordinary invariance under the
stabilizer of the marked label. -/
theorem OddMoments.rename (h : OddMoments a g) (σ : Equiv.Perm Label)
    (fixed : σ a = a) (w : List Letter) : g (renameWord σ w) = g w := by
  have slide (r s : List Letter) (e : Letter) :
      g (r ++ e :: s) = g (e :: (r ++ s)) := h.1.1 _ _ List.perm_middle
  have scale (i : Label) : ((if i = a then 1 else 5 : ℕ) : ZMod 3) =
      (if σ i = a then 1 else 5) := by
    have eq : σ i = a ↔ i = a := by
      rw [← fixed, σ.injective.eq_iff, fixed]
    simp [eq]
  have remove (u v : List Letter) :
      (edgeFactor a u : ZMod 3) * g (reroot a σ u ++ v) = g (renameWord σ u ++ v) := by
    induction u generalizing v with
    | nil => simp [edgeFactor, reroot, renameWord]
    | cons l u ih =>
      obtain ⟨i,j⟩ := l
      change (↑((if j = a then 1 else 5 : ℕ) * edgeFactor a u) : ZMod 3) *
        g ((σ a,σ i)::(σ i,σ j)::(σ j,σ a)::(reroot a σ u ++ v)) =
        g ((σ i,σ j)::(renameWord σ u ++ v))
      rw [Nat.cast_mul, scale, fixed, h.1.2.2.1,
        h.1.1 _ _ (List.Perm.swap (σ j,a) (σ i,σ j) _), mul_comm _ (edgeFactor a u : ZMod 3),
        mul_assoc, h.attach, ← slide (reroot a σ u), ih, slide]
  have e := remove w []
  rw [List.append_nil, List.append_nil, h.2.2 σ w] at e
  exact e.symm

end Sic4.SIC
