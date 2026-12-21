import Sic4.TernaryBoundary
import Sic4.TernaryStarMinor

/-! A boundary solution of the truncated equations. -/
noncomputable section
namespace Sic4.SIC
open Finset

/-- At every positive cutoff the signed orbit of a directed star at the
top degree solves all the rows in the original window. -/
theorem boundary_window (a c : Label) (ca : c ≠ a) (m : List Letter)
    (star : ∀ l ∈ m, l.1 = c ∧ l.2 ≠ a ∧ l.2 ≠ c) (D : ℕ) (size : m.length = D)
    (pos : 0 < D) : WindowEquations a D (fun w => boundary a m w.val) := by
  let g := boundary a m
  have vanish (w : List Letter) (lt : w.length < D) : g w = 0 := by
    by_contra ng
    exact lt.ne ((boundary_degree a m w ng).trans size)
  have cut : (fun w : List Letter => if _h : w.length ≤ D then boundary a m w else 0) = g := by
    funext w
    split
    · rfl
    · rename_i h
      symm
      by_contra ng
      exact h (le_of_eq ((boundary_degree a m w ng).trans size))
  have path (i j k : Label) (w : List Letter) : g ((i,k)::(k,j)::w) = 0 := by
    by_contra nz
    rcases boundary_shape a c ca m star _ nz with h|h
    · exact (h (i,k) (by simp)).2.2 (h (k,j) (by simp)).1
    · exact (h (k,j) (by simp)).2.2 (h (i,k) (by simp)).1
  let t (w : List Letter) := if _h : w.length ≤ D then boundary a m w else 0
  change
    (∀ w : List Letter, w.length ≤ D → ∀ w', w.Perm w' → t w = t w') ∧
    (∀ i (w : List Letter), w.length + 1 ≤ D → t ((i,i)::w) = t w) ∧
    (∀ i (w : List Letter), w.length + 1 ≤ D → t ((a,i)::w) = t w) ∧
    (∀ i j (w : List Letter), w.length + 2 ≤ D → i ≠ j → 5 * t ((i,j)::(j,i)::w) = t w) ∧
    (∀ i j (w : List Letter), w.length + 2 ≤ D → ∑ k, t ((i,k)::(k,j)::w) = 4 * t ((i,j)::w)) ∧
    (∀ i j k l (w : List Letter), w.length + 4 ≤ D → 5 * (∑ u, t ((i,u)::(u,j)::(k,u)::(u,l)::w)) =
      4 * (t ((i,l)::(k,j)::w) + t ((i,j)::(k,l)::w))) ∧
    (∀ p q (w : List Letter), w.length + 5 ≤ D → ∑ σ : Equiv.Perm (Fin 5),
      ((Equiv.Perm.sign σ : ℤ) : ZMod 3) * t (minorWord p q σ ++ w) = 0) ∧
    (∀ w : List Letter, w.length ≤ D → t (w.map (reverseLetter a)) = -t w) ∧
    (∀ (σ : Equiv.Perm Label) (w : List Letter), 3*w.length ≤ D →
      ↑(edgeFactor a w) * t (reroot a σ w) = t w)
  rw [show t = g from cut]
  refine ⟨fun w _ w' e => boundary_perm a m w w' e,?_,?_,?_,?_,?_,?_,
    fun w _ => boundary_rev a m w,?_⟩
  · intro i w fit
    rw [vanish w (by omega)]
    by_contra nz
    rcases boundary_shape a c ca m star _ nz with h|h
    · exact (h (i,i) (by simp)).2.2 (h (i,i) (by simp)).1
    · exact (h (i,i) (by simp)).2.2 (h (i,i) (by simp)).1
  · intro i w fit
    rw [vanish w (by omega)]
    by_contra nz
    rcases boundary_shape a c ca m star _ nz with h|h
    · exact ca (h (a,i) (by simp)).1.symm
    · exact (h (a,i) (by simp)).2.1 rfl
  · intro i j w fit _
    rw [path,vanish w (by omega),mul_zero]
  · intro i j w fit
    simp only [path, sum_const_zero,vanish ((i,j)::w) (by simp; omega),mul_zero]
  · intro i j k l w fit
    simp only [path, sum_const_zero, vanish ((i,l)::(k,j)::w) (by simp; omega),
      vanish ((i,j)::(k,l)::w) (by simp; omega),add_zero,mul_zero]
  · intro p q w _
    refine star_minor g (boundary_perm a m) ?_ p q w
    intro v nz
    rcases boundary_shape a c ca m star v nz with h|h
    · exact .inl ⟨c,fun e he => (h e he).1⟩
    · exact .inr ⟨c,fun e he => (h e he).1⟩
  · intro σ w fit
    rw [vanish w (by omega)]
    cases w with
    | nil => rw [show reroot a σ [] = [] by rfl,vanish [] pos,mul_zero]
    | cons l w =>
      change _ * g ((σ a,σ l.1)::(σ l.1,σ l.2)::(σ l.2,σ a)::reroot a σ w) = 0
      rw [path,mul_zero]

end Sic4.SIC
