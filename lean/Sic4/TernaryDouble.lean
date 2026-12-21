import Sic4.TernaryContract

/-! Two labels outside the allowed set. Tightness controls the sums
along each row and column of a two-by-two table of moments. The polarized
second moment controls its trace. -/

namespace Sic4.SIC
open Finset

private theorem pair_sum_zero {A : Finset Label} {x y : Label}
    (cover : Aᶜ = {x,y}) (xy : x ≠ y) (f : Label → ZMod 3)
    (small : ∀ u ∈ A, f u = 0) (zero : ∑ u, f u = 0) : f x + f y = 0 := by
  have z : ∑ u ∈ A, f u = 0 := sum_eq_zero small
  rwa [← sum_add_sum_compl A, z, zero_add, cover, sum_pair xy] at zero

/-- Vanishing on old prefixes and on a single passage through x forces
vanishing on two passages through x. The suffix w is unrestricted. -/
theorem OddMoments.double_kill {a : Label} {g : List Letter → ZMod 3}
    (h : OddMoments a g) {A : Finset Label} {x y : Label}
    (cover : Aᶜ = {x,y}) (xy : x ≠ y) (w : List Letter)
    (old : ∀ q, LivesOn A q → g (q ++ w) = 0)
    (one : ∀ q, LivesOn A q → ∀ i ∈ A, ∀ j ∈ A, g ((i,x)::(x,j)::(q ++ w)) = 0)
    {i j k l : Label} (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A) (hl : l ∈ A) :
    g ((i,x)::(x,j)::(k,x)::(x,l)::w) = 0 := by
  have tight (v : List Letter) (small : ∀ q, LivesOn A q → g (q ++ v) = 0)
      (q : List Letter) (hq : LivesOn A q) (b c : Label) (hb : b ∈ A) (hc : c ∈ A) :
      g ((b,x)::(x,c)::(q ++ v)) + g ((b,y)::(y,c)::(q ++ v)) = 0 := by
    refine pair_sum_zero cover xy (fun u => g ((b,u)::(u,c)::(q ++ v))) ?_ ?_
    · intro u hu
      exact small ((b,u)::(u,c)::q) (by simp [hb, hc, hu, hq])
    · rw [h.1.2.2.2.2.1, show g ((b,c)::(q ++ v)) = 0 from
        small ((b,c)::q) (by simp [hb, hc, hq]), mul_zero]
  have other (q : List Letter) (hq : LivesOn A q) (b : Label) (hb : b ∈ A)
      (c : Label) (hc : c ∈ A) : g ((b,y)::(y,c)::(q ++ w)) = 0 := by
    have eq := tight w old q hq b c hb hc
    rwa [one q hq b hb c hc, zero_add] at eq
  have swap (p q : List Letter) : g (p ++ (q ++ w)) = g (q ++ (p ++ w)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact h.1.1 _ _ (List.perm_append_comm.append_right w)
  let W (u v : Label) := g ((i,u)::(u,j)::(k,v)::(v,l)::w)
  have diag : W x x + W y y = 0 := by
    refine pair_sum_zero cover xy (fun u => W u u) ?_ ?_
    · intro u hu
      exact old [(i,u),(u,j),(k,u),(u,l)] (by simp [hi, hj, hk, hl, hu, LivesOn])
    · have eq := h.1.2.2.2.2.2.1 i j k l w
      have e₁ : g ((i,l)::(k,j)::w) = 0 :=
        old [(i,l),(k,j)] (by simp [hi, hj, hk, hl, LivesOn])
      have e₂ : g ((i,j)::(k,l)::w) = 0 :=
        old [(i,j),(k,l)] (by simp [hi, hj, hk, hl, LivesOn])
      rw [e₁, e₂, add_zero, mul_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_left (by decide)
  have row : W x x + W x y = 0 := by
    have small (q : List Letter) (hq : LivesOn A q) : g (q ++ (i,x)::(x,j)::w) = 0 :=
      (swap q [(i,x),(x,j)]).trans (one q hq i hi j hj)
    have eq := tight _ small [] (by simp [LivesOn]) k l hk hl
    change g ([(k,x),(x,l)] ++ ([(i,x),(x,j)] ++ w)) +
      g ([(k,y),(y,l)] ++ ([(i,x),(x,j)] ++ w)) = 0 at eq
    rw [swap, swap [(k,y),(y,l)]] at eq
    exact eq
  have col : W x y + W y y = 0 := by
    have small (q : List Letter) (hq : LivesOn A q) : g (q ++ (k,y)::(y,l)::w) = 0 :=
      (swap q [(k,y),(y,l)]).trans (other q hq k hk l hl)
    exact tight _ small [] (by simp [LivesOn]) i j hi hj
  have twice : 2 * W x x = 0 := by linear_combination diag + row - col
  exact (mul_eq_zero.mp twice).resolve_left (by decide)

end Sic4.SIC
