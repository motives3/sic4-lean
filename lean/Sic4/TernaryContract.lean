import Sic4.TernaryRename
import Sic4.TernarySupport

/-! Contracting a new vertex of in- and out-degree one or two.
If all old words vanish, the surviving terms form a single orbit under
permutations fixing the old labels. Its cardinality must vanish modulo three. -/

namespace Sic4.SIC
open Finset

variable {a : Label} {g : List Letter → ZMod 3} (h : OddMoments a g)
  {A : Finset Label} (root : a ∈ A) {x : Label} (fresh : x ∉ A)
  (kill : ∀ v, LivesOn A v → g v = 0) {w : List Letter} (base : LivesOn A w)

private theorem rename_fixed (σ : Equiv.Perm Label) (fix : ∀ i ∈ A, σ i = i)
    (hw : LivesOn A w) : renameWord σ w = w := by
  induction w with
  | nil => rfl
  | cons e v ih =>
    obtain ⟨⟨hf,hs⟩,hv⟩ := livesOn_cons.mp hw
    change (σ e.1, σ e.2) :: renameWord σ v = e :: v
    rw [fix _ hf, fix _ hs, ih hv]

include h root fresh kill in
private theorem fresh_orbit (f : Label → List Letter) (old : ∀ i ∈ A, LivesOn A (f i))
    (move : ∀ σ : Equiv.Perm Label, (∀ i ∈ A, σ i = i) → renameWord σ (f x) = f (σ x))
    (zero : ∑ i, g (f i) = 0) (live : g (f x) ≠ 0) : (16 - A.card) % 3 = 0 := by
  have same (y : Label) (hy : y ∈ Aᶜ) : g (f y) = g (f x) := by
    have ny := mem_compl.mp hy
    have fix (i : Label) (hi : i ∈ A) : Equiv.swap x y i = i :=
      Equiv.swap_apply_of_ne_of_ne (fun e => fresh (e ▸ hi)) (fun e => ny (e ▸ hi))
    have eq := h.rename (Equiv.swap x y) (fix a root) (f x)
    rwa [move _ fix, Equiv.swap_apply_left] at eq
  have vanish : ∑ i ∈ A, g (f i) = 0 := sum_eq_zero fun i hi => kill _ (old i hi)
  rw [← sum_add_sum_compl A, vanish, zero_add,
    sum_congr rfl same, sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin] at zero
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp
    ((mul_eq_zero.mp zero).resolve_right live))

include h root fresh kill base in
/-- Tightness contracts a single passage through the new vertex. -/
theorem OddMoments.contract_one {i j : Label} (hi : i ∈ A) (hj : j ∈ A)
    (live : g ((i,x)::(x,j)::w) ≠ 0) : (16 - A.card) % 3 = 0 := by
  refine fresh_orbit h root fresh kill (fun u => (i,u)::(u,j)::w) ?_ ?_ ?_ live
  · intro u hu
    simp [hi, hj, hu, base]
  · intro σ fix
    change (σ i,σ x)::(σ x,σ j)::renameWord σ w = _
    rw [fix _ hi, fix _ hj, rename_fixed σ fix base]
  · rw [h.1.2.2.2.2.1, kill _ (by simp [hi, hj, base]), mul_zero]

include h root fresh kill base in
/-- The polarized second moment contracts two simultaneous passages.
Only the new vertex must be distinct from the old labels. -/
theorem OddMoments.contract_two {i j k l : Label} (hi : i ∈ A) (hj : j ∈ A)
    (hk : k ∈ A) (hl : l ∈ A)
    (live : g ((i,x)::(x,j)::(k,x)::(x,l)::w) ≠ 0) : (16 - A.card) % 3 = 0 := by
  refine fresh_orbit h root fresh kill (fun u => (i,u)::(u,j)::(k,u)::(u,l)::w)
    ?_ ?_ ?_ live
  · intro u hu
    simp [hi, hj, hk, hl, hu, base]
  · intro σ fix
    change (σ i,σ x)::(σ x,σ j)::(σ k,σ x)::(σ x,σ l)::renameWord σ w = _
    rw [fix _ hi, fix _ hj, fix _ hk, fix _ hl, rename_fixed σ fix base]
  · have eq := h.1.2.2.2.2.2.1 i j k l w
    rw [kill _ (by simp [hi, hj, hk, hl, base]), kill _ (by simp [hi, hj, hk, hl, base]),
      add_zero, mul_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by decide)

end Sic4.SIC
