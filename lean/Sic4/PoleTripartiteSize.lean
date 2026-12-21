import Sic4.PoleThreeBlocks
import Sic4.PoleMoments
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

namespace Sic4.PolePartition

open Matrix
open scoped Classical

variable {ι F : Type} [Field F] [NeZero (2 : F)] [Fintype ι]
    {N : Matrix ι ι F} {A B C : Set ι}

/-- A nonzero minor between two consecutive classes forces at least five
labels in each. Fixing a label of the third class preserves the minor
up to nonzero factors in both families of two-step products. -/
theorem tripartite_size (m : Moments N Set.univ) (c : C.Nonempty)
    (bc : Rectangle N B C) (ca : Rectangle N C A) (ab : ¬Flat N A B)
    (abc : Localizes N Set.univ A B C) (cab : Localizes N Set.univ C A B) :
    5 ≤ Fintype.card A ∧ 5 ≤ Fintype.card B := by
  have bound {U V W : Set ι} (h : Localizes N Set.univ U V W)
      (x x' : U) (y y' : W) (s t : V)
      (hne : (N x s * N s y) * (N x' t * N t y') ≠
        (N x' s * N s y') * (N x t * N t y)) : 5 ≤ Fintype.card V := by
    let r : Fin 2 → U := ![x,x']
    let q : Fin 2 → W := ![y,y']
    let T (j : V) : Matrix (Fin 2) (Fin 2) F := fun i k => N (r i) j * N j (q k)
    have index (f : ι → F) : (∑ j ∈ V.toFinset, f j) = ∑ j : V, f j :=
      Finset.sum_subtype V.toFinset (fun _ => Set.mem_toFinset) f
    have van : PoleMoments.Vanishing F T := by
      apply PoleMoments.of_entries
      · intro i k
        have first := (h.transfer m (r i).property (q k).property).1
        rw [index] at first
        exact first
      · intro i k a b
        have second := (h.restrict (r i).property (q k).property
          (fun j => N (r a) j * N j (q b))).trans (m.2 _ _ _ _)
        rw [index] at second
        exact second
    obtain ⟨size,eq⟩ := PoleMoments.size_bounds van
    by_contra small
    have low : Module.finrank F (Submodule.span F (Set.range T)) ≤ 1 := by
      by_contra! hi
      have z := eq (by omega)
      have four : Fintype.card V = 4 := by omega
      rw [four,Nat.cast_ofNat,show (4 : F) = 2*2 by ring] at z
      exact mul_ne_zero (NeZero.ne _) (NeZero.ne _) z
    obtain ⟨v,hv⟩ := finrank_le_one_iff.mp low
    have prop (j : V) : ∃ a : F, a • v.val = T j := by
      obtain ⟨a,ha⟩ := hv ⟨T j, Submodule.subset_span (Set.mem_range_self j)⟩
      exact ⟨a, congrArg Subtype.val ha⟩
    obtain ⟨a,ha⟩ := prop s
    obtain ⟨b,hb⟩ := prop t
    apply hne
    change T s 0 0 * T t 1 1 = T s 1 1 * T t 0 0
    rw [← ha, ← hb]
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  obtain ⟨z,hz⟩ := c
  unfold Flat at ab
  push_neg at ab
  obtain ⟨i,hi,j,hj,x,hx,y,hy,ne⟩ := ab
  constructor
  · apply bound cab ⟨z,hz⟩ ⟨z,hz⟩ ⟨x,hx⟩ ⟨y,hy⟩ ⟨i,hi⟩ ⟨j,hj⟩
    intro e
    apply ne
    apply mul_left_cancel₀ (mul_ne_zero (ca.2 hz hi) (ca.2 hz hj))
    rw [mul_mul_mul_comm (N z i) (N z j), mul_mul_mul_comm (N z i) (N z j)]
    exact e
  · apply bound abc ⟨i,hi⟩ ⟨j,hj⟩ ⟨z,hz⟩ ⟨z,hz⟩ ⟨x,hx⟩ ⟨y,hy⟩
    intro e
    apply ne
    apply mul_right_cancel₀ (mul_ne_zero (bc.2 hx hz) (bc.2 hy hz))
    rw [mul_comm (N i y) (N j x), mul_mul_mul_comm (N i x), mul_mul_mul_comm (N j x)]
    exact e

end Sic4.PolePartition
