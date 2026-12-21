import Sic4.TernaryBlock
import Mathlib.Algebra.CharP.Defs

/-! Affine coordinates on a pair of adjacent triples in characteristic three. -/

namespace Sic4.Ternary

open FourierPair Matrix
open scoped Matrix

variable {F : Type} [Field F] {q : Bool → F} {h : F}

private def first (a : Idx → F) (r : Bool) : F :=
  ∑ i : Fin 3, (i.val : F) * a (r,i)

private theorem col_eval (q : Bool → F) (h : F) (a : Idx → F) (r : Bool) (i : Fin 3) :
    (pair q h *ᵥ a) (r,i) =
      blockSum a r - q r * first a r + cross h r * blockSum a (!r) +
        q r * blockSum a r * (i.val : F) := by
  change (∑ j : Bool × Fin 3, pair q h (r,i) j * a j) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases r <;> simp [pair, H, blockSum, first, Fin.sum_univ_succ] <;> ring

private theorem row_eval (q : Bool → F) (h : F) (b : Idx → F) (r : Bool) (i : Fin 3) :
    (b ᵥ* pair q h) (r,i) =
      blockSum b r + q r * first b r + cross h (!r) * blockSum b (!r) +
        (-(q r * blockSum b r)) * (i.val : F) := by
  change (∑ j : Bool × Fin 3, b j * pair q h j (r,i)) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases r <;> simp [pair, H, blockSum, first, Fin.sum_univ_succ] <;> ring

private theorem q_ne (hq : ∀ r, q r ^ 2 = -1) (r : Bool) : q r ≠ 0 := by
  intro z
  have e := hq r
  simp [z] at e

variable [CharP F 3]

private theorem cross_ne (hh : h ≠ 0) (r : Bool) : cross h r ≠ 0 := by
  have five : (5 : F) ≠ 0 := by
    have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
    intro z
    apply (one_ne_zero : (1 : F) ≠ 0)
    linear_combination 2 * h3 - z
  cases r
  · exact div_ne_zero one_ne_zero (mul_ne_zero five hh)
  · exact hh

/-- In each block use the first two sites, with the columns weighted by
the link to the other block. Their sums and first moments recover both coefficients. -/
theorem pair_rank (hq : ∀ r, q r ^ 2 = -1) (hh : h ≠ 0) : 4 ≤ (pair q h).rank := by
  let T : Matrix Idx (Bool × Bool) F := Matrix.of fun i j =>
    if i = (j.1, if j.2 then 1 else 0) then cross h j.1 else 0
  have inj : Function.Injective (pair q h * T).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [Matrix.mulVecLin_apply, ← mulVec_mulVec] at hx
    let a := T *ᵥ x
    have es (r : Bool) : blockSum a r = cross h r * (x (r,false) + x (r,true)) := by
      cases r <;> simp [blockSum, a, T, mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_succ] <;> ring
    have ef (r : Bool) : first a r = cross h r * x (r,true) := by
      cases r <;> simp [first, a, T, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ]
    have ev (r : Bool) (i : Fin 3) := (col_eval q h a r i).symm.trans (congrFun hx (r,i))
    have van (r : Bool) : blockSum a r = 0 := by
      have e := ev r 1
      have f := ev r 0
      simp only [Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, Pi.zero_apply] at e f
      exact (mul_eq_zero.mp (show q r * blockSum a r = 0 by linear_combination e - f)).resolve_left
        (q_ne hq r)
    funext p
    rcases p with ⟨r,t⟩
    have e := ev r 0
    simp only [van, ef, mul_zero, zero_mul, zero_add, sub_eq_add_neg, add_zero, Pi.zero_apply,
      neg_eq_zero] at e
    have t0 := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (q_ne hq r))).resolve_left
      (cross_ne hh r)
    cases t
    · have f := van r
      rw [es, t0, add_zero] at f
      exact (mul_eq_zero.mp f).resolve_left (cross_ne hh r)
    · exact t0
  apply le_trans _ (rank_mul_le_left (pair q h) T)
  rw [Matrix.rank, LinearMap.finrank_range_of_inj inj, Module.finrank_pi]
  simp

/-- A constant product of affine functions on three sites has zero
quadratic coefficient. -/
private theorem slopes {A B C D w : F}
    (p : ∀ i : Fin 3, (A + B * i.val) * (C + D * i.val) = w) :
    B = 0 ∨ D = 0 := by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have h2 : (2 : F) ≠ 0 := by
    intro z
    apply (one_ne_zero : (1 : F) ≠ 0)
    linear_combination h3 - z
  have a := p 0
  have b := p 1
  have c := p 2
  norm_num at a b c
  have z : 2 * (B * D) = 0 := by linear_combination c - 2 * b + a
  exact mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left h2)

omit [CharP F 3] in
private theorem occupied {x : Idx → F} (xn : x ≠ 0) : ∃ r i, x (r,i) ≠ 0 := by
  by_contra! z
  exact xn (funext fun ⟨r,i⟩ => z r i)

/-- Every rescaled exterior label gives a nonzero constant column or
row on one of the two adjacent triples. -/
theorem some_constant {a b x y : Idx → F} {w : F}
    (hq : ∀ r, q r ^ 2 = -1) (hh : h ≠ 0)
    (ha : pair q h *ᵥ a = x) (hb : b ᵥ* pair q h = y)
    (xn : x ≠ 0) (yn : y ≠ 0)
    (pr : ∀ i, x i * y i = w) (dot : y ⬝ᵥ a = 5 * w) :
    ∃ r : Bool, (∃ c : F, c ≠ 0 ∧ ∀ i, x (r,i) = c) ∨
      (∃ c : F, c ≠ 0 ∧ ∀ i, y (r,i) = c) := by
  have xe (r) (i : Fin 3) : x (r,i) = x (r,0) + q r * blockSum a r * (i.val : F) := by
    rw [← ha, col_eval, col_eval]
    simp
  have ye (r) (i : Fin 3) : y (r,i) = y (r,0) + (-(q r * blockSum b r)) * (i.val : F) := by
    rw [← hb, row_eval, row_eval]
    simp
  have split (r : Bool) : blockSum a r = 0 ∨ blockSum b r = 0 := by
    have p (i : Fin 3) := pr (r,i)
    have z := slopes (A := x (r,0)) (B := q r * blockSum a r)
      (C := y (r,0)) (D := -(q r * blockSum b r)) (w := w) (fun i => by
        rw [← xe, ← ye]; exact p i)
    simpa [q_ne hq r] using z
  by_contra no
  -- If no constant is nonzero, a vanishing slope kills the entire block.
  have xzero (r) (z : blockSum a r = 0) (i) : x (r,i) = 0 := by
    by_contra e
    exact no ⟨r, .inl ⟨_, e, fun j => by rw [xe r j, xe r i]; simp [z]⟩⟩
  have yzero (r) (z : blockSum b r = 0) (i) : y (r,i) = 0 := by
    by_contra e
    exact no ⟨r, .inr ⟨_, e, fun j => by rw [ye r j, ye r i]; simp [z]⟩⟩
  obtain ⟨r,i,hi⟩ := occupied xn
  obtain ⟨t,j,hj⟩ := occupied yn
  have an : blockSum a r ≠ 0 := fun z => hi (xzero r z i)
  have bn : blockSum b t ≠ 0 := fun z => hj (yzero t z j)
  have az := (split t).resolve_right bn
  have bz := (split r).resolve_left an
  have opp : (!t) = r :=
    (show ∀ t r : Bool, t ≠ r → (!t) = r by decide) t r (fun e => an (e ▸ az))
  have w0 : w = 0 := by rw [← pr (r,i), yzero r bz, mul_zero]
  -- On the block occupied by y the cross term forces a nonzero first moment of a.
  have fn : first a t ≠ 0 := by
    intro z
    have bad := xzero t az 0
    rw [← ha, col_eval, opp, az, z] at bad
    exact mul_ne_zero (cross_ne hh t) an (by simpa using bad)
  have dy : (∑ k : Fin 3, y (r,k) * a (r,k)) = 0 := by simp [yzero r bz]
  have dt : (∑ k : Fin 3, y (t,k) * a (t,k)) = 0 := by
    rw [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, w0, mul_zero] at dot
    rw [← opp] at dy
    cases t <;> simp only [Bool.not_true, Bool.not_false] at dy <;> simpa [dy] using dot
  have expansion : y (t,0) * blockSum a t + (-(q t * blockSum b t)) * first a t = 0 := by
    rw [← dt, blockSum, first, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [ye t k]
    ring
  rw [az, mul_zero, zero_add] at expansion
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (q_ne hq t) bn)) fn expansion

end Sic4.Ternary
