import Sic4.SixTest
import Sic4.SixJacRows

/-! A nonzero six-row determinant always yields a choice of six rays
whose residual determinants are not all equal. -/
noncomputable section
namespace Sic4.Six
open Finset Matrix

private theorem conflict (D : Label → Label → ℂ) (i l : Label)
    (nz : D l i ≠ 0) (diag : ∀ a, D a a = 0)
    (sums : ∀ j, (∑ k, D k j) = 0)
    (off : ∀ j, D j i ≠ 0 → ∀ k, k ≠ i → k ≠ j → D k i = D k j)
    (same : ∀ j, D j i ≠ 0 → D i j = D i l) : False := by
  classical
  have step (j : Label) (hj : D j i ≠ 0) : D j i = D i j := by
    have ne : j ≠ i := by rintro rfl; exact hj (diag _)
    have h (k : Label) : D k i + (if k = i then D i j else 0) =
        D k j + (if k = j then D j i else 0) := by
      by_cases ki : k = i
      · subst k; rw [diag, if_pos rfl, if_neg ne.symm, zero_add, add_zero]
      by_cases kj : k = j
      · subst k; rw [diag, if_pos rfl, if_neg ne, zero_add, add_zero]
      rw [if_neg ki,if_neg kj,off j hj k ki kj]
    have z := sum_congr (s₁ := (univ : Finset Label)) rfl (fun k _ => h k)
    simpa only [sum_add_distrib, sums, sum_ite_eq', mem_univ, if_true, zero_add] using z.symm
  let B := univ.filter (fun j => D j i ≠ 0)
  have nn : B.Nonempty := ⟨l,mem_filter.mpr ⟨mem_univ _,nz⟩⟩
  have f : (∑ j, D j i) = ∑ _j ∈ B, D l i := by
    rw [← sum_filter_of_ne (s := univ) (p := fun j => D j i ≠ 0) (fun _ _ h => h)]
    refine sum_congr rfl fun j hj => ?_
    have h := (mem_filter.mp hj).2
    exact (step j h).trans ((same j h).trans (step l nz).symm)
  rw [sums,sum_const,nsmul_eq_mul] at f
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr nn).ne') nz f.symm

/-- Only one slot has to change to obtain unequal values. -/
theorem vary_one (S : SIC) (t : I → Label) (i : Label)
    (start : jac (measure S t) (S.v i) ≠ 0)
    (u : I) (ur : u ≠ r) (us : u ≠ s) :
    ∃ k a b : Label, away (Function.update t u k) a ∧ away (Function.update t u k) b ∧
      jac (measure S (Function.update t u k)) (S.v a) ≠
      jac (measure S (Function.update t u k)) (S.v b) := by
  by_contra! constant
  let D (k j : Label) := jac (measure S (Function.update t u k)) (S.v j)
  let free (a : Label) := ∀ j, j ≠ r → j ≠ s → j ≠ u → a ≠ t j
  have diag (k : Label) : D k k = 0 := by
    apply jac_hit
    intro h
    exact h u ur us (by simp)
  have first : away t i := Classical.byContradiction fun h => start (jac_hit S t i h)
  have fresh (j : Label) (hj : D j i ≠ 0) : free j := by
    intro m mr ms mu eq
    have inj := active_injective S (Function.update t u j) i hj
    exact mu (inj ((mem_slots m).mpr ⟨mr,ms⟩) ((mem_slots u).mpr ⟨ur,us⟩)
      (by rw [Function.update_of_ne mu,Function.update_self,eq]))
  have keep (j k : Label) (f : free j) (ne : k ≠ j) : away (Function.update t u k) j := by
    intro m mr ms
    by_cases mu : m = u
    · subst m; simpa using ne.symm
    rw [Function.update_of_ne mu]
    exact f m mr ms mu
  have nz : D (t u) i ≠ 0 := by simpa only [D,Function.update_eq_self] using start
  apply conflict D i (t u) nz diag (fun j => jac_sum S t j u ur us)
  · intro j hj k ki kj
    exact constant k i j (keep i k (fun m mr ms _ => first m mr ms) ki)
      (keep j k (fresh j hj) kj)
  · intro j hj
    have ne : i ≠ j := by rintro rfl; exact hj (diag _)
    exact constant i j (t u) (keep j i (fresh j hj) ne)
      (keep _ i (fresh _ nz) (first u ur us))

end Sic4.Six
