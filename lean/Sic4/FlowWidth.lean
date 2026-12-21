import Sic4.TernaryDivisors
import Sic4.TernaryConcentration
import Mathlib.Data.Complex.Basic

/-! A short complex word on twice the set of six-label injections. -/
namespace Sic4.Flow
open Finset Sic4.SIC

/-- A nonzero weighted moment admits a short witness with a bounded
divisor box. Reversed columns need only have constant nonzero product. -/
theorem short {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]
    (c : I → ℂ) (P : I → E → ℂ) (sz : Fintype.card I ≤ 11531520)
    (b : E → ℕ) (cap : ∀ e, b e ≤ 560)
    (hb : ∀ e, (Set.range (fun i => P i e)).ncard ≤ 2*b e + 1)
    (rev : E → E)
    (pair : ∀ e, ∃ d : ℂ, d ≠ 0 ∧ ∀ i, P i e * P i (rev e) = d)
    (fixed : ∀ e, rev e = e → b e = 0)
    (nz : ∃ w : List E, (∑ i, c i * (w.map (P i)).prod) ≠ 0) :
    ∃ w : List E, (∑ i, c i * (w.map (P i)).prod) ≠ 0 ∧ w.length ≤ 1155 ∧
      (∀ e, w.count e ≤ b e) ∧ (∀ e, w.count e = 0 ∨ w.count (rev e) = 0) ∧
      (∏ e, (w.count e + 1)) ≤ 11531520 := by
  let V : ValuationSubring ℂ := ⊤
  have hp (i : I) (e : E) : P i e ∈ V := ValuationSubring.mem_top _
  obtain ⟨w,box,mx,least⟩ := divisor_maximum V c P hp nz
  obtain ⟨cut,side⟩ := balanced_of_shortest V c P hp b hb rev (by
    intro e
    obtain ⟨d,nd,hd⟩ := pair e
    exact ⟨d, ValuationSubring.mem_top _, ValuationSubring.mem_top _, nd, hd⟩) fixed w least
  have budget := box.trans sz
  refine ⟨w,?_,?_,cut,side,budget⟩
  · intro h
    obtain ⟨u,nu⟩ := nz
    obtain ⟨x,hx⟩ := (V.valuation_le_iff _ _).mp (mx u)
    rw [h,mul_zero] at hx
    exact nu hx.symm
  · obtain ⟨k,r,hr,h,lo⟩ := divisor_concentration (fun e => w.count e)
      (by decide : 0 < 560) (fun e => (cut e).trans (cap e)) univ
    rw [← sum_counts w,h]
    have bound := lo.trans budget
    have hk : k < 3 := by
      by_contra! h3
      have le := (Nat.pow_le_pow_right (by decide : 0 < 561) h3).trans
        ((Nat.le_mul_of_pos_right _ (Nat.succ_pos r)).trans bound)
      exact (by decide : ¬ 561^3 ≤ 11531520) le
    by_cases eq : k = 2
    · subst k
      have lt : r < 36 := by
        by_contra! h36
        have le := (Nat.mul_le_mul_left (561^2) (Nat.succ_le_succ h36)).trans bound
        exact (by decide : ¬ 561^2 * 37 ≤ 11531520) le
      omega
    · omega

end Sic4.Flow
