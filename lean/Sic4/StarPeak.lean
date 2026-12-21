import Sic4.LinkScore

/-! A cubic with a unique maximum on the interval of real link values. -/

namespace Sic4.Link
open Finset

noncomputable def peak (t : ℝ) : ℝ := t^3 - g*t

theorem peak_top : peak 1 = 1-g := by simp [peak]

theorem peak_eq {t : ℝ} (le : t ≤ 1) :
    peak t ≤ peak 1 ∧ (peak t = peak 1 → t = 1) := by
  have pos : 0 < t^2 + t + 1 - g := by
    have hg : g < 3/4 := by nlinarith [g_sq, sq_nonneg (g - 3/4)]
    nlinarith [sq_nonneg (t + 1/2)]
  have fac : peak 1 - peak t = (1-t) * (t^2 + t + 1 - g) := by
    unfold peak
    ring
  refine ⟨sub_nonneg.mp (fac.symm ▸ mul_nonneg (sub_nonneg.mpr le) pos.le), ?_⟩
  intro eq
  have h := mul_eq_zero.mp (fac.symm.trans (sub_eq_zero.mpr eq.symm))
  exact (sub_eq_zero.mp (h.resolve_right pos.ne')).symm

theorem peak_quartet {S : SIC} {a : Label} {A : Finset Label}
    (sub : ∀ b ∈ A, a ≠ b) (cnt : A.card = 3)
    (hit : ∀ b ∈ A, (∑ k ∈ A.erase b, peak (x S a b k)) = 2 * peak 1) :
    S.IsStandard := by
  have pair (b c : Label) (hb : b ∈ A) (hc : c ∈ A) (bc : b ≠ c) :
      x S a b c = 1 := by
    have le (i : Label) (hi : i ∈ A.erase b) :=
      peak_eq (below_one S a b i (sub b hb) (sub i (mem_erase.mp hi).2)
        (mem_erase.mp hi).1.symm)
    have z : ∑ i ∈ A.erase b, (peak 1 - peak (x S a b i)) = 0 := by
      rw [sum_sub_distrib, hit b hb, sum_const, card_erase_of_mem hb, cnt]
      norm_num
    have hc' := mem_erase.mpr ⟨bc.symm,hc⟩
    exact (le c hc').2 (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun i hi => sub_nonneg.mpr (le i hi).1)).mp z c hc')).symm
  obtain ⟨b,c,k,bc,bk,ck,rfl⟩ := card_eq_three.mp cnt
  have hb : b ∈ ({b,c,k} : Finset Label) := by simp
  have hc : c ∈ ({b,c,k} : Finset Label) := by simp
  have hk : k ∈ ({b,c,k} : Finset Label) := by simp
  have ab := sub b hb
  have ac := sub c hc
  have ak := sub k hk
  have h := pair b c hb hc bc
  have u := pair b k hb hk bk
  have w := (x_swap_left S c a k).trans (pair c k hc hk ck)
  apply standard_fan S a b c k ak bk ck ab ac bc h u _ w
  have fan := fan_prod S a b c k ak bk ck ab ac bc h
  rw [phase_one S a b k ab ak bk u, phase_one S c a k ac.symm ck ak w,
    one_mul, mul_one] at fan
  rw [x, fan, Complex.one_re]

end Sic4.Link
