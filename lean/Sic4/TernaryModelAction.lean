import Sic4.TernaryModel
import Sic4.ExampleWeyl

/-! Simultaneous translation of an anchor and a pair of labels.
Covariance here concerns the explicit reference array only. -/
noncomputable section
namespace Sic4.Walsh
open IsLocalRing FourierTail

private theorem fourth_switch : switch ^ 4 = 1 := by
  ext i
  fin_cases i <;> rfl

private theorem fourth_twinPerm : twinPerm ^ 4 = 1 := by
  ext i
  fin_cases i <;> rfl

private theorem commute_switch_twin : Commute switch twinPerm := by
  change switch * twinPerm = twinPerm * switch
  ext i
  fin_cases i <;> rfl

private theorem add_mod_four {σ : Equiv.Perm Label} (h : σ^4 = 1) (a b : Fin 4) :
    σ ^ (a+b).val = σ ^ a.val * σ ^ b.val := by
  rw [← pow_add,Fin.val_add,← pow_mod_orderOf σ (_ % 4),
    Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one h),pow_mod_orderOf]

theorem weylLabel_add (x y : Fin 4 × Fin 4) :
    weylLabel (x+y) = (switch ^ x.1.val * twinPerm ^ x.2.val) (weylLabel y) := by
  change (switch ^ (x.1+y.1).val * twinPerm ^ (x.2+y.2).val) 0 =
    ((switch ^ x.1.val * twinPerm ^ x.2.val) * (switch ^ y.1.val * twinPerm ^ y.2.val)) 0
  rw [add_mod_four fourth_switch,add_mod_four fourth_twinPerm,
    mul_assoc,← mul_assoc (switch ^ y.1.val),
    (commute_switch_twin.pow_pow y.1.val x.2.val).eq,mul_assoc, mul_assoc]

theorem weyl_shift_mem (x : Fin 4 × Fin 4) :
    switch ^ x.1.val * twinPerm ^ x.2.val ∈ standard.symmetryGroup := by
  have t : twinPerm ∈ standard.symmetryGroup :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ cycle_mem switch_mem)
      (Subgroup.pow_mem _ cycle_mem 2)
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ switch_mem _) (Subgroup.pow_mem _ t _)

private theorem chart_triple (S : SIC) (a u v : Label) :
    S.chartGram a u v = S.triple a u v / (if v = a then 1 else 1/5) := by
  rw [← S.overlap_reciprocal v a, SIC.triple, SIC.chartGram, Matrix.of_apply]
  have n := S.overlap_nonzero v a
  have m := S.overlap_nonzero a v
  field_simp

theorem chart_covariant {S : SIC} {σ : Equiv.Perm Label} (h : σ ∈ S.symmetryGroup)
    (a u v : Label) : S.chartGram (σ a) (σ u) (σ v) = S.chartGram a u v := by
  rw [chart_triple, chart_triple, ← (S.equivalentVia_iff_triple S σ a).mp h u v]
  simp only [Equiv.apply_eq_iff_eq]

theorem modelChart_covariant {V : ValuationSubring ℂ} {t i : ResidueField V}
    (h : ∀ a u v, Reduces V (standard.chartGram a u v) (modelChart t i a u v))
    (x u v : Fin 4 × Fin 4) :
    modelChart t i (weylLabel x) (weylLabel (x+u)) (weylLabel (x+v)) =
      modelChart t i 0 (weylLabel u) (weylLabel v) := by
  have e := h (weylLabel x) (weylLabel (x+u)) (weylLabel (x+v))
  have hx : weylLabel x = (switch ^ x.1.val * twinPerm ^ x.2.val) 0 := rfl
  rw [weylLabel_add, weylLabel_add, hx, chart_covariant (weyl_shift_mem x)] at e
  rw [weylLabel_add, weylLabel_add]
  exact e.unique (h 0 _ _)

end Sic4.Walsh
