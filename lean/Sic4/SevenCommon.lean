import Sic4.SevenLift
import Sic4.SevenFill
import Sic4.SevenIdentify

/-! Seven common rays determine a completion under four-column independence. -/
noncomputable section
namespace Sic4.Seven
open Finset Matrix

theorem third_equal (S T : SIC) (fs : S.FullSpark4) (h : 7 ≤ (S.common T).card)
    (a b c u v w : Vec) : Q S T (lin a * lin b * lin c) (lin u * lin v * lin w) = 0 := by
  apply fill_triples S (S.common T) (by omega)
    (fun g => Q S T (lin a * lin b * lin c) g = 0)
    (fill S T fs (lin a * lin b * lin c)) _ u v w
  intro J sub hj
  change Q S T _ (mon S J) = 0
  rw [reverse, silent_all S T fs h J sub hj a b c, star_zero]

theorem seven_common (S T : SIC) (fs : S.FullSpark4) (h : 7 ≤ (S.common T).card) :
    ∃ σ : Equiv.Perm Label, ∀ i, S.P i = T.P (σ i) := by
  apply identify
  intro z
  have e := third_equal S T fs h z z z z z z
  unfold Q at e
  simpa only [Pi.mul_apply,lin,pow_succ,pow_zero,one_mul] using sub_eq_zero.mp e

end Sic4.Seven
