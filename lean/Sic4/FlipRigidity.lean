import Sic4.FlipCount
import Sic4.FlipStrict

/-! The two common columns, together with the angles, already
exclude a nonidentity sign change. -/
namespace Sic4.SIC
open Matrix
open scoped Classical

/-- Two unchanged Gram rows suffice. The second matrix need only
satisfy the rank and reciprocal conditions and agree up to signs. -/
theorem SignPair.rigid {S : SIC} {T : Matrix Label Label ℂ} {a b : Label}
    (h : SignPair S T a b) : S.signGram = T := by
  by_contra diff
  exact (h.strict_energy (h.at_least_five diff)).not_ge (h.many_changes diff)

end Sic4.SIC
