import Sic4.AnchorEvaluation
import Sic4.AnchorData
import Sic4.AnchorMinors

/-! The three inverse witnesses apply to the actual diagrams evaluated
on the seventy representatives. These checks reduce in the Lean kernel. -/
namespace Sic4.Anchor.Data

set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

theorem full0 : Independent neutral join0.src := by
  refine Finite.rank_of_checks _ _ inverse0 columns0 valid0 ?_
  decide +kernel

theorem full1 : Independent (Diagram.swap ∘ charged) join1.src := by
  refine Finite.rank_of_checks _ _ inverse1 columns1 valid1 ?_
  decide +kernel

theorem full2 : Independent charged join2.src := by
  refine Finite.rank_of_checks _ _ inverse2 columns2 valid2 ?_
  decide +kernel

theorem standard_of_grams (S : SIC) (h : Agreement neutral S) (k : Agreement charged S) :
    S.IsStandard :=
  from_two_grams full0 full1 full2 S h k

end Sic4.Anchor.Data
