import Sic4.ReplayMoreQueries
import Sic4.ReplayMoreMinors
import Sic4.ReplayLinearProof
import Sic4.ReplayQuerySound
import Sic4.AnchorMeasureRemaining

/-!
# One simultaneous solution for the twelve Gram differences

The predicates below concern only explicit natural numbers and the
reference tables. In particular there is no witness to choose for the
input configuration. First eliminate against the same moment function
for every request, then apply the diagonal inequalities once.
-/
namespace Sic4.Anchor.Replay
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

structure Checks : Prop where
  graph : GraphTrace.Ready GraphTrace.fixed 1090840
  determinants : Linear.Holds Roots.checkMinor 6 8194
  requests : Linear.Holds Roots.checkQuery 96 11792
  locations : ∀ b i, Queries.rowOK b i
  elimination : Linear.Holds Linear.test 0 17937
  readout : Linear.Holds Linear.finalTest 0 11792

theorem Checks.span (c : Checks) (S : SIC) :
    ∃ w, ∀ b, realGram (Data.tables S b) - realGram (Data.tables standard b) =
      Round.rowMap Data.rationalRows w b := by
  let x := Elim.moments GraphTrace.fixed.dict S
  have hz : ∀ i : Fin 8194, Elim.value x (Linear.start i.val) = 0 :=
    Roots.allMinor c.graph (Roots.minor2to6.concat c.determinants) S
  obtain ⟨w, hw⟩ := Linear.reduce_of_checks x hz c.elimination c.readout
  refine ⟨w, fun b => Matrix.ext (fun i j => ?_)⟩
  obtain ⟨lt, eq⟩ := Queries.row_sound S i j (c.locations b)
  let q : Roots.Q := ⟨Data.request b i j,lt⟩
  have five := Roots.allQuery (Roots.query32to96.concat c.requests) q
  exact eq.trans ((Roots.five_sound GraphTrace.fixed c.graph q five S).trans (hw q))

theorem Checks.classify (c : Checks) (h : Measure.Remaining) (S : SIC) :
    S.IsStandard := by
  have eq := Data.gram_of_diagonal Data.kernels S (c.span S)
    (Data.from_entries (Measure.unpack (Measure.all_columns h)))
  exact Data.standard_of_grams S (eq 0) (eq 1)

end Sic4.Anchor.Replay
