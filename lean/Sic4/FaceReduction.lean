import Sic4.FaceFive
import Sic4.IotaDichotomy
import Sic4.SquareReference
import Sic4.SquareRecognition

/-! Interface to the remaining signed five-set exclusion. The reduction
and the reference case have no extra hypotheses. In the consequences
below, the exclusion is an explicit premise. -/
namespace Sic4.SIC
open TwoGraph

variable (S T : SIC)

/-- All edges have intermediate negative degree and some five labels
have constant triangle sign. -/
def FiveObstruction : Prop :=
  (∀ i j, i ≠ j → 5 ≤ (S.disagreement T i j).card ∧ (S.disagreement T i j).card ≤ 9) ∧
  ∃ b : Bool, ∃ A : Finset Label, A.card = 5 ∧ Mono (S.faceColor T) b A

theorem marked_square_alternative (a : Label)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2) :
    S.EquivalentVia T 1 ∨ (¬ S.IsStandard ∧ S.FiveObstruction T) := by
  by_cases eq : S.EquivalentVia T 1
  · exact Or.inl eq
  have ns : ¬ S.IsStandard := fun std => eq (S.labelled_standard_squares T std a power)
  exact Or.inr ⟨ns, S.every_edge_separated T a ns power eq,
    S.squares_homogeneous_five T a power⟩

/-- The outstanding hypothesis in the formal reduction. -/
def NoFiveObstruction : Prop :=
  ∀ U : SIC, S.TriangleSigns U → ¬ S.FiveObstruction U

theorem labelled_of_five_exclusion (h : S.NoFiveObstruction) (a : Label)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2) :
    S.EquivalentVia T 1 :=
  (S.marked_square_alternative T a power).resolve_right fun q =>
    h T (S.signs_of_marked_squares T a power) q.2

theorem field_of_five_exclusion (h : S.NoFiveObstruction) (a : Label) :
    S.squaredMark a = S.orientedField := by
  by_contra proper
  obtain ⟨U,ne,power,_⟩ := S.two_square_classes a proper
  exact ne (S.labelled_of_five_exclusion U h a power)

theorem edges_of_five_exclusion (h : S.NoFiveObstruction) :
    S.orientedField = S.edgeProductField ∨
      (Complex.I ∉ S.edgeProductField ∧ Complex.I ∈ S.orientedField ∧
        S.edgeExtension = IntermediateField.adjoin S.edgeProductField ({Complex.I} : Set ℂ) ∧
        Module.finrank S.edgeProductField S.edgeExtension = 2) :=
  S.edge_field_dichotomy (a := 0) (.inl (S.field_of_five_exclusion h 0))

theorem symmetry_of_five_exclusion (h : S.NoFiveObstruction) (a : Label)
    (σ : Equiv.Perm Label) : σ ∈ S.symmetryGroup ↔ S.preservesMarkedSquares a σ := by
  constructor
  · intro mem i j
    exact congrArg (· ^ 2) ((S.mem_symmetryGroup_iff_triple σ a).mp mem i j).symm
  · intro power
    let U : SIC := {
      v := fun i => S.v (σ i)
      unit := fun i => S.unit (σ i)
      angle := fun i j ne => S.angle (σ i) (σ j) (σ.injective.ne ne) }
    exact (S.mem_symmetryGroup_iff_triple σ a).mpr
      ((S.equivalentVia_iff_triple U 1 a).mp (S.labelled_of_five_exclusion U h a power))

theorem standard_of_five_exclusion (h : S.NoFiveObstruction) (a : Label) :
    S.IsStandard ↔ ∃ σ : Equiv.Perm Label, σ ≠ 1 ∧ S.preservesMarkedSquares a σ := by
  simp only [S.standard_iff_nontrivial, S.symmetry_of_five_exclusion h a, and_comm]

end Sic4.SIC
