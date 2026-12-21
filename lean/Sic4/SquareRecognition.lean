import Sic4.FlipComparison
import Sic4.AdjacentSigns
import Sic4.Classification

/-! Recognition from squared triple products at a single mark.
The same permutation acts on all three indices and may move the mark. -/

namespace Sic4.SIC

variable (S : SIC)

/-- Compare the raw squared triples at the mark and its image. -/
def preservesMarkedSquares (a : Label) (σ : Equiv.Perm Label) : Prop :=
  ∀ i j, S.triple (σ a) (σ i) (σ j) ^ 2 = S.triple a i j ^ 2

/-- Keep the orientation and the unsquared value of every triple on the edge. -/
def preservesEdgeTriples (a b : Label) (σ : Equiv.Perm Label) : Prop :=
  ∀ j, S.triple (σ a) (σ b) (σ j) = S.triple a b j

/-- Recover labelled equivalence from two exact edge lists and one matrix
of squares. The scalar converting a raw triple to a phase depends only on
which labels coincide. -/
theorem raw_adjacent_marks (T : SIC) {a b c : Label} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (rb : ∀ j, T.triple a b j = S.triple a b j)
    (rc : ∀ j, T.triple a c j = S.triple a c j) : S.EquivalentVia T 1 := by
  let d (i j : Label) := if i = j then (1 : ℂ) else (Real.sqrt 5 : ℂ)
  have phase (U : SIC) (i j : Label) :
      U.trianglePhase a i j = d a i * d i j * d j a * U.triple a i j := by
    unfold trianglePhase gramPhase d triple
    ring
  apply S.adjacent_marks T ab ac bc
  · intro i j
    simp only [phase, mul_pow, power]
  · intro j
    rw [phase, phase, rb]
  · intro j
    rw [phase, phase, rc]

private def permutedInput (σ : Equiv.Perm Label) : SIC where
  v i := S.v (σ i)
  unit i := S.unit (σ i)
  angle i j h := S.angle (σ i) (σ j) (σ.injective.ne h)

private theorem square_recognition (a : Label) (test : Equiv.Perm Label → Prop)
    (necessary : ∀ σ, (∀ i j, S.triple (σ a) (σ i) (σ j) = S.triple a i j) → test σ)
    (recover : ∀ σ, S.preservesMarkedSquares a σ → test σ →
      S.EquivalentVia (S.permutedInput σ) 1) :
    S.IsStandard ↔ ∃ σ : Equiv.Perm Label, σ ≠ 1 ∧ S.preservesMarkedSquares a σ ∧ test σ := by
  constructor
  · intro std
    obtain ⟨σ, mem, ne⟩ := S.standard_iff_nontrivial.mp std
    have eq (i j) := ((S.mem_symmetryGroup_iff_triple σ a).mp mem i j).symm
    exact ⟨σ, ne, fun i j => congrArg (· ^ 2) (eq i j), necessary σ eq⟩
  · rintro ⟨σ, ne, power, keep⟩
    apply S.standard_of_symmetry σ _ ne
    apply (S.mem_symmetryGroup_iff_triple σ a).mpr
    exact (S.equivalentVia_iff_triple (S.permutedInput σ) 1 a).mp (recover σ power keep)

/-- The two incident edges can be chosen in advance at any mark. -/
theorem standard_iff_square_pair {a b c : Label} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    S.IsStandard ↔ ∃ σ : Equiv.Perm Label, σ ≠ 1 ∧ S.preservesMarkedSquares a σ ∧
      S.preservesEdgeTriples a b σ ∧ S.preservesEdgeTriples a c σ :=
  S.square_recognition a (fun σ => S.preservesEdgeTriples a b σ ∧ S.preservesEdgeTriples a c σ)
    (fun _ eq => ⟨eq b, eq c⟩) (fun σ power keep =>
      S.raw_adjacent_marks (S.permutedInput σ) ab ac bc power keep.1 keep.2)

variable {S}

/-- A single specified list resolves the ambiguity in the squares. -/
theorem standard_iff_square_edge (S : SIC) {a b : Label} (ab : a ≠ b) :
    S.IsStandard ↔ ∃ σ : Equiv.Perm Label, σ ≠ 1 ∧ S.preservesMarkedSquares a σ ∧
      S.preservesEdgeTriples a b σ :=
  S.square_recognition a (S.preservesEdgeTriples a b) (fun _ eq => eq b)
    (fun σ power keep => S.one_row (S.permutedInput σ) ab power keep)

/-- A good incident edge lets the squares alone detect the standard class. -/
theorem standard_iff_marked_squares (S : SIC) {a b : Label}
    (ab : S.GoodEdge a b) :
    S.IsStandard ↔ ∃ σ : Equiv.Perm Label, σ ≠ 1 ∧ S.preservesMarkedSquares a σ := by
  simpa only [and_true] using S.square_recognition a (fun _ => True) (fun _ _ => trivial)
    (fun σ power _ => S.one_good_edge (S.permutedInput σ) ab power)

theorem FullSpark4.standard_iff_square_edge (_fs : S.FullSpark4) {a b : Label} (ab : a ≠ b) :
    S.IsStandard ↔ ∃ σ : Equiv.Perm Label, σ ≠ 1 ∧ S.preservesMarkedSquares a σ ∧
      S.preservesEdgeTriples a b σ :=
  S.standard_iff_square_edge ab

theorem FullSpark4.standard_iff_marked_squares (_fs : S.FullSpark4) {a b : Label}
    (ab : S.GoodEdge a b) :
    S.IsStandard ↔ ∃ σ : Equiv.Perm Label, σ ≠ 1 ∧ S.preservesMarkedSquares a σ :=
  S.standard_iff_marked_squares ab

/-- A nonidentity permutation of the square data detects the
standard class if on even one edge it changes at most four of
the fourteen distinct-triple values. -/
theorem standard_iff_edge_gap (S : SIC) (a : Label) :
    S.IsStandard ↔ ∃ σ : Equiv.Perm Label, σ ≠ 1 ∧ S.preservesMarkedSquares a σ ∧
      ∃ i j : Label, i ≠ j ∧
        let d := (Finset.univ.filter fun k =>
          S.triple (σ i) (σ k) (σ j) ≠ S.triple i k j).card
        d ≤ 4 := by
  constructor
  · intro std
    obtain ⟨σ,mem,ne⟩ := S.standard_iff_nontrivial.mp std
    have e (i k j) : S.triple (σ i) (σ k) (σ j) = S.triple i k j :=
      ((S.mem_symmetryGroup_iff_triple σ i).mp mem k j).symm
    refine ⟨σ,ne,fun i j => congrArg (· ^ 2) (e a i j),0,1,by decide,?_⟩
    simp [e]
  · rintro ⟨σ,ne,power,i,j,ij,gap⟩
    by_contra ns
    have diff : ¬ S.EquivalentVia (S.permutedInput σ) 1 := by
      intro eq
      apply ns
      apply S.standard_of_symmetry σ _ ne
      apply (S.mem_symmetryGroup_iff_triple σ a).mpr
      exact (S.equivalentVia_iff_triple (S.permutedInput σ) 1 a).mp eq
    have d := S.every_edge_separated (S.permutedInput σ) a ns power diff i j ij
    change (S.disagreement (S.permutedInput σ) i j).card ≤ 4 at gap
    omega

end Sic4.SIC
