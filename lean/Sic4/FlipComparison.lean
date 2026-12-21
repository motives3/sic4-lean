import Sic4.FlipQuadratic

/-! A necessary separation on every edge for two independent inputs
with equal marked squares, when the first is nonstandard. -/
noncomputable section
namespace Sic4.SIC
open Finset
open scoped Classical
variable (S T : SIC)

/-- All oriented squares agree as soon as the marked ones do. -/
theorem squares_from_mark (a : Label)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2) (i j k : Label) :
    T.triple i j k ^ 2 = S.triple i j k ^ 2 := by
  have sq (x y) : (S.triangleRatio T a x y) ^ 2 = 1 := by
    rw [triangleRatio,div_pow,power,div_self (pow_ne_zero _ (S.triple_nz _ _ _))]
  have e : (S.triangleRatio T i j k) ^ 2 = 1 := by
    rw [triangleRatio_faces S T a,mul_pow,mul_pow,sq,sq,sq,one_mul,one_mul]
  rw [triangleRatio,div_pow] at e
  exact (div_eq_one_iff_eq (pow_ne_zero _ (S.triple_nz i j k))).mp e

/-- In particular the real-quartet test cannot distinguish two
configurations with the same marked squares. -/
theorem standard_of_squares (a : Label)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (std : S.IsStandard) : T.IsStandard := by
  obtain ⟨p,hp,r⟩ := S.standard_iff_real.mp std
  refine T.standard_iff_real.mpr ⟨p,hp,fun i j => ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
    (S.squares_from_mark T a power (p 0) (p i) (p j)) with e|e <;> simp [e,r i j]

/-- Every list contains fourteen entries on distinct triples. Differences
at the two repeated indices vanish automatically. -/
def disagreement (a b : Label) : Finset Label :=
  univ.filter fun i => T.triple a i b ≠ S.triple a i b

theorem edge_separation {a b : Label} (ns : ¬ S.IsStandard) (ab : a ≠ b)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (diff : ¬ S.EquivalentVia T 1) :
    5 ≤ (S.disagreement T a b).card ∧ (S.disagreement T a b).card ≤ 9 := by
  let G := (S.dephaseAt a).signGram
  let M := (T.dephaseAt a).signGram
  have nz (i j) : G i j ≠ 0 := (S.dephaseAt a).overlap_nonzero i j
  have formula (i j : Label) : M i j = S.triangleRatio T a i j * G i j :=
    S.dephase_triangleRatio T a i j
  have eq (i j : Label) : G i j = M i j ↔ T.triple a i j = S.triple a i j := by
    rw [formula,triangleRatio,eq_comm,← div_eq_one_iff_eq (S.triple_nz a i j)]
    exact ⟨fun e => mul_right_cancel₀ (nz i j) (e.trans (one_mul _).symm),
      fun e => by rw [e,one_mul]⟩
  have sg (i j) : M i j = G i j ∨ M i j = -G i j := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (power i j) with e|e
    · exact Or.inl ((eq _ _).mpr e).symm
    right
    rw [formula,triangleRatio,e,neg_div,div_self (S.triple_nz _ _ _),neg_one_mul]
  have col (i) : G i a = M i a := (eq _ _).mpr (by
    simp only [triple,unit,mul_one,overlap_reciprocal])
  have row (i) : G a i = M a i := (eq _ _).mpr (by
    simp only [triple,unit,one_mul,overlap_reciprocal])
  let A := univ.filter fun i => G i b ≠ M i b
  have idA : S.disagreement T a b = A := filter_congr fun i _ => (not_congr (eq i b)).symm
  have live : A.Nonempty := by
    by_contra empty
    have e (i) : G i b = M i b := by
      by_contra n
      exact empty ⟨i,mem_filter.mpr ⟨mem_univ _,n⟩⟩
    apply diff
    apply S.one_row T ab power
    intro i
    rw [← T.triple_reverse,← S.triple_reverse,(eq i b).mp (e i)]
  have nstd : ¬ (S.dephaseAt a).IsStandard := by
    rintro ⟨_,e⟩
    exact ns ⟨_,(S.dephase_equivalent a).trans e⟩
  have polar : (S.dephaseAt a).PolarPart (S.mixedColumn a b) A :=
    (S.dephaseAt a).polar_cut M (T.dephaseAt a).signGram_rank (T.dephaseAt a).unit
      (T.dephaseAt a).signGram_pair sg a col b
  rw [idA]
  have low := (S.dephaseAt a).polar_minimum nstd _ (S.mixedColumn_ne a b) polar live
  have dist := (S.dephaseAt a).flip_distance M (T.dephaseAt a).signGram_rank
    (T.dephaseAt a).unit (T.dephaseAt a).signGram_pair sg a b ab
  let B := univ.filter fun i => G i a * G i b * G a b ≠ M i a * M i b * M a b
  have same : B = A := by
    apply filter_congr
    intro i _
    change G i a * G i b * G a b ≠ M i a * M i b * M a b ↔ _
    rw [← row,← col]
    exact not_congr ((mul_left_inj' (nz a b)).trans (mul_right_inj' (nz i a)))
  change B.card = 0 ∨ (4 ≤ B.card ∧ B.card ≤ 9) at dist
  rw [same] at dist
  omega

/-- Agreement up to signs on one marked table propagates the
separation bound to each edge of the complete graph. -/
theorem every_edge_separated (a : Label) (ns : ¬ S.IsStandard)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (diff : ¬ S.EquivalentVia T 1) (i j : Label) (ij : i ≠ j) :
    5 ≤ (S.disagreement T i j).card ∧ (S.disagreement T i j).card ≤ 9 :=
  S.edge_separation T ns ij (S.squares_from_mark T a power i) diff

end Sic4.SIC
