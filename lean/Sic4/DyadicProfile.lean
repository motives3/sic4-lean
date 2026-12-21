import Sic4.DyadicTriangle
import Mathlib.Tactic.FinCases

/-! The precise profile condition sufficient to raise a pole to order three. -/
namespace Sic4.Dyadic

/-- Under a cap of two on triangle weights, a quadrangle of weight four
has three further labels with common residue-one contacts at its first
vertex. This predicate names the geometric input. -/
def QuartetProfiles {R F K : Type} [CommRing R] [Field F] [Field K]
    (φ : R →+* F) (f : R →+* K) (T : Matrix (Fin 16) (Fin 16) K)
    (w : Fin 16 → Fin 16 → ℤ) : Prop :=
  (∀ i j k, chordTriangle w i j k ≤ 2) →
  ∀ a b c d, chordQuad w a b c d = 4 →
  ∃ e : Fin 3 → Fin 16, Function.Injective e ∧ (∀ i, a ≠ e i) ∧
    (∀ i j, e i ≠ ![b,c,d] j) ∧
    ∀ i j, ∃ t, f t = T a (e i) * T (e i) (![b,c,d] j) * T (![b,c,d] j) a ∧ φ t = 1

/-- From a large cycle and the quartet profile condition, the exponent
in the triangle alternative is at least three. -/
theorem order_three_of_profiles
    {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
    [Field F] [CharP F 2] [Field K]
    (φ : R →+* F) (f : R →+* K)
    (ker : ∀ x, φ x = 0 → (2:R) ∣ x) (units : ∀ x, φ x ≠ 0 → IsUnit x)
    (inj : Function.Injective f) (T : Matrix (Fin 16) (Fin 16) K)
    (q : R) (sq : q ^ 2 = 5)
    (rank : T.rank ≤ 4) (diag : ∀ i, T i i = f q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (w : Fin 16 → Fin 16 → ℤ) (skew : ∀ i j, w i j = -w j i)
    (high : (∃ i j k, 3 ≤ chordTriangle w i j k) ∨ (∃ i j k l, 4 ≤ chordQuad w i j k l))
    (pole : ∀ a i j, chordTriangle w a i j = 2 →
      ∃ t, f t = f 4 * (T a i * T i j * T j a) ∧ φ t ≠ 0)
    (profile : QuartetProfiles φ f T w) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ 3 ≤ chordTriangle w a b c := by
  by_contra hn
  have cap := chord_triangle_bound skew (fun i j k ij jk ik =>
    show chordTriangle w i j k ≤ 2 from by
      by_contra h
      exact hn ⟨i,j,k,ij,jk,ik,by omega⟩)
  obtain ⟨⟨a,b,c,d,eq,ab,ac,ad,bc,bd,cd⟩,_⟩ := chord_reduction w skew cap high
  obtain ⟨e,ie,ae,apart,contact⟩ := profile cap a b c d eq
  let z : Fin 3 → Fin 16 := ![b,c,d]
  have az : ∀ i, a ≠ z i := by
    intro i
    fin_cases i <;> simp [z,ab,ac,ad]
  have iz : Function.Injective z := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [z,bc,bd,cd,bc.symm,bd.symm,cd.symm]
  obtain ⟨abc,_,cda,dab⟩ := chord_quad_faces skew cap eq
  have acd : chordTriangle w a c d = 2 := by
    unfold chordTriangle at *
    omega
  have abd : chordTriangle w a b d = 2 := by
    unfold chordTriangle at *
    omega
  apply order_two_obstruction φ f ker units inj T q sq rank diag opp
    a e z ie iz ae az apart contact
  intro i j ij
  apply pole
  fin_cases i <;> fin_cases j <;> first | exact abc | exact acd | exact abd | exact False.elim (by revert ij; decide)

end Sic4.Dyadic
