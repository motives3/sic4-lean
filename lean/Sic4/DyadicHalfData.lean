import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The ten-label obstruction in the proof for cycle mean one half. -/
namespace Sic4.Dyadic
open Matrix

/-- Which labels of the seven-label complement lie on the marked side. -/
def near (i : Fin 3) : Fin 7 := ⟨i.val, by omega⟩

/-- An upper-left subarray on A, the opposite group C, and one representative
of each other group. The chosen mark a is omitted from e. The first three
positions of e comprise the other labels of A. The order of z is b,c,d. -/
structure HalfData {R F K : Type} [CommRing R] [Field F] [Field K]
    (φ : R →+* F) (f : R →+* K) (T : Matrix (Fin 16) (Fin 16) K) (q : R) where
  a : Fin 16
  e : Fin 7 → Fin 16
  z : Fin 3 → Fin 16
  distinct : Function.Injective e
  apart : ∀ i j, e (near i) ≠ z j
  center : z 1 = e 3
  markedE : ∀ i, T a (e i) = 1 ∧ T (e i) a = 1
  markedZ : ∀ i, T a (z i) = 1 ∧ T (z i) a = 1
  sq : q ^ 2 = 5
  unity : φ q = 1
  diag : ∀ i, T i i = f q
  opp : ∀ i j, i ≠ j → T i j * T j i = 1
  same : ∀ i j, ∃ t, f t = T (e i) (e j) ∧ φ t = 1
  forwards : ∀ i j, ∃ t, f t = T (e (near i)) (z j) ∧ φ t = 1
  backwards : ∀ i j, ∃ t, f t = T (z j) (e (near i)) ∧ φ t = 1
  u : F
  t : F
  v : F
  nu : u ≠ 0
  nv : v ≠ 0
  /-- Values on the three representatives after scaling rows b,c by two. -/
  pivot : ∀ i j : Fin 3, ∃ y,
    f y = f (![2,2,1] i) * T (z i) (z j) ∧
    φ y = !![0,u,t; 0,0,v; 0,0,1] i j
  /-- All columns of C have the same scaled residue as c at b,c,d. -/
  far : ∀ (i : Fin 3) (j : Fin 7), 3 ≤ j.val → ∃ y,
    f y = f (![2,2,1] i) * T (z i) (e j) ∧ φ y = ![u,0,0] i

/-- The excluded pattern is expressed on the original rank-four array.
There is no divided matrix, factorization, or nonvanishing sum in this input. -/
def HalfExcluded : Prop :=
  ∀ {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)] [Field F]
    [CharP F 2] [Field K] (φ : R →+* F) (f : R →+* K),
    (∀ x, φ x = 0 → (2:R) ∣ x) → (∀ x, φ x ≠ 0 → IsUnit x) →
    Function.Injective f → (∀ a b : R, a ∣ b ∨ b ∣ a) →
    ∀ (T : Matrix (Fin 16) (Fin 16) K) (q : R), T.rank ≤ 4 → HalfData φ f T q → False

end Sic4.Dyadic
