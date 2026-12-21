import Sic4.DyadicHalfData
import Sic4.DyadicMarkedRank
import Sic4.DyadicInterpolate
import Sic4.DyadicDivide
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp

/-! Interpolating the two kinds of columns in a marked ten-label array. -/
namespace Sic4.Dyadic
open Matrix Finset

variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K]
  {φ : R →+* F} {f : R →+* K} {T : Matrix (Fin 16) (Fin 16) K} {q : R}

omit [CharP F 2] [IsDomain R] [NeZero (2:R)] in
private theorem mark_ne (h : HalfData φ f T q) (inj : Function.Injective f) : f q ≠ 0 := by
  intro e
  have z : q = 0 := inj (e.trans (map_zero f).symm)
  exact one_ne_zero (α := F) (h.unity.symm.trans (by rw [z,map_zero]))

omit [CharP F 2] in
/-- Eliminate a single mark, divide by two in the field and descend the
three-coordinate factorization integrally by total divisibility. -/
theorem half_factor (h : HalfData φ f T q) (inj : Function.Injective f)
    (comp : ∀ a b : R, a ∣ b ∨ b ∣ a) (rk : T.rank ≤ 4)
    (G : Matrix (Fin 7) (Fin 7) R)
    (g : ∀ i j, f (2 * G i j) = f q * T (h.e i) (h.e j) - 1) :
    ∃ U : Matrix (Fin 7) (Fin 3) R, ∃ V : Matrix (Fin 3) (Fin 7) R, G = U * V := by
  have n2 : f 2 ≠ 0 := fun hh =>
    (show (2 : R) ≠ 0 from two_ne_zero) (inj (hh.trans (map_zero f).symm))
  apply integral_factor f inj comp G
  have m := marked_rank T rk h.a (f q) (mark_ne h inj) (h.diag h.a) h.e
    h.markedE (fun _ => (f 2)⁻¹)
  have eg : G.map f = Matrix.of fun i j =>
      (f 2)⁻¹ * (f q * T (h.e i) (h.e j) - 1) := by
    ext i j
    rw [Matrix.map_apply,Matrix.of_apply,← g,map_mul,inv_mul_cancel_left₀ n2]
  rw [eg]
  exact m

omit [CharP F 2] in
/-- For any one of the seven columns where integral lifts W of the
three scaled entries exist, interpolation recovers the first three
positions from X, the inverse pivot and W. -/
theorem evaluate_half (h : HalfData φ f T q) (inj : Function.Injective f)
    (rk : T.rank ≤ 4) (G : Matrix (Fin 7) (Fin 7) R)
    (g : ∀ i j, f (2 * G i j) = f q * T (h.e i) (h.e j) - 1)
    (X P : Matrix (Fin 3) (Fin 3) R)
    (x : ∀ i j, f (2 * X i j) = f q * T (h.e (near i)) (h.z j) - 1)
    (ip : (Matrix.of fun i j : Fin 3 =>
      f (![2,2,1] i) * (f q * T (h.z i) (h.z j) - 1)) * P.map f = 1)
    (j : Fin 7) (W : Fin 3 → R)
    (w : ∀ i, f (W i) = f (![2,2,1] i) * (f q * T (h.z i) (h.e j) - 1))
    (i : Fin 3) :
    G (near i) j = ∑ k, (X * P) i k * W k := by
  let e : (Fin 3 ⊕ Fin 7) → Fin 16 := Sum.elim h.z h.e
  let scale : (Fin 3 ⊕ Fin 7) → K := Sum.elim (fun i => f (![2,2,1] i)) (fun _ => 1)
  let M := Matrix.of fun a b => scale a * (f q * T (e a) (e b) - 1)
  let z : Fin 3 → (Fin 3 ⊕ Fin 7) := Sum.inl
  have unit (a) : T h.a (e a) = 1 ∧ T (e a) h.a = 1 := by
    cases a with
    | inl a => exact h.markedZ a
    | inr a => exact h.markedE a
  have lower : (M.map (RingHom.id K)).rank ≤ 3 := by
    change M.rank ≤ 3
    exact marked_rank T rk h.a (f q) (mark_ne h inj) (h.diag h.a) e unit scale
  have eq := interpolate_scaled (RingHom.id K) (fun _ _ h' => h') M lower z (P.map f) ip
  let I : Fin 3 ⊕ Fin 7 := Sum.inr (near i)
  let J : Fin 3 ⊕ Fin 7 := Sum.inr j
  have left (l) : M I (z l) = f (2 * X i l) := by
    change 1 * (f q * T (h.e (near i)) (h.z l) - 1) = _
    rw [one_mul,x]
  have right (k) : M (z k) J = f (W k) := (w k).symm
  have center : M I J = f (2 * G (near i) j) := by
    change 1 * (f q * T (h.e (near i)) (h.e j) - 1) = _
    rw [one_mul,g]
  have eval := congrArg (fun Z => Z I J) eq
  change M I J = (M.submatrix id z * P.map f * M.submatrix z id) I J at eval
  rw [center,Matrix.mul_apply] at eval
  apply mul_left_cancel₀ (show (2:R) ≠ 0 from two_ne_zero)
  apply inj
  rw [eval, Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.submatrix_apply,id_eq,right,← mul_assoc,map_mul]
  congr 1
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.submatrix_apply,id_eq,left,Matrix.map_apply,← mul_assoc,← map_mul]

end Sic4.Dyadic
