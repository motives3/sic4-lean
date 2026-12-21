import Sic4.DyadicMarkedRank
import Sic4.DyadicInterpolate

/-! Reconstruction on seven labels from two mixed blocks and a pivot. -/

namespace Sic4.Dyadic

open Matrix

/-- After marking one label, reconstruct the block on the first triple
from the pivot on the second triple. Each mixed block contributes a
factor of two, so the reconstructed block carries a factor of four. -/
theorem seven_eval {R K : Type} [CommRing R] [Field K]
    (f : R →+* K) (T : Matrix (Fin 16) (Fin 16) K) (hr : T.rank ≤ 4)
    (a : Fin 16) (q : K) (nq : q ≠ 0) (aa : T a a = q)
    (e z : Fin 3 → Fin 16)
    (me : ∀ i, T a (e i) = 1 ∧ T (e i) a = 1)
    (mz : ∀ i, T a (z i) = 1 ∧ T (z i) a = 1)
    (X Y P : Matrix (Fin 3) (Fin 3) R)
    (hx : ∀ i j, f (2 * X i j) = q * T (e i) (z j) - 1)
    (hy : ∀ i j, f (2 * Y i j) = q * T (z i) (e j) - 1)
    (inv : (Matrix.of fun i j => q * T (z i) (z j) - 1) * P.map f = 1) :
    ∀ i j, f (4 * (X * P * Y) i j) = q * T (e i) (e j) - 1 := by
  let w := Sum.elim e z
  let M := Matrix.of fun i j => q * T (w i) (w j) - 1
  have mw : ∀ i, T a (w i) = 1 ∧ T (w i) a = 1 := by
    rintro (i | i)
    · exact me i
    · exact mz i
  have rk : M.rank ≤ 3 := by
    simpa only [one_mul] using marked_rank T hr a q nq aa w mw (fun _ => 1)
  have recov := interpolate_scaled (RingHom.id K) (fun _ _ h => h) M rk
    Sum.inr (P.map f) inv
  have corner : M.submatrix Sum.inl Sum.inl =
      M.submatrix Sum.inl Sum.inr * P.map f * M.submatrix Sum.inr Sum.inl :=
    congrArg (fun A => A.submatrix Sum.inl Sum.inl) recov
  have x : M.submatrix Sum.inl Sum.inr = (2 : K) • X.map f := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    simpa only [map_mul, map_ofNat] using (hx i j).symm
  have y : M.submatrix Sum.inr Sum.inl = (2 : K) • Y.map f := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    simpa only [map_mul, map_ofNat] using (hy i j).symm
  rw [x, y, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show (2 : K) * 2 = 4 by norm_num, ← Matrix.map_mul, ← Matrix.map_mul] at corner
  intro i j
  rw [map_mul, map_ofNat]
  exact (congrArg (fun A => A i j) corner).symm

end Sic4.Dyadic
