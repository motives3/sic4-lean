import Sic4.FourierPivot

/-! Reconstruction from a nonsingular three-label pivot after scaling. -/

namespace Sic4.Dyadic

open Matrix

/-- A pivot whose determinant survives reduction has an inverse over
the original ring, provided that reduction detects units. -/
theorem lift_pivot {R F ι : Type} [CommRing R] [Field F]
    (f : R →+* F) (units : ∀ x, f x ≠ 0 → IsUnit x)
    (M : Matrix ι ι R) (z : Fin 3 → ι)
    (nz : ((M.map f).submatrix z z).det ≠ 0) :
    ∃ P : Matrix (Fin 3) (Fin 3) R, M.submatrix z z * P = 1 := by
  refine ⟨(M.submatrix z z)⁻¹, Matrix.mul_nonsing_inv _ (units _ ?_)⟩
  rw [RingHom.map_det]
  exact nz

/-- A three-label pivot determines every entry when the full matrix has
rank at most three over the ambient field. The equality holds over the
coefficient ring itself. -/
theorem interpolate_scaled {R K ι : Type} [CommRing R] [Field K] [Fintype ι]
    (f : R →+* K) (inj : Function.Injective f) (M : Matrix ι ι R)
    (rk : (M.map f).rank ≤ 3) (z : Fin 3 → ι)
    (P : Matrix (Fin 3) (Fin 3) R) (inv : M.submatrix z z * P = 1) :
    M = M.submatrix id z * P * M.submatrix z id := by
  let L := M.map f
  have right : L.submatrix z z * P.map f = 1 := by
    change (M.submatrix z z).map f * P.map f = 1
    rw [← Matrix.map_mul, inv, Matrix.map_one _ (map_zero f) (map_one f)]
  have left : P.map f * L.submatrix z z = 1 := Matrix.mul_eq_one_comm.mp right
  have full : L.rank ≤ (L.submatrix z z).rank := by
    have le := Matrix.rank_mul_le_left (L.submatrix z z) (P.map f)
    rw [right, Matrix.rank_one, Fintype.card_fin] at le
    exact rk.trans le
  ext i j
  apply inj
  change L i j = ((M.submatrix id z * P * M.submatrix z id).map f) i j
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
  obtain ⟨a, ha⟩ := FourierPivot.column_lift L z z full j
  have col : L.submatrix z z *ᵥ a = (fun t => L (z t) j) :=
    funext fun t => ha (z t)
  change L i j = (fun t => L i (z t)) ⬝ᵥ (P.map f *ᵥ (fun t => L (z t) j))
  rw [← col, Matrix.mulVec_mulVec, left, Matrix.one_mulVec]
  exact (ha i).symm

end Sic4.Dyadic
