import Sic4.DyadicSevenTrace
import Sic4.DyadicQuartet
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The second quotient at a pivot on seven labels. -/
namespace Sic4.Dyadic
open Matrix Finset

variable {R F : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    [Field F] [CharP F 2]

omit [IsDomain R] [NeZero (2 : R)] [CharP F 2] in
private theorem seven_half_factors (φ : R →+* F)
    (ker : ∀ x, φ x = 0 → (2 : R) ∣ x)
    (x y : Fin 7 → R) (h : ∀ i j, φ (x i * y j) = 0) :
    ∃ u v : Fin 7 → R, ∀ i j, x i * y j = 2 * (u i * v j) := by
  by_cases z : ∀ i, φ (x i) = 0
  · choose u hu using fun i => ker _ (z i)
    exact ⟨u,y,fun i j => by rw [hu,mul_assoc]⟩
  push_neg at z
  obtain ⟨i,hi⟩ := z
  have t (j) : φ (y j) = 0 := by
    have e := h i j
    rw [map_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hi
  choose v hv using fun j => ker _ (t j)
  exact ⟨x,v,fun k j => by rw [hv,mul_left_comm]⟩

omit [IsDomain R] [NeZero (2 : R)] in
private theorem seven_factor_border (G : Matrix (Fin 7) (Fin 7) R)
    (fact : ∃ U : Matrix (Fin 7) (Fin 3) R, ∃ V : Matrix (Fin 3) (Fin 7) R, G = U * V)
    (r s : Fin 7) :
    ∃ x y : Fin 7 → R, ∀ i j,
      (G r r * G s s - G r s * G s r) * G i j =
      x i * y j + G i s * (G r r * G s j - G s r * G r j) +
      G i r * (G s s * G r j - G r s * G s j) := by
  obtain ⟨U,V,h⟩ := fact
  let e (i : Fin 7) : Fin 3 → Fin 7 := ![r,s,i]
  refine ⟨fun i => (U.submatrix (e i) id).det, fun j => (V.submatrix id (e j)).det, ?_⟩
  intro i j
  have eq : G.submatrix (e i) (e j) = U.submatrix (e i) id * V.submatrix id (e j) := by
    rw [h]
    rfl
  have d := congrArg Matrix.det eq
  rw [Matrix.det_mul,Matrix.det_fin_three] at d
  simp only [Matrix.submatrix_apply,show e i 0 = r by rfl,show e i 1 = s by rfl,
    show e i 2 = i by rfl,show e j 0 = r by rfl,show e j 1 = s by rfl,
    show e j 2 = j by rfl] at d
  linear_combination d

/-- A rank-three factorization forces the second elementary sum to vanish
in the transverse direction. No restriction is needed on `z r`. -/
theorem seven_second (φ : R →+* F) (ker : ∀ x, φ x = 0 → (2:R) ∣ x)
    (G : Matrix (Fin 7) (Fin 7) R)
    (fact : ∃ U : Matrix (Fin 7) (Fin 3) R, ∃ V : Matrix (Fin 3) (Fin 7) R, G = U * V)
    (diag : ∀ i, G i i = 2)
    (opp : ∀ i j, i ≠ j → G i j + G j i + 2*G i j*G j i = 2)
    (p z : Fin 7 → F) (bin : ∀ i, z i ^ 2 = z i)
    (red : ∀ i j, φ (G i j) = p i*z j + z i*p j)
    (r s : Fin 7) (nr : p r ≠ 0) (zs : z s = 1) (ps : p s = 0) :
    pairs (Finset.univ : Finset (Fin 7)) p = 0 := by
  let d := G r r * G s s - G r s * G s r
  let e := G r s
  let U (i) := G i s
  let V (i) := G i r
  let A (j) := G r r * G s j - G s r * G r j
  let B (j) := G s s * G r j - G r s * G s j
  have two : φ 2 = 0 := by
    rw [show (2 : R) = 1 + 1 by ring, map_add, map_one, CharTwo.add_self_eq_zero]
  have neg (x : F) : -x = x := neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero x)
  have eu : φ e = p r := by simp [e, red, zs, ps]
  have du : φ d = p r ^ 2 := by
    dsimp only [d]
    rw [map_sub, map_mul, map_mul, diag, diag, two, zero_mul, zero_sub, neg]
    simp [red, ps, zs, sq]
  have dn : φ d ≠ 0 := by rw [du]; exact pow_ne_zero 2 nr
  have up (i) : φ (U i) = p i := by simp [U, red, ps, zs]
  have vz (i) : φ (V i) = p i * z r + z i * p r := red i r
  have swap (i j) : φ (G i j) = φ (G j i) := by rw [red, red]; ring
  have a0 (i) : φ (A i - e * V i) = 0 := by
    dsimp only [A, e, V]
    rw [map_sub, map_sub, map_mul, map_mul, map_mul, diag, two, zero_mul,
      zero_sub, neg, swap s r, swap r i, sub_self]
  have b0 (i) : φ (B i + e * U i) = 0 := by
    dsimp only [B, e, U]
    rw [map_add, map_sub, map_mul, map_mul, map_mul, diag, two, zero_mul,
      zero_sub, swap s i, neg_add_cancel]
  choose a ha using fun i => ker _ (a0 i)
  choose b hb using fun i => ker _ (b0 i)
  obtain ⟨x,y,h⟩ := seven_factor_border G fact r s
  have form (i j) : d * G i j = x i * y j +
      U i * (e * V j + 2 * a j) + V i * (-e * U j + 2 * b j) := by
    have hh : d * G i j = x i * y j + U i * A j + V i * B j := h i j
    linear_combination hh + U i * ha j + V i * hb j
  have zero (i j) : φ (x i * y j) = 0 := by
    have eq := congrArg φ (form i j)
    simp only [map_mul,map_add,map_neg,du,red,up,vz,eu,neg,two,zero_mul,add_zero] at eq
    rw [map_mul]
    linear_combination -eq - CharTwo.add_self_eq_zero (p i * p j * p r * z r)
  obtain ⟨u,v,uv⟩ := seven_half_factors φ ker x y zero
  apply seven_trace p z (fun i => (φ (a i) + z r * φ (b i)) / φ d)
    (fun i => p r * φ (b i) / φ d) (fun i => φ (u i) / φ d) (fun i => φ (v i)) bin
  · intro i
    have ex : d = u i * v i + U i * a i + V i * b i := by
      apply mul_left_cancel₀ (show (2 : R) ≠ 0 from two_ne_zero)
      linear_combination form i i + uv i i - d * diag i
    have ep := congrArg φ ex
    simp only [map_add, map_mul, up, vz] at ep
    field_simp
    linear_combination -ep
  · intro i j
    by_cases h : i = j
    · subst j
      rw [if_pos rfl]
      simp only [mul_comm (p i), mul_comm (z i), mul_comm (φ (u i) / φ d), CharTwo.add_self_eq_zero,
        zero_add]
    have ex : d * (1 - G i j * G j i) = u i * v j + u j * v i +
        U i * a j + U j * a i + V i * b j + V j * b i := by
      apply mul_left_cancel₀ (show (2 : R) ≠ 0 from two_ne_zero)
      linear_combination form i j + form j i + uv i j + uv j i - d * opp i j h
    have corr : φ (1 - G i j * G j i) = 1 + (p i ^ 2 * z j + z i * p j ^ 2) := by
      rw [map_sub, map_one, map_mul, swap j i, ← sq, red, add_sq, mul_pow, mul_pow,
        bin i, bin j, CharTwo.two_eq_zero (R := F), zero_mul, zero_mul, add_zero, sub_eq_add_neg, neg]
    have ep := congrArg φ ex
    simp only [map_add, map_mul, corr, up, vz] at ep
    rw [if_neg h]
    field_simp
    linear_combination -ep + φ d * CharTwo.add_self_eq_zero (p i ^ 2 * z j + z i * p j ^ 2)

end Sic4.Dyadic
