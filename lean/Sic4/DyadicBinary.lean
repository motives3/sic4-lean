import Sic4.DyadicQuartet
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Eight unit labels. Starting from the first marked quotient, derive the
binary direction obstruction without assuming a second quotient decomposition. -/
namespace Sic4.Dyadic
open Matrix Finset

variable {R F : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    [Field F] [CharP F 2]

omit [IsDomain R] [NeZero (2 : R)] [CharP F 2] in
private theorem half_factors (φ : R →+* F)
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
private theorem factor_border (G : Matrix (Fin 7) (Fin 7) R)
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

/-- Let 2G be the marked Schur complement qT-1 on seven labels.
When G factors through three coordinates and its reduction has one binary
alternating direction, the transverse sum off that direction vanishes. -/
theorem first_quotient_binary_sum (φ : R →+* F)
    (ker : ∀ x, φ x = 0 → (2 : R) ∣ x)
    (G : Matrix (Fin 7) (Fin 7) R)
    (fact : ∃ U : Matrix (Fin 7) (Fin 3) R, ∃ V : Matrix (Fin 3) (Fin 7) R, G = U * V)
    (diag : ∀ i, G i i = 2)
    (opp : ∀ i j, i ≠ j → G i j + G j i + 2 * G i j * G j i = 2)
    (p q : Fin 7 → F) (bin : ∀ i, q i ^ 2 = q i)
    (red : ∀ i j, φ (G i j) = p i * q j + q i * p j)
    (r s : Fin 7) (nr : p r ≠ 0) (qr : q r = 0) (qs : q s = 1) (ps : p s = 0) :
    (∑ i, p i * (1 - q i)) = 0 := by

  let d := G r r * G s s - G r s * G s r
  let e := G r s
  let U (i) := G i s
  let V (i) := G i r
  let A (j) := G r r * G s j - G s r * G r j
  let B (j) := G s s * G r j - G r s * G s j
  have two : φ 2 = 0 := by
    rw [show (2 : R) = 1 + 1 by ring,map_add,map_one,CharTwo.add_self_eq_zero]
  have neg (x : F) : -x = x := neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero x)
  have du : φ d = p r ^ 2 := by
    dsimp only [d]
    rw [map_sub,map_mul,map_mul,diag,diag,two,red,red,zero_mul,zero_sub,neg]
    simp [sq,qr,qs]
  have dn : φ d ≠ 0 := by rw [du]; exact pow_ne_zero 2 nr
  have eu : φ e = p r := by simp [e,red,qr,qs]
  have up (i) : φ (U i) = p i := by simp [U,red,ps,qs]
  have vq (i) : φ (V i) = p r * q i := by simp [V,red,qr,mul_comm]
  have a0 (i) : φ (A i - e * V i) = 0 := by
    rw [map_sub,map_mul,eu,vq]
    simp only [A,diag,map_sub,map_mul,two,red,qr,qs,ps,zero_mul,zero_add,mul_zero,
      one_mul,add_zero,zero_sub,neg,sub_self]
  have b0 (i) : φ (B i + e * U i) = 0 := by
    rw [map_add,map_mul,eu,up]
    simp [B,diag,two,red,qr,qs,ps]
  choose a ha using fun i => ker _ (a0 i)
  choose b hb using fun i => ker _ (b0 i)
  obtain ⟨x,y,h⟩ := factor_border G fact r s
  have form (i j) : d * G i j = x i * y j +
      U i * (e * V j + 2 * a j) + V i * (-e * U j + 2 * b j) := by
    have hh : d * G i j = x i * y j + U i * A j + V i * B j := h i j
    linear_combination hh + U i * ha j + V i * hb j
  have zero (i j) : φ (x i * y j) = 0 := by
    have eq := congrArg φ (form i j)
    simp only [map_mul,map_add,map_neg,du,red,up,vq,eu,neg,two,zero_mul,add_zero] at eq
    rw [map_mul]
    linear_combination -eq
  obtain ⟨u,v,uv⟩ := half_factors φ ker x y zero
  have div (i j) : ∃ t, G i j + G j i = 2 * t ∧
      φ t = (if i = j then 0 else 1) + (p i ^ 2 * q j ^ 2 + q i ^ 2 * p j ^ 2) := by
    by_cases h' : i = j
    · subst j
      refine ⟨2, by rw [diag]; ring, ?_⟩
      simp [two,mul_comm,CharTwo.add_self_eq_zero]
    refine ⟨1 - G i j * G j i, by linear_combination opp i j h', ?_⟩
    rw [map_sub,map_one,map_mul,red,red,if_neg h',sub_eq_add_neg,neg,
        show p j * q i + q j * p i = p i * q j + q i * p j by ring,
        ← sq,add_sq]
    simp only [CharTwo.two_eq_zero (R := F)]
    ring
  apply binary_direction_sum p q (fun i => φ (a i) / φ d)
    (fun i => p r * φ (b i) / φ d) (fun i => φ (u i) / φ d) (fun i => φ (v i)) bin
  intro i j
  obtain ⟨t,ht,ht'⟩ := div i j
  have ex : d * t = u i * v j + u j * v i +
      U i * a j + U j * a i + V i * b j + V j * b i := by
    apply mul_left_cancel₀ (show (2 : R) ≠ 0 from two_ne_zero)
    linear_combination form i j + form j i + uv i j + uv j i - d * ht
  have ep := congrArg φ ex
  simp only [map_add,map_mul,ht',up,vq] at ep
  field_simp
  linear_combination -ep + φ d * CharTwo.add_self_eq_zero (p i ^ 2 * q j ^ 2 + q i ^ 2 * p j ^ 2)


/-- No prescribed decomposition of the reduced array is needed.
A row having just zero and one nonzero residue forces balance on its
zero positions in any column where that row is nonzero. -/
theorem binary_row_balance [DecidableEq F] (φ : R →+* F)
    (ker : ∀ x, φ x = 0 → (2 : R) ∣ x)
    (G : Matrix (Fin 7) (Fin 7) R)
    (fact : ∃ U : Matrix (Fin 7) (Fin 3) R, ∃ V : Matrix (Fin 3) (Fin 7) R, G = U * V)
    (diag : ∀ i, G i i = 2)
    (opp : ∀ i j, i ≠ j → G i j + G j i + 2 * G i j * G j i = 2)
    (r s : Fin 7) (nz : φ (G r s) ≠ 0)
    (binary : ∀ j, φ (G r j) = 0 ∨ φ (G r j) = φ (G r s)) :
    (∑ i, if φ (G r i) = 0 then φ (G i s) else 0) = 0 := by
  let H : Matrix (Fin 7) (Fin 7) F := G.map φ
  have two : φ 2 = 0 := by
    rw [show (2 : R) = 1 + 1 by ring,map_add,map_one,CharTwo.add_self_eq_zero]
  have zero (i) : H i i = 0 := by change φ (G i i) = 0; rw [diag,two]
  have sym (i j) : H i j = H j i := by
    by_cases h : i = j
    · rw [h]
    have w := congrArg φ (opp i j h)
    simp only [map_add,map_mul,two,zero_mul,add_zero] at w
    change φ (G i j) = φ (G j i)
    linear_combination w - CharTwo.add_self_eq_zero (φ (G j i))
  have lift : ∃ U : Matrix (Fin 7) (Fin 3) F, ∃ V : Matrix (Fin 3) (Fin 7) F, H = U * V := by
    obtain ⟨U,V,h⟩ := fact
    refine ⟨U.map φ, V.map φ, ?_⟩
    ext i j
    simp [H,h,Matrix.mul_apply]
  obtain ⟨x,y,h⟩ := factor_border H lift r s
  have ex (i j) : H r s ^ 2 * H i j =
      H r s * (H i s * H r j + H r i * H j s) - x i * y j := by
    have e := h i j
    rw [zero,zero,sym s r,sym i r,sym s j] at e
    linear_combination -e
  have diag0 (i) : x i * y i = 0 := by
    have e := ex i i
    rw [zero] at e
    linear_combination e + H r s * CharTwo.add_self_eq_zero (H i s * H r i)
  have rank (i j) : x i * y j = 0 := by
    have tr : x i * y j = x j * y i := by
      have e := ex j i
      rw [sym j i] at e
      linear_combination ex i j - e
    apply sq_eq_zero_iff.mp
    calc
      (x i * y j) ^ 2 = (x i * y j) * (x j * y i) := by rw [← tr,sq]
      _ = (x i * y i) * (x j * y j) := by ring
      _ = 0 := by rw [diag0,zero_mul]
  let p (i) := H i s
  let q (i) := H r i / H r s
  change H r s ≠ 0 at nz
  have qr : q r = 0 := by simp [q,zero]
  have qs : q s = 1 := div_self nz
  have bin (i) : q i ^ 2 = q i := by
    have e : H r i = 0 ∨ H r i = H r s := binary i
    rcases e with e|e <;> simp [q,e,nz]
  have red (i j) : φ (G i j) = p i * q j + q i * p j := by
    change H i j = _
    dsimp [p,q]
    have e := ex i j
    rw [rank,sub_zero] at e
    field_simp
    apply mul_left_cancel₀ nz
    linear_combination e
  have sum := first_quotient_binary_sum φ ker G fact diag opp p q bin red r s nz qr qs (zero s)
  refine Eq.trans ?_ sum
  apply Finset.sum_congr rfl
  intro i _
  change (if H r i = 0 then H i s else 0) = _
  have e : H r i = 0 ∨ H r i = H r s := binary i
  rcases e with e|e <;> simp [p,q,e,nz]

end Sic4.Dyadic
