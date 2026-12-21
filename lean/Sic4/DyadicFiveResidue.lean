import Sic4.DyadicFiveData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Binary residues at a vertex where the two contact arrays vanish. -/
namespace Sic4.Dyadic

variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K]

/-- At a zero of both contact multipliers, symmetric contacts modulo four
and a vanishing bordered remainder force a common binary multiplier. -/
theorem five_residue {φ : R →+* F} {f : R →+* K}
    (ker : ∀ z, φ z = 0 → (2:R) ∣ z) (D : FiveData φ f)
    (p : Fin 5 → F) (r : Fin 5) (nr : p r ≠ 0) (ps : p D.s = 0)
    (red : ∀ i j, φ (D.G i j) = p i * D.z j + D.z i * p j)
    (H W : Fin 16 → Fin 16 → R)
    (form : ∀ x y, 2 * W x y =
      2 * (D.G r r * D.G D.s D.s - D.G r D.s * D.G D.s r) * H x y +
        (D.col y r * (D.G D.s r * D.row x D.s - D.G D.s D.s * D.row x r) +
         D.col y D.s * (D.G r D.s * D.row x r - D.G r r * D.row x D.s)))
    (k : Fin 16) (ak : D.α k = 0) (bk : D.β k = 0)
    (sym : ∀ i, ∃ t, D.row k i - D.col k i = 4*t)
    (van : ∀ x, φ (W k x) = 0 ∧ φ (W x k) = 0)
    (rel : ∀ x, φ (H k x) + φ (H x k) + φ (H k x)*φ (H x k) = 0)
    (ab : D.α D.x + D.β D.x + D.α D.x * D.β D.x = 0) :
    ∃ t : F, t^2=t ∧ ∀ x, φ (H k x) = D.α x*t ∧ φ (H x k) = D.β x*t := by
  have two : φ 2 = 0 := by
    rw [show (2 : R) = 1 + 1 by ring, map_add, map_one, CharTwo.add_self_eq_zero]
  have neg (x : F) : -x = x := neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero x)
  choose A ha using fun i => ker (D.row k i) (by rw [D.rr, bk, zero_mul])
  choose B hb using fun i => ker (D.col k i) (by rw [D.rc, ak, zero_mul])
  have same (i) : φ (B i) = φ (A i) := by
    obtain ⟨t, ht⟩ := sym i
    have d : B i = A i - 2*t := by
      apply mul_left_cancel₀ (show (2:R) ≠ 0 from two_ne_zero)
      linear_combination ha i - hb i - ht
    rw [d, map_sub, map_mul, two, zero_mul, sub_zero]
  let d := D.G r r * D.G D.s D.s - D.G r D.s * D.G D.s r
  have rs : φ (D.G r D.s) = p r := by simp [red, ps, D.zs]
  have sr : φ (D.G D.s r) = p r := by simp [red, ps, D.zs]
  have dd : φ d = p r ^ 2 := by
    dsimp only [d]
    rw [map_sub, map_mul, map_mul, D.diag, two, zero_mul, zero_sub, neg, sr, rs, sq]
  let t := (φ (A r) + D.z r * φ (A D.s)) / p r
  have left (x) : φ (H k x) = D.α x*t := by
    have w : W k x = d * H k x +
        (D.col x r * (D.G D.s r * A D.s - D.G D.s D.s * A r) +
         D.col x D.s * (D.G r D.s * A r - D.G r r * A D.s)) := by
      apply mul_left_cancel₀ (show (2:R) ≠ 0 from two_ne_zero)
      dsimp only [d]
      have h := form k x
      rw [ha, ha] at h
      linear_combination h
    have h := congrArg φ w
    simp only [map_add, map_sub, map_mul, dd, rs, sr, D.diag, two, zero_mul, sub_zero,
      D.rc, D.zs, mul_one, (van x).1] at h
    dsimp only [t]
    field_simp
    apply mul_left_cancel₀ nr
    linear_combination -h - CharTwo.add_self_eq_zero
      (p r * D.α x * (φ (A r) + D.z r * φ (A D.s)))
  have right (x) : φ (H x k) = D.β x*t := by
    have w : W x k = d * H x k +
        (B r * (D.G D.s r * D.row x D.s - D.G D.s D.s * D.row x r) +
         B D.s * (D.G r D.s * D.row x r - D.G r r * D.row x D.s)) := by
      apply mul_left_cancel₀ (show (2:R) ≠ 0 from two_ne_zero)
      dsimp only [d]
      have h := form x k
      rw [hb, hb] at h
      linear_combination h
    have h := congrArg φ w
    simp only [map_add, map_sub, map_mul, dd, rs, sr, D.diag, two, zero_mul, sub_zero,
      D.rr, D.zs, mul_one, same, (van x).2] at h
    dsimp only [t]
    field_simp
    apply mul_left_cancel₀ nr
    linear_combination -h - CharTwo.add_self_eq_zero
      (p r * D.β x * (φ (A r) + D.z r * φ (A D.s)))
  refine ⟨t, ?_, fun x => ⟨left x, right x⟩⟩
  have h := rel D.x
  rw [left, right] at h
  apply mul_left_cancel₀ (mul_ne_zero D.ax D.bx)
  linear_combination h - t * ab

end Sic4.Dyadic
