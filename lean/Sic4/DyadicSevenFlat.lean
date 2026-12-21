import Sic4.DyadicDivide
import Sic4.DyadicFiveFirst
import Sic4.DyadicSevenSecond

/-! A rank-three contact matrix over seven labels. -/
namespace Sic4.Dyadic
open Matrix
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K] [CharZero K]

/-- A common binary direction on a nonzero pair of incident contacts
forces a vanishing second elementary sum in the marked column. -/
theorem seven_flat (φ : R →+* F) (ker : ∀ x, φ x = 0 → (2:R) ∣ x)
    (f : R →+* K) (inj : Function.Injective f) (comp : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (H : Matrix (Fin 16) (Fin 16) K) (rank : H.rank ≤ 3) (l : Fin 7 → Fin 16)
    (G : Matrix (Fin 7) (Fin 7) R) (blk : ∀ i j, H (l i) (l j) = f (2*G i j))
    (diag : ∀ i, G i i = 2)
    (opp : ∀ i j, i ≠ j → G i j + G j i + 2*G i j*G j i = 2)
    (z : Fin 7 → F) (bin : ∀ i, z i ^ 2 = z i) (s : Fin 7) (zs : z s = 1)
    (x : Fin 16) (xx : H x x = 4) (c d : Fin 7 → R)
    (fc : ∀ i, H (l i) x = f (c i)) (fd : ∀ i, H x (l i) = f (d i))
    (a b : F) (na : a ≠ 0) (nb : b ≠ 0)
    (rc : ∀ i, φ (c i) = a*z i) (rd : ∀ i, φ (d i) = b*z i) :
    pairs (Finset.univ : Finset (Fin 7)) (fun k => φ (G k s)) = 0 := by
  let p (i : Fin 7) := φ (G i s)
  change pairs Finset.univ p = 0
  by_cases active : ∃ r, p r ≠ 0
  · obtain ⟨r,nr⟩ := active
    have two : φ (2 : R) = 0 := by rw [map_ofNat, CharTwo.two_eq_zero]
    have zero (i) : φ (G i i) = 0 := by rw [diag, two]
    have symm (i j) : φ (G i j) = φ (G j i) := by
      by_cases h : i = j
      · rw [h]
      have eq : φ (G i j) + φ (G j i) = 0 := by
        simpa [two] using congrArg φ (opp i j h)
      rwa [← CharTwo.sub_eq_add, sub_eq_zero] at eq
    have form (i j) : φ (G i j) = p i * z j + z i * p j := by
      have e := contact_border inj H rank l G 2 (NeZero.ne _) two blk z x xx c d
        fc fd a b na nb rc rd s i j s i j
      rw [zero, zero, zero, zs, symm s i, symm s j, symm j i] at e
      exact alternating_minor (p i) (p j) (φ (G i j)) (z i) (z j) e
    have small : (G.map f).rank ≤ 3 := by
      have left := Matrix.rank_submatrix_le l (Equiv.refl (Fin 16)) H
      have right := Matrix.rank_submatrix_le l (Equiv.refl (Fin 7))
        (H.submatrix l (Equiv.refl (Fin 16)))ᵀ
      rw [Matrix.rank_transpose] at right
      have sub : (H.submatrix l l)ᵀ.rank ≤ 3 := right.trans (left.trans rank)
      rw [Matrix.rank_transpose] at sub
      have scale : G.map f = ((2 : K)⁻¹ • (1 : Matrix (Fin 7) (Fin 7) K)) *
          H.submatrix l l := by
        rw [smul_mul_assoc, Matrix.one_mul]
        ext i j
        simp [blk, map_ofNat, inv_mul_cancel_left₀]
      rw [scale]
      exact (Matrix.rank_mul_le_right _ _).trans sub
    exact seven_second φ ker G (integral_factor f inj comp G small) diag opp
      p z bin form r s nr zs (zero s)
  · push_neg at active
    simp [pairs, active]

end Sic4.Dyadic
