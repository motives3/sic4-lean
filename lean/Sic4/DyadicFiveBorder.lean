import Sic4.DyadicFiveData
import Sic4.DyadicFiveMinor

/-! Reduction of a bordered four-minor at a common pole scale. -/

namespace Sic4.Dyadic

open Matrix

private theorem scale_border {L : Type} [Field L]
    (A B : Matrix (Fin 4) (Fin 4) L) (hb : B.det = 0)
    (r s t : Fin 4 → L) (hr : ∀ i, r i ≠ 0) (hs : ∀ j, s j ≠ 0)
    (eq : ∀ i j, r i * (s j * A i j) = t j * B i j) :
    A.det = 0 := by
  have he : Matrix.of (fun i j => r i * (Matrix.of fun u v => s v * A u v) i j) =
      Matrix.of (fun i j => t j * B i j) := Matrix.ext eq
  have h := congrArg Matrix.det he
  rw [det_mul_column, det_mul_row, det_mul_row, hb, mul_zero] at h
  have nr : (∏ i, r i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hr i
  have ns : (∏ j, s j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs j
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nr)).resolve_left ns

/-- Divide the three interior rows by the common scale and compensate
in the last column. After reduction, both border factors are units. -/
theorem contact_border {R F K ι : Type} [CommRing R] [Field F] [Field K]
    {φ : R →+* F} {f : R →+* K} (inj : Function.Injective f)
    (H : Matrix (Fin 16) (Fin 16) K) (rk : H.rank ≤ 3) (l : ι → Fin 16)
    (M : ι → ι → R) (c : R) (nz : c ≠ 0) (zero : φ c = 0)
    (lift : ∀ i j, H (l i) (l j) = f (c * M i j))
    (z : ι → F) (x : Fin 16) (xx : H x x = 4) (col row : ι → R)
    (cx : ∀ i, H (l i) x = f (col i)) (rx : ∀ i, H x (l i) = f (row i))
    (α β : F) (na : α ≠ 0) (nb : β ≠ 0)
    (rc : ∀ i, φ (col i) = α * z i) (rr : ∀ i, φ (row i) = β * z i)
    (i j k a b d : ι) :
    (!![φ (M i a), φ (M i b), φ (M i d), z i;
        φ (M j a), φ (M j b), φ (M j d), z j;
        φ (M k a), φ (M k b), φ (M k d), z k;
        z a, z b, z d, (0 : F)]).det = 0 := by
  let A := !![M i a, M i b, M i d, col i;
              M j a, M j b, M j d, col j;
              M k a, M k b, M k d, col k;
              row a, row b, row d, c * 4]
  have fc : f c ≠ 0 := by
    intro h
    exact nz (inj (h.trans (map_zero f).symm))
  have small : A.det = 0 := by
    apply inj
    rw [RingHom.map_det, map_zero]
    have big := four_minor H rk (l i) (l j) (l k) x
      (l a) (l b) (l d) x
    refine scale_border _ _ big ![f c, f c, f c, 1] (fun _ => 1) ![1, 1, 1, f c]
      ?_ (fun _ => one_ne_zero) ?_
    · intro u
      fin_cases u <;> simp [fc]
    · intro u v
      fin_cases u <;> fin_cases v <;>
        simp [A, RingHom.mapMatrix_apply, lift, cx, rx, xx, map_ofNat f 4]
  have red : (φ.mapMatrix A).det = 0 := by
    rw [← RingHom.map_det, small, map_zero]
  refine scale_border _ _ red ![1, 1, 1, β] ![1, 1, 1, α] (fun _ => 1)
    ?_ ?_ ?_
  · intro u
    fin_cases u <;> simp [nb]
  · intro v
    fin_cases v <;> simp [na]
  · intro u v
    fin_cases u <;> fin_cases v <;>
      simp [A, RingHom.mapMatrix_apply, rc, rr, zero]

/-- Specialization of the contact minor to the five-label data. -/
theorem five_border {R F K : Type} [CommRing R] [Field F] [Field K]
    {φ : R →+* F} {f : R →+* K} (inj : Function.Injective f)
    (D : FiveData φ f) (M : Fin 5 → Fin 5 → R) (c : R) (nz : c ≠ 0) (zero : φ c = 0)
    (lift : ∀ i j, D.H (D.l i) (D.l j) = f (c * M i j)) (i j k a b d : Fin 5) :
    (!![φ (M i a), φ (M i b), φ (M i d), D.z i;
        φ (M j a), φ (M j b), φ (M j d), D.z j;
        φ (M k a), φ (M k b), φ (M k d), D.z k;
        D.z a, D.z b, D.z d, (0 : F)]).det = 0 := by
  exact contact_border inj D.H D.rank D.l M c nz zero lift D.z D.x D.xx
    (D.col D.x) (D.row D.x) (D.fc D.x) (D.fr D.x) (D.α D.x) (D.β D.x)
    D.ax D.bx (D.rc D.x) (D.rr D.x) i j k a b d

end Sic4.Dyadic
