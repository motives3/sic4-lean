import Sic4.DyadicDigits
import Mathlib.Data.Finset.Card

/-! Detecting divisibility by eight and expanding products of complementary lifts. -/
namespace Sic4.Dyadic
open Finset
variable {R F : Type} [CommRing R] [IsDomain R] [NeZero (2:R)] [Field F] [CharP F 2]

theorem eight_of_residue (φ : R →+* F) (n : ℕ) (u v e : R)
    (du : φ u ≠ 1) (dv : φ v ≠ 1) (zero : φ e = 0)
    (div : (8:R) ∣ (n:R)*(1-u^2)*(1-v^2) + 4*e) : 8 ∣ n := by
  let z := (1-u^2)*(1-v^2)
  have nz : φ z ≠ 0 := by
    simp only [z,map_mul,map_sub,map_one,map_pow]
    exact mul_ne_zero (sub_ne_zero.mpr (residue_sq_ne _ du).symm)
      (sub_ne_zero.mpr (residue_sq_ne _ dv).symm)
  obtain ⟨k,hk⟩ := div
  have even (m : ℕ) (h : φ ((m:R)*z) = 0) : 2 ∣ m := by
    rw [map_mul,map_natCast] at h
    exact (CharP.cast_eq_zero_iff F 2 m).mp ((mul_eq_zero.mp h).resolve_right nz)
  have h : (n:R)*z = 2*(2*(2*k-e)) := by
    dsimp [z]
    linear_combination hk
  obtain ⟨a,ha⟩ := even n (by rw [h,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul])
  have ca : (n:R)=2*(a:R) := by simpa using congrArg (fun m : ℕ => (m:R)) ha
  have p : (a:R)*z = 2*(2*k-e) := by
    apply mul_left_cancel₀ (NeZero.ne (2:R))
    rw [ca] at h
    linear_combination h
  obtain ⟨b,hb⟩ := even a (by rw [p,map_mul,map_ofNat,CharTwo.two_eq_zero,zero_mul])
  have cb : (a:R)=2*(b:R) := by simpa using congrArg (fun m : ℕ => (m:R)) hb
  have q : (b:R)*z = 2*k-e := by
    apply mul_left_cancel₀ (NeZero.ne (2:R))
    rw [cb] at p
    linear_combination p
  obtain ⟨c,hc⟩ := even b (by rw [q,map_sub,map_mul,map_ofNat,CharTwo.two_eq_zero,
    zero_mul,zero,sub_zero])
  exact ⟨c,by omega⟩

omit [IsDomain R] [NeZero (2:R)] in
theorem mixed_square (u v : R) (A B C D : Fin 16 → R)
    (ab : ∀ i, (4:R) ∣ A i * B i) (cd : ∀ i, (4:R) ∣ C i * D i)
    (div : (8:R) ∣ ∑ i, ((A i+u*B i)*(C i+v*D i))^2) :
    (8:R) ∣ (∑ i, (A i*C i)^2) + v^2*(∑ i, (A i*D i)^2) +
      u^2*(∑ i, (B i*C i)^2) + u^2*v^2*(∑ i, (B i*D i)^2) := by
  have step (i : Fin 16) :
      (8:R) ∣ ((A i+u*B i)*(C i+v*D i))^2 -
        ((A i*C i)^2 + v^2*(A i*D i)^2 + u^2*(B i*C i)^2 + u^2*v^2*(B i*D i)^2) := by
    obtain ⟨p,hp⟩ := ab i
    obtain ⟨r,hr⟩ := cd i
    refine ⟨u*p*(C i+v*D i)^2 + v*r*((A i)^2+u^2*(B i)^2), ?_⟩
    linear_combination 2*u*(C i+v*D i)^2*hp + 2*v*((A i)^2+u^2*(B i)^2)*hr
  have h := Finset.dvd_sum (s := (univ : Finset (Fin 16))) (fun i _ => step i)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at h
  exact (dvd_sub_right div).mp h

end Sic4.Dyadic
