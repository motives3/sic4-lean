import Sic4.DyadicDeviation

/-! Separating one residue class of edges and adding first digits on a triangle. -/
namespace Sic4.Dyadic
open Finset

variable {R F ι : Type} [CommRing R] [IsDomain R] [NeZero (2 : R)] [Field F] [CharP F 2]

/-- The normalized difference of a unit and its reverse selects the
first digit on the second part and vanishes on the first part. -/
theorem selector (φ : R →+* F) (s t : Finset ι) (cover : ∀ i, i ∈ s ∨ i ∈ t)
    (u v h : R) (inv : h * (u - v) = 1) (a b c d r y z : ι → R)
    (fs : ∀ i ∈ s, y i = 1 + 2 * a i)
    (ft : ∀ i ∈ t, y i = u * (1 + 2 * b i))
    (rs : ∀ i ∈ s, z i = 1 + 2 * c i)
    (rt : ∀ i ∈ t, z i = v * (1 + 2 * d i))
    (ps : ∀ i ∈ s, (1 + 2 * a i) * (1 + 2 * c i) = 1 + 4 * r i)
    (pt : ∀ i ∈ t, (1 + 2 * b i) * (1 + 2 * d i) = 1 + 4 * r i) :
    ∃ w : ι → R, (∀ i ∈ s, h * (y i - z i) = 2 * w i ∧ φ (w i) = 0) ∧
      (∀ i ∈ t, h * (y i - z i) = 1 + 2 * w i ∧ φ (w i) = φ (b i)) := by
  have two : (2 : F) = 0 := CharTwo.two_eq_zero
  have hi : φ h * (φ u - φ v) = 1 := by rw [← map_sub, ← map_mul, inv, map_one]
  have excl (i : ι) (si : i ∈ s) (ti : i ∈ t) : False := by
    have eq : (0 : F) = 1 := calc
      _ = φ (h * (y i - z i)) := by
        rw [fs i si, rs i si]
        simp [map_ofNat, two]
      _ = 1 := by
        rw [ft i ti, rt i ti]
        simpa [map_ofNat, two] using hi
    exact zero_ne_one eq
  have point (i : ι) : ∃ w : R,
      (i ∈ s → h * (y i - z i) = 2 * w ∧ φ w = 0) ∧
      (i ∈ t → h * (y i - z i) = 1 + 2 * w ∧ φ w = φ (b i)) := by
    rcases cover i with si|ti
    · refine ⟨h * (a i - c i), fun _ => ⟨?_, ?_⟩, fun ti => (excl i si ti).elim⟩
      · rw [fs i si, rs i si]
        ring
      · rw [map_mul, map_sub, (reverse_deviation φ s a c r ps).1 i si, sub_self, mul_zero]
    · refine ⟨h * (u * b i - v * d i), fun si => (excl i si ti).elim, fun _ => ⟨?_, ?_⟩⟩
      · rw [ft i ti, rt i ti]
        linear_combination inv
      · rw [map_mul, map_sub, map_mul, map_mul,
          ← (reverse_deviation φ t b d r pt).1 i ti, ← sub_mul, ← mul_assoc, hi, one_mul]
  exact ⟨fun i => (point i).choose, fun i si => (point i).choose_spec.1 si,
    fun i ti => (point i).choose_spec.2 ti⟩

/-- In a normalized triangle the three first digits add up to the
edge digit after removing the normalization factor. -/
theorem triangle_digits (φ : R →+* F) (u a b c e : R)
    (prod : u * (1 + 2 * a) * (1 + 2 * b) * (1 + 2 * c) = 5 * (1 + 2 * e))
    (v : R) (norm : u = 1 + 2 * v) :
    φ a + φ b + φ c = φ e - φ v := by
  rw [norm] at prod
  let x := v + a + 2 * v * a
  let y := b + c + 2 * b * c
  have eq : x + y + 2 * x * y = e + 2 * (1 + 2 * e) := by
    apply mul_left_cancel₀ (NeZero.ne (2 : R))
    dsimp [x,y]
    linear_combination prod
  have f := congrArg φ eq
  simp [x, y, map_ofNat, show (2 : F) = 0 from CharTwo.two_eq_zero] at f
  linear_combination f

end Sic4.Dyadic
