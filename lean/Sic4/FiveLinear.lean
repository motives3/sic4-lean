import Sic4.Basic

/-! A linear factor of a quartic after removing three linear evaluations. -/
noncomputable section
namespace Sic4.Five
open Matrix
open scoped Matrix

private theorem normalized (z : Vec) (nz : z ≠ 0) : ∃ a : Vec, a ⬝ᵥ z = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  exact ⟨Pi.single i (z i)⁻¹, by rw [single_dotProduct, inv_mul_cancel₀ hi]⟩

private theorem homogeneous (G : Vec → ℂ)
    (line : ∀ z w : Vec, ∃ p q r : ℂ, ∀ t : ℂ,
      G (z + t • w) = G z + t*p + t^2*q + t^3*r + t^4*G w)
    (c : ℂ) (z : Vec) : G (c • z) = c^4 * G z := by
  obtain ⟨p,q,r,first⟩ := line 0 (c • z)
  obtain ⟨u,v,w,second⟩ := line 0 z
  have eq (t : ℂ) :
      G 0 + t*p + t^2*q + t^3*r + t^4*G (c • z) =
      G 0 + (t*c)*u + (t*c)^2*v + (t*c)^3*w + (t*c)^4*G z := by
    rw [← first, ← second, smul_smul]
  apply mul_left_cancel₀ (show (24 : ℂ) ≠ 0 by norm_num)
  linear_combination eq 2 + eq (-2) - 4 * eq 1 - 4 * eq (-1)

private theorem add_on_pair (G : Vec → Vec → ℂ) (L : Vec → ℂ)
    (line : ∀ a z w : Vec, ∃ p q r : ℂ, ∀ t : ℂ,
      G a (z + t • w) = G a z + t*p + t^2*q + t^3*r + t^4*G a w)
    (val : ∀ a z, G a z = (a ⬝ᵥ z)^3 * L z)
    (a b z w : Vec) (az : a ⬝ᵥ z = 1) (aw : a ⬝ᵥ w = 0)
    (bz : b ⬝ᵥ z = 0) (bw : b ⬝ᵥ w = 1) : L (z+w) = L z + L w := by
  obtain ⟨p,q,r,first⟩ := line a z w
  obtain ⟨u,v,h,second⟩ := line b z w
  have basic (t : ℂ) : L (z + t • w) = L z + t*p + t^2*q + t^3*r := by
    simpa only [val, dotProduct_add, dotProduct_smul, smul_eq_mul, az, aw,
      mul_zero, add_zero, one_pow, one_mul, zero_pow (by decide : 3 ≠ 0), zero_mul] using first t
  have eq (t : ℂ) :
      t^3 * (L z + t*p + t^2*q + t^3*r) = t*u + t^2*v + t^3*h + t^4*L w := by
    simpa only [val, dotProduct_add, dotProduct_smul, smul_eq_mul, bz, bw,
      mul_one, zero_add, one_pow, one_mul, zero_pow (by decide : 3 ≠ 0), zero_mul,
      basic] using second t
  -- Extract the sum of coefficients in degrees four, five and six.
  have diff : p + q + r = L w := by
    apply mul_left_cancel₀ (show (720 : ℂ) ≠ 0 by norm_num)
    linear_combination -165 * eq 1 - 195 * eq (-1) +
      42 * eq 2 + 66 * eq (-2) - eq 3 - 7 * eq (-3)
  have e := basic 1
  rw [one_smul] at e
  linear_combination e + diff

/-- Symmetry and the scaling rule remove three copies of the evaluation
factor. The quotient is a single linear functional on the whole space. -/
theorem linear_factor (F : Vec → Vec → Vec → Vec → ℂ)
    (scale : ∀ a b c d z : Vec, (a ⬝ᵥ z) * F b c d z = (b ⬝ᵥ z) * F a c d z)
    (sym1 : ∀ a b c z, F a b c z = F b a c z)
    (sym2 : ∀ a b c z, F a b c z = F a c b z)
    (quartic : ∀ a b c z w : Vec, ∃ p q r : ℂ, ∀ t : ℂ,
      F a b c (z + t • w) = F a b c z + t*p + t^2*q + t^3*r + t^4*F a b c w) :
    ∃ L : Vec →ₗ[ℂ] ℂ, ∀ a z : Vec, a ⬝ᵥ z = 1 → F a a a z = L z := by
  have same (a b z : Vec) : (a ⬝ᵥ z)^3 * F b b b z = (b ⬝ᵥ z)^3 * F a a a z := by
    have e := scale a b a b z
    have d := scale a b a a z
    rw [sym1 b a b] at e
    rw [sym1 b a a, sym2 a b a] at d
    linear_combination (a ⬝ᵥ z)^2 * scale a b b b z +
      (a ⬝ᵥ z) * (b ⬝ᵥ z) * e + (b ⬝ᵥ z)^2 * d
  have hom (a : Vec) (c : ℂ) (z : Vec) : F a a a (c • z) = c^4 * F a a a z :=
    homogeneous (F a a a) (quartic a a a) c z
  have quotient (z : Vec) :
      ∃ l : ℂ, (z = 0 → l = 0) ∧ ∀ a, F a a a z = (a ⬝ᵥ z)^3 * l := by
    by_cases hz : z = 0
    · subst z
      refine ⟨0, fun _ => rfl, ?_⟩
      intro a
      simpa using hom a 0 0
    obtain ⟨b,hb⟩ := normalized z hz
    refine ⟨F b b b z, fun h => (hz h).elim, ?_⟩
    intro a
    simpa only [hb, one_pow, one_mul] using same b a z
  choose L hzero norm using quotient
  have mul (c : ℂ) (z : Vec) : L (c • z) = c * L z := by
    by_cases hz : z = 0
    · simp [hz, hzero 0 rfl]
    by_cases hc : c = 0
    · simp [hc, hzero 0 rfl]
    obtain ⟨a,ha⟩ := normalized z hz
    have e := hom a c z
    rw [norm, norm, dotProduct_smul, smul_eq_mul, ha, mul_one, one_pow, one_mul] at e
    apply mul_left_cancel₀ (pow_ne_zero 3 hc)
    rw [e]
    ring
  have add (z w : Vec) : L (z+w) = L z + L w := by
    by_cases hz : z = 0
    · simp [hz, hzero 0 rfl]
    obtain ⟨a,ha⟩ := normalized z hz
    by_cases hw : w = (a ⬝ᵥ w) • z
    · let c := a ⬝ᵥ w
      have e : w = c • z := hw
      have sc : z + c • z = ((1 : ℂ) + c) • z := by rw [add_smul, one_smul]
      rw [e, sc, mul, mul]
      ring
    obtain ⟨b,hb⟩ := normalized _ (sub_ne_zero.mpr hw)
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hb
    let d := b - (b ⬝ᵥ z) • a
    have dz : d ⬝ᵥ z = 0 := by simp [d, sub_dotProduct, smul_dotProduct, ha]
    have dw : d ⬝ᵥ w = 1 := by
      rw [show d = b - (b ⬝ᵥ z) • a by rfl, sub_dotProduct, smul_dotProduct, smul_eq_mul,
        mul_comm, hb]
    apply add_on_pair (fun x => F x x x) L (fun x => quartic x x x)
      (fun x u => norm u x) (a - (a ⬝ᵥ w) • d) d z w _ _ dz dw
    · simp [sub_dotProduct, smul_dotProduct, dz, ha]
    · simp [sub_dotProduct, smul_dotProduct, dw]
  let l : Vec →ₗ[ℂ] ℂ := { toFun := L, map_add' := add, map_smul' := mul }
  refine ⟨l, ?_⟩
  intro a z az
  change F a a a z = L z
  rw [norm, az, one_pow, one_mul]

end Sic4.Five
