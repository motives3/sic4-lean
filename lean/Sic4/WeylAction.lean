import Sic4.ExampleWeyl
import Sic4.GroupAction

/-! Any Weyl-covariant SIC admits all translations of the index grid
as projective unitary symmetries. -/
noncomputable section
namespace Sic4
open Matrix Complex MulAction
open scoped Matrix

namespace WeylPair
variable {X Y : Mat} (h : WeylPair X Y)

def shift (X Y : Mat) (p : Fin 4 × Fin 4) : Mat := X^p.1.val * Y^p.2.val

private theorem unit_pow {M : Mat} (hm : Mᴴ * M = 1) (k : ℕ) :
    (M^k)ᴴ * M^k = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Mᴴ M, hm, one_mul, ih]

private theorem add_pow {M : Mat} (hm : M^4 = 1) (i j : Fin 4) :
    M^i.val * M^j.val = M^(i+j).val := by
  rw [← pow_add]
  change M^(i.val + j.val) = M^((i.val + j.val) % 4)
  conv => lhs; rw [← Nat.mod_add_div (i.val+j.val) 4, pow_add, pow_mul, hm, one_pow, mul_one]

include h

theorem shift_unit (p : Fin 4 × Fin 4) : (shift X Y p)ᴴ * shift X Y p = 1 := by
  rw [shift, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (X^p.1.val)ᴴ (X^p.1.val), unit_pow h.unit_X, one_mul, unit_pow h.unit_Y]

private theorem pass_X (n : ℕ) :
    Y * X^n = I^n • (X^n * Y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mul_assoc Y, ih,
      smul_mul_assoc, Matrix.mul_assoc (X^n), h.commute, mul_smul_comm,
      ← Matrix.mul_assoc (X^n), smul_smul, pow_succ]

theorem pass (m n : ℕ) : Y^m * X^n = (I^n)^m • (X^n * Y^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_assoc, h.pass_X, mul_smul_comm,
      ← Matrix.mul_assoc, ih, smul_mul_assoc, Matrix.mul_assoc, smul_smul, pow_succ']

theorem shift_mul (p q : Fin 4 × Fin 4) :
    shift X Y p * shift X Y q = (I^q.1.val)^p.2.val • shift X Y (p+q) := by
  rw [shift, shift, Matrix.mul_assoc, ← Matrix.mul_assoc (Y^p.2.val), h.pass,
    smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc (X^q.1.val),
    ← Matrix.mul_assoc (X^p.1.val), add_pow h.fourth_X, add_pow h.fourth_Y]
  rfl

end WeylPair

namespace SIC.WeylCovariant
variable {S : SIC}

/-- A grid labeling conjugating every translation into the SIC symmetry group. -/
theorem translations (h : S.WeylCovariant) :
    ∃ e : Fin 4 × Fin 4 ≃ Label, ∀ p : Fin 4 × Fin 4,
      ∃ g ∈ S.symmetryGroup, ∀ q : Fin 4 × Fin 4, g (e q) = e (p+q) := by
  obtain ⟨X, Y, a, e, pair, rays⟩ := h
  refine ⟨e, fun p => ?_⟩
  let g : Equiv.Perm Label := e.symm.trans ((Equiv.addLeft p).trans e)
  have eg (q : Fin 4 × Fin 4) : g (e q) = e (p+q) := by simp [g]
  refine ⟨g, ⟨_, pair.shift_unit p, ?_⟩, eg⟩
  intro i
  obtain ⟨q, rfl⟩ := e.surjective i
  obtain ⟨c, hc, eq⟩ := rays q
  obtain ⟨d, hd, ep⟩ := rays (p+q)
  change WeylPair.shift X Y q *ᵥ S.v a = _ at eq
  change WeylPair.shift X Y (p+q) *ᵥ S.v a = _ at ep
  have cn : c ≠ 0 := by intro cu; rw [cu, map_zero] at hc; exact zero_ne_one hc
  refine ⟨c⁻¹ * ((I^q.1.val)^p.2.val * d), ?_, ?_⟩
  · rw [map_mul, map_mul, normSq_inv, map_pow, map_pow, normSq_I, hc, hd,
      inv_one, one_pow, one_pow, one_mul, one_mul]
  · have act : S.v (e q) = c⁻¹ • (WeylPair.shift X Y q *ᵥ S.v a) := by
      rw [eq, inv_smul_smul₀ cn]
    rw [act, mulVec_smul, mulVec_mulVec, pair.shift_mul, smul_mulVec, ep,
      smul_smul, smul_smul, mul_assoc, eg]

theorem transitive (h : S.WeylCovariant) : IsPretransitive S.symmetryGroup Label := by
  obtain ⟨e, he⟩ := h.translations
  constructor
  intro i j
  obtain ⟨p, rfl⟩ := e.surjective i
  obtain ⟨q, rfl⟩ := e.surjective j
  obtain ⟨g, hg, act⟩ := he (q-p)
  exact ⟨⟨g, hg⟩, (act p).trans (congrArg e (sub_add_cancel q p))⟩

end SIC.WeylCovariant
end Sic4
