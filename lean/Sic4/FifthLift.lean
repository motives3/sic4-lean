import Sic4.Rays
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Lift a hypothetical order-five permutation by fixing the phase on its fixed line. -/
noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC) {σ : Equiv.Perm Label} {U : Mat}

/-- This normalization works for a permutation of any finite order with a fixed line. -/
theorem normalized_lift (hu : Uᴴ * U = 1) (ha : S.PermutesRays U σ)
    (a : Label) (fix : σ a = a) :
    ∃ W : Mat, Wᴴ * W = 1 ∧ W * S.P a = S.P a ∧ S.P a * W = S.P a ∧
      (∀ i, W * S.P i = S.P (σ i) * W) ∧ W ^ orderOf σ = 1 := by
  obtain ⟨z, hz, he⟩ := ha a
  rw [fix] at he
  have hz' : star z * z = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, hz, Complex.ofReal_one]
  let W := star z • U
  have unit : Wᴴ * W = 1 := by
    unfold W
    rw [conjTranspose_smul, star_star, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_comm z, hz', one_smul, hu]
  have comm (i : Label) : W * S.P i = S.P (σ i) * W := by
    unfold W
    rw [smul_mul_assoc, mul_smul_comm, ← S.projector_action ha i,
      Matrix.mul_assoc (U * S.P i), hu, mul_one]
  have left : W * S.P a = S.P a := by
    unfold W P
    rw [smul_mul_assoc, mul_vecMulVec, he, smul_vecMulVec, smul_smul, hz', one_smul]
  have right : S.P a * W = S.P a := by simpa only [fix, left] using (comm a).symm
  refine ⟨W, unit, left, right, comm, ?_⟩
  have cp (n : ℕ) (i : Label) : W ^ n * S.P i = S.P ((σ ^ n) i) * W ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ' σ, Equiv.Perm.mul_apply, Matrix.mul_assoc, ih,
        ← Matrix.mul_assoc, comm, Matrix.mul_assoc]
  have allfix (i : Label) : (σ ^ orderOf σ) i = i := by rw [pow_orderOf_eq_one]; rfl
  obtain ⟨t, ht⟩ := S.scalar_of_fixes_all (cp (orderOf σ)) allfix
  have ap (n : ℕ) : W ^ n * S.P a = S.P a := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Matrix.mul_assoc, ih, left]
  have eq := congrArg Matrix.trace (ap (orderOf σ))
  rw [ht, smul_mul_assoc, one_mul, trace_smul, tr_P, smul_eq_mul, mul_one] at eq
  rw [ht, eq, one_smul]

theorem fifth_data (hu : Uᴴ * U = 1) (ha : S.PermutesRays U σ)
    (ho : orderOf σ = 5) (a : Label) (hf : fixed σ = {a}) :
    ∃ W : Mat, W ^ 5 = 1 ∧ W * S.P a = S.P a ∧ S.P a * W = S.P a ∧
      (∀ t : ℕ, 0 < t → t < 5 → Complex.normSq (W^t).trace = 1) ∧
      ∀ i, i ≠ a → ∀ t : ℕ, 0 < t → t < 5 →
        (W^t * S.P i).trace * (W^(5-t) * S.P i).trace = 1/5 := by
  have hfix : σ a = a := (Finset.mem_filter.mp (show a ∈ fixed σ by simp [hf])).2
  obtain ⟨W, unit, left, right, comm, per⟩ := S.normalized_lift hu ha a hfix
  rw [ho] at per
  have fixpow (t : ℕ) (ht : 0 < t) (ht' : t < 5) : fixed (σ ^ t) = {a} := by
    have hc : Nat.Coprime t (orderOf σ) := by
      rw [ho]
      have hp : Nat.Prime 5 := by decide
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht ht')).symm
    rw [← hf]
    ext i
    have hm := Finset.ext_iff.mp (Equiv.Perm.support_pow_coprime hc) i
    simp only [Equiv.Perm.mem_support, ne_eq, not_iff_not] at hm
    simp [fixed, hm]
  have inv (t : ℕ) (ht : t < 5) : W^t * W^(5-t) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le ht.le, per]
  have act (t : ℕ) (ht : t < 5) (i : Label) :
      W^t * S.P i * W^(5-t) = S.P ((σ ^ t) i) := by
    have cp (n : ℕ) : W ^ n * S.P i = S.P ((σ ^ n) i) * W ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ' σ, Equiv.Perm.mul_apply, Matrix.mul_assoc, ih,
          ← Matrix.mul_assoc, comm, Matrix.mul_assoc]
    rw [cp, Matrix.mul_assoc, inv t ht, mul_one]
  refine ⟨W, per, left, right, ?_, ?_⟩
  · intro t h ht
    have un (n : ℕ) : (W^n)ᴴ * W^n = 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ,
          unit, one_mul, ih]
    have hi : W^(5-t) = (W^t)ᴴ := by
      calc
        _ = ((W^t)ᴴ * W^t) * W^(5-t) := by rw [un, one_mul]
        _ = _ := by rw [Matrix.mul_assoc, inv t ht, mul_one]
    have he := S.fixed_normSq (W^t) (σ^t) (by rw [← hi]; exact inv t ht)
      (by rw [← hi]; exact act t ht)
    simpa only [fixpow t h ht, Finset.card_singleton, Nat.cast_one] using he.symm
  · intro i hi t h ht
    have ne : (σ ^ t) i ≠ i := by
      intro he
      have hm : i ∈ fixed (σ ^ t) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      rw [fixpow t h ht, Finset.mem_singleton] at hm
      exact hi hm
    rw [S.product_entry, act t ht, tr_pair, if_neg ne]

end Sic4.SIC
