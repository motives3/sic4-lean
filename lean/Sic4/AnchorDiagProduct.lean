import Sic4.AnchorDiagMask

/-! All entries of one row of the inverse residual are bounded by
a single mask test. The input digit bounds prevent carry between entries. -/
namespace Sic4.Anchor.Diag.Test

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

abbrev I := Fin 637
abbrev J := Fin 539
def raw (data : I → ℕ) (i : I) (a : J) : ℤ := (nth (data i) a : ℤ) - 2^40

def diff (u v : I → ℕ) (a b : J) : ℤ :=
  (∑ i, raw v i a * raw u i b) - if a = b then 2^64 else 0

def unitCode := copies 539 (2^40)
def linear (u v : I → ℕ) (a : J) : ℤ :=
  Columns.sumZ fun i => raw v i a * ((u i : ℤ) - (unitCode : ℤ))

def line (u v : I → ℕ) (a : J) : ℤ :=
  (copies 539 (2^95 + 2^50) : ℤ) + linear u v a - ((2^64 : ℤ) <<< (96*a.val))

theorem input_eq (u : I → ℕ) (hu : ∀ i, u i < 2^(96*539)) (i : I) :
    (u i : ℤ) - (unitCode : ℤ) = pack (raw u i) := by
  have cap : (u i : ℤ) < radix ^ 539 := by
    unfold radix
    rw [← pow_mul]
    exact_mod_cast hu i
  have e := pack_read (n:=539) (u i) ⟨Int.natCast_nonneg _,cap⟩
  unfold unitCode raw
  rw [copies_eq]
  simp only [nth_eq]
  unfold pack
  simp only [sub_mul,sum_sub_distrib]
  exact congrArg (fun z => z - ∑ i : J, ((2^40 : ℕ) : ℤ) * radix ^ i.val) e.symm |>.trans
    (by simp [pack])

theorem line_eq (u v : I → ℕ) (hu : ∀ i, u i < 2^(96*539)) (a : J) :
    line u v a = pack (fun b => 2^95 + 2^50 + diff u v a b) := by
  have e : linear u v a = ∑ b, (∑ i, raw v i a * raw u i b) * radix ^ b.val := by
    rw [linear, Columns.sumZ_eq]
    simp only [input_eq u hu,pack,mul_sum, sum_mul, mul_assoc]
    exact sum_comm
  have g : ((2^64 : ℤ) <<< (96*a.val)) =
      ∑ b : J, (if a = b then (2:ℤ)^64 else 0) * radix^b.val := by
    simp [Int.shiftLeft_eq,pow_mul,radix,ite_mul]
  rw [line,e,g,copies_eq]
  simp only [pack,diff,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,Nat.cast_add,
    Nat.cast_pow,Nat.cast_ofNat]
  abel

theorem small_diff (u v : I → ℕ) (ha : ∀ i a, |raw u i a| ≤ 2^38)
    (hb : ∀ i a, |raw v i a| ≤ 2^40) (a b : J) : |diff u v a b| ≤ 2^90 := by
  unfold diff
  refine (abs_sub _ _).trans ?_
  have h : |∑ i, raw v i a * raw u i b| ≤ 637 * (2^40 * 2^38) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have t : ∀ i, |raw v i a * raw u i b| ≤ 2^40 * 2^38 := by
      intro i
      rw [abs_mul]
      exact mul_le_mul (hb i a) (ha i b) (abs_nonneg _) (by positivity)
    simpa [I] using (sum_le_sum (s:=univ) (fun i _ => t i))
  split <;> norm_num at h ⊢ <;> omega

theorem shrink (u v : I → ℕ) (hu : ∀ i, u i < 2^(96*539))
    (ha : ∀ i a, |raw u i a| ≤ 2^38) (hb : ∀ i a, |raw v i a| ≤ 2^40)
    (h : ∀ a, good (line u v a)) (a b : J) :
    |diff u v a b| ≤ 2^50 := by
  have cap (j : J) : 0 ≤ 2^95 + 2^50 + diff u v a j ∧
      2^95 + 2^50 + diff u v a j < radix := by
    have := abs_le.mp (small_diff u v ha hb a j)
    unfold radix
    omega
  have eq := high_bits _ (h a) b
  rw [line_eq _ _ hu,read_pack _ cap] at eq
  rw [abs_le]
  omega

end Sic4.Anchor.Diag.Test
