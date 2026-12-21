import Sic4.AnchorScaleTable

/-! Integer row sums with no repeated evaluation of a directional energy.
The two inputs to the inner recursion are the five-bit shifts and the
fourteen-bit selectors. -/
namespace Sic4.Anchor.Data

open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def sumLanes (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m+1, d, x => 4^(d % 32) * f (x % 16384) + sumLanes f m (d >>> 5) (x >>> 14)

theorem sumLanes_eq (f : ℕ → ℕ) (m d x : ℕ) :
    sumLanes f m d x =
      ∑ j : Fin m, 4^((d >>> (5*j.val)) % 32) * f ((x >>> (14*j.val)) % 16384) := by
  induction m generalizing d x with
  | zero => simp [sumLanes]
  | succ m ih =>
    rw [sumLanes,Fin.sum_univ_succ,ih]
    simp only [Fin.val_zero,Nat.mul_zero,Nat.shiftRight_zero,Fin.val_succ]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show 5 * (j.val+1) = 5+5*j.val by omega,
      show 14 * (j.val+1) = 14+14*j.val by omega,Nat.shiftRight_add,Nat.shiftRight_add]

def scaleRow (b : Fin 12) (i : ℕ) : ℕ :=
  let d := (Pivots.payload b).shiftCode
  4^((d >>> (5*i)) % 32) * sumLanes v (size b) d ((selector b).getD i 0)

def sumRows (b : Fin 12) : ℕ → ℕ
  | 0 => 0
  | m+1 => sumRows b m + scaleRow b m

theorem sumRows_eq (b : Fin 12) (m : ℕ) :
    sumRows b m = ∑ i ∈ range m, scaleRow b i := by
  induction m with
  | zero => simp [sumRows]
  | succ m ih => rw [sumRows,ih,sum_range_succ]

theorem scaleRow_eq (b : Fin 12) (i : Fin (size b)) :
    scaleRow b i.val =
      ∑ j : Fin (size b), 4^(Pivots.shift b i + Pivots.shift b j) * v (request b i j) := by
  rw [scaleRow]
  rw [sumLanes_eq, mul_sum]
  exact sum_congr rfl fun j _ => by rw [pow_add,mul_assoc]; rfl

theorem sumRows_bound (h : ∀ t : Fin 16384, scaleValue t ≤ (v t.val : ℤ)) (b : Fin 12) :
    (∑ i, ∑ j, scaleTerm b i j) ≤ (sumRows b (size b) : ℤ) := by
  rw [sumRows_eq,← Fin.sum_univ_eq_sum_range]
  simp only [scaleRow_eq, Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let t : Fin 16384 := ⟨request b i j,Nat.mod_lt _ (by decide)⟩
  have sm := mul_le_mul_of_nonneg_left (h t)
    (by positivity : 0 ≤ (4 : ℤ)^(Pivots.shift b i + Pivots.shift b j))
  refine le_trans (le_of_eq ?_) sm
  unfold scaleTerm scaleValue
  simp only [rationalRows,t]
  ring

theorem scale_from_rows (h : ∀ t : Fin 16384, scaleValue t ≤ (v t.val : ℤ))
    (b : Fin 12) (test : sumRows b (size b) ≤ 350^2 * 4320^2 * 2^192) :
    Round.estimate (fixedInput b) ≤ (512 * 2^12)^2 :=
  scale_of_bound b (den_divides b)
    ((sumRows_bound h b).trans (by exact_mod_cast test))

def chunkSum (b : Fin 12) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => chunkSum b start m + scaleRow b (start+m)

theorem chunkSum_eq (b : Fin 12) (start m : ℕ) :
    sumRows b (start+m) = sumRows b start + chunkSum b start m := by
  induction m with
  | zero => simp [chunkSum]
  | succ m ih => rw [← Nat.add_assoc,sumRows,ih,chunkSum,Nat.add_assoc]

theorem sumRows_step {b : Fin 12} {start n p q : ℕ}
    (prev : sumRows b start = p) (h : chunkSum b start n = q) :
    sumRows b (start+n) = p+q := by
  rw [chunkSum_eq,prev,h]

end Sic4.Anchor.Data
