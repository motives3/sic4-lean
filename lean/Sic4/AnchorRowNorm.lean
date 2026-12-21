import Sic4.AnchorConvolution
import Sic4.AnchorLedger

/-! One convolution per reduced query is sufficient for its squared
length after the change of parameters. The proof bounds the mass of
the sparse row from the field widths, including repeated positions. -/
namespace Sic4.Anchor.Data

open Conv Finset Round
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def accumulate (w : Fin 539 → ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n+1,z =>
    (if h : z % 1024 < 539 then
      ((((z >>> 10) % 2^39 : ℕ) : ℤ) - 2^38) * w ⟨z % 1024,h⟩
     else 0) + accumulate w n (z >>> 49)

private theorem extract (w : Fin 539 → ℤ) (i : ℕ) (u : ℤ) :
    (∑ a, (if i = a.val then u else 0) * w a) =
      if h : i < 539 then u * w ⟨i,h⟩ else 0 := by
  split
  · rename_i h
    rw [sum_eq_single (⟨i,h⟩ : Fin 539)]
    · simp
    · intro a _ ne
      rw [if_neg (fun e => ne (Fin.ext e.symm)),zero_mul]
    · simp
  rename_i h
  exact sum_eq_zero fun a _ => by rw [if_neg (by omega),zero_mul]

theorem accumulate_eq (w : Fin 539 → ℤ) (m z : ℕ) :
    accumulate w m z = ∑ a, atPosition a m z * w a := by
  induction m generalizing z with
  | zero => simp [accumulate, atPosition]
  | succ m ih =>
    simp only [atPosition,add_mul,sum_add_distrib,extract,accumulate,ih]

theorem position_mass (m z : ℕ) :
    (∑ a : Fin 539, |atPosition a m z|) ≤ m * (2:ℤ)^38 := by
  induction m generalizing z with
  | zero => simp [atPosition]
  | succ m ih =>
    let b := (((z >>> 10) % 2^39 : ℕ) : ℤ) - 2^38
    have le : |b| ≤ 2^38 := by unfold b; rw [abs_le]; omega
    let u (a : Fin 539) := if z%1024 = a.val then |b| else 0
    have one : ∑ a, u a ≤ 2^38 := by
      have e := extract (fun _ => 1) (z%1024) |b|
      simp only [mul_one] at e
      unfold u
      rw [e]
      split
      · exact le
      · norm_num
    calc
      _ ≤ ∑ a, (u a + |atPosition a m (z >>> 49)|) := by
        refine sum_le_sum fun i _ => ?_
        rw [atPosition]
        exact (abs_add_le _ _).trans (add_le_add (by unfold u b; split <;> simp) le_rfl)
      _ ≤ _ := by
        rw [sum_add_distrib, Nat.cast_succ,add_mul,one_mul,add_comm]
        exact add_le_add (ih _) one

theorem dot_mass (k : ℕ) :
    (∑ a, |(decode k).dot parameter a|) ≤ 2^154 := by
  have t := position_mass ((k >>> 14) % 256) (k >>> 22)
  have size : ((((k >>> 14) % 256 : ℕ) : ℤ)) ≤ 256 := by omega
  calc
    _ ≤ ∑ _a : Fin 539, ((256 * 2^38) * 2^98 : ℤ) := by
      refine sum_le_sum fun a _ => ?_
      unfold Row.dot
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ i, |(decode k).coeff i| * 2^98 := by
          refine sum_le_sum fun i _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (parameter_bound i a) (abs_nonneg _)
        _ ≤ _ := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right
            (t.trans (mul_le_mul_of_nonneg_right size (by positivity))) (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num

def folded (w : Fin 539 → ℤ) (k : ℕ) :=
  accumulate w ((k >>> 14) % 256) (k >>> 22)

theorem folded_eq (w : Fin 539 → ℤ) (k : ℕ) :
    folded w k = ∑ i, (decode k).coeff i * w i :=
  accumulate_eq _ _ _

theorem fold_forward (k : ℕ) :
    folded (fun i => fwd (parameter i)) k = fwd ((decode k).dot parameter) := by
  rw [folded_eq]
  simp only [fwd,Row.dot,mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem fold_reverse (k : ℕ) :
    folded (fun i => rev (parameter i)) k = rev ((decode k).dot parameter) := by
  rw [folded_eq]
  simp only [rev,Row.dot,mul_sum, sum_mul, mul_assoc]
  exact sum_comm

def square (u v : Fin 539 → ℤ) (k : ℕ) : ℤ :=
  center 539 (folded u k * folded v k)

theorem square_eq (u v : Fin 539 → ℤ)
    (hu : ∀ i, u i = fwd (parameter i)) (hv : ∀ i, v i = rev (parameter i)) (k : ℕ) :
    square u v k = ∑ a, (decode k |>.dot parameter a)^2 := by
  have b := dot_mass k
  have bound := mul_self_le_mul_self (sum_nonneg fun _ _ => abs_nonneg _) b
  rw [square,funext hu,funext hv,fold_forward,fold_reverse,Conv.dot _ _
    (bound.trans_lt (by decide +kernel))]
  simp only [pow_two]

end Sic4.Anchor.Data
