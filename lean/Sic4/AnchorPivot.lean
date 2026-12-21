import Sic4.AnchorOriginal

/-! Compact integer data for the proposed preconditioner, kernel, row
selectors and diagonal scaling. Each matrix row is encoded as one natural
number in little-endian lanes. The entries of Y use 41-bit lanes with bias
2^40 and those of X use 49-bit lanes with bias 2^48. -/
namespace Sic4.Anchor.Pivots
open Finset Correction Link.WalshCheck

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {n r k : ℕ}

def lane (z i : ℕ) : ℤ :=
  (((z >>> (41*i)) % 2199023255552 : ℕ) : ℤ) - 1099511627776

def absLane (u : ℕ) : ℕ :=
  (u % 2199023255552 - 1099511627776) + (1099511627776 - u % 2199023255552)

def mass : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, z => (absLane z)^2 + mass m (z >>> 41)

def total (k : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _+1, [] => 0
  | m+1, z::zs => mass k z + total k m zs

theorem mass_eq (k z : ℕ) : (mass k z : ℤ) = ∑ j : Fin k, lane z j.val ^ 2 := by
  induction k generalizing z with
  | zero => simp [mass]
  | succ k ih =>
    have a : (absLane z : ℤ) = |lane z 0| := by
      unfold absLane lane
      simp only [Nat.mul_zero,Nat.shiftRight_zero]
      rw [abs_eq_max_neg]
      omega
    have e (i : ℕ) : lane z (i+1) = lane (z >>> 41) i := by
      unfold lane
      rw [show 41*(i+1) = 41+41*i by omega, Nat.shiftRight_add]
    rw [mass,Nat.cast_add,Nat.cast_pow,a,sq_abs,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,e]

theorem total_eq (k : ℕ) (u : Fin n → ℕ) :
    (total k n (List.ofFn u) : ℤ) = ∑ i, ∑ j : Fin k, lane (u i) j.val ^ 2 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.ofFn_succ,total,Nat.cast_add,mass_eq,ih,Fin.sum_univ_succ]

structure Payload (n r k : ℕ) where
  pivCode : ℕ
  rowCode : ℕ
  shiftCode : ℕ
  xCode : Fin r → ℕ
  yCode : Fin n → ℕ

namespace Payload
variable (P : Payload n r k)

def col (i : Fin r) : ℕ := (P.pivCode >>> (8*i.val)) % 256
def sel (i : Fin r) : ℕ := (P.rowCode >>> (8*i.val)) % 256
def shift (i : Fin n) : ℕ := (P.shiftCode >>> (5*i.val)) % 32
def D (i : Fin n) : ℤ := 2 ^ P.shift i

def X : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j =>
    (((P.xCode i >>> (49*j.val)) % 562949953421312 : ℕ) : ℤ) - 281474976710656

def Y (i : Fin n) (j : Fin k) : ℤ := lane (P.yCode i) j.val

def valid : Prop :=
  r ≤ 70 ∧ n ≤ 242 ∧ r + k = n ∧
  (∀ i, P.col i < n ∧ P.sel i < 140) ∧ (∀ i, P.shift i ≤ 16) ∧
  (List.ofFn P.col).Nodup ∧ (List.ofFn P.sel).Nodup ∧
  total k n (List.ofFn P.yCode) ≤ (40 * 2^40)^2

instance : Decidable P.valid := by unfold valid; infer_instance

theorem X_bound (i j : Fin r) : |P.X i j| ≤ 2^48 := by
  simp only [X,Matrix.of_apply]
  rw [abs_le]
  omega

theorem Y_bound (i : Fin n) (j : Fin k) : |P.Y i j| ≤ 2^40 := by
  simp only [Y,lane]
  rw [abs_le]
  omega

namespace valid

variable {P} (e : P.valid)

def pivot : Fin r ↪ Fin n where
  toFun i := ⟨P.col i,(e.2.2.2.1 i).1⟩
  inj' := fun _ _ h => List.nodup_ofFn.mp e.2.2.2.2.2.1 (congrArg Fin.val h)

def row (i : Fin r) : BasisLabels ⊕ BasisLabels :=
  if h : P.sel i < 70 then Sum.inl ⟨P.sel i,h⟩
  else Sum.inr ⟨P.sel i - 70,by have := (e.2.2.2.1 i).2; omega⟩

include e in
theorem row_injective : Function.Injective e.row := by
  intro i j h
  apply List.nodup_ofFn.mp e.2.2.2.2.2.2.1
  unfold row at h
  split_ifs at h <;> try contradiction
  · exact congrArg Fin.val (Sum.inl.inj h)
  · have eq := congrArg Fin.val (Sum.inr.inj h)
    dsimp only at eq
    omega

include e in
theorem scale (i : Fin n) : |P.D i| ≤ 2^16 := by
  rw [D,abs_of_nonneg (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) (e.2.2.2.2.1 i)

include e in
theorem x_bound : Round.kernelGram P.X ≤ 2^124 := by
  calc
    _ ≤ ∑ _i : Fin r, ∑ _j : Fin r, ((2 : ℤ)^48)^2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (P.X_bound i j) _
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
      have h : (r : ℤ) ≤ 70 := by exact_mod_cast e.1
      have m := mul_self_le_mul_self (Int.natCast_nonneg r) h
      exact (mul_le_mul_of_nonneg_right m (sq_nonneg _)).trans (by norm_num)

include e in
theorem y_bound : Round.kernelGram P.Y ≤ (40 * 2^40)^2 := by
  have t := e.2.2.2.2.2.2.2
  have z : (total k n (List.ofFn P.yCode) : ℤ) ≤ (40 * 2^40)^2 := by exact_mod_cast t
  rw [total_eq] at z
  exact z

include e in
theorem size : Fintype.card (Fin r) * n ≤ 2^20 := by
  rw [Fintype.card_fin]
  exact (Nat.mul_le_mul e.1 e.2.1).trans (by decide)


def selected (X : Matrix (Fin n) BasisLabels C) (a : Fin r) (i : Fin n) :=
  component X (e.row a) i

def make (X : Matrix (Fin n) BasisLabels C)
    (bound : ∀ a i, bounded (e.selected X a i))
    (defect : Round.kernelGram (residual e.pivot P.X (rowNumerator (e.selected X) P.D)) ≤ 2^444)
    (null : Round.kernelGram (P.X * rowNumerator (e.selected X) P.D * Matrix.of P.Y) ≤ 2^474) :
    PivotData (Fin r) P.D P.Y where
  row := e.row
  pivot := e.pivot
  c := e.selected X
  X := P.X
  size := e.size
  bound := bound
  scale := e.scale
  length := e.x_bound
  defect := defect
  null := null

def correction (d : Rows n) (y z : ℤ)
    (rank : (parts (basisValues d)).rank ≤ r)
    (X : Matrix (Fin n) BasisLabels C)
    (entries : ∀ i j, evalC (X i j) = 4^11 * restored d y z i j)
    (bound : ∀ a i, bounded (e.selected X a i))
    (defect : Round.kernelGram (residual e.pivot P.X (rowNumerator (e.selected X) P.D)) ≤ 2^444)
    (null : Round.kernelGram (P.X * rowNumerator (e.selected X) P.D * Matrix.of P.Y) ≤ 2^474) :
    KernelCheck (Fin r) (restored d y z) (values d standard) P.D P.Y :=
  (e.make X bound defect null).ofTable d y z (by simpa using rank) X entries fun _ _ => rfl

end valid
end Payload
end Sic4.Anchor.Pivots
