import Sic4.AnchorColumns
import Sic4.AnchorPivot

/-! Exact packed checks for both residual bounds. The products reconstruct
all signed entries, with a separate guard against carry between rows. -/
namespace Sic4.Anchor.Columns

open Finset Correction
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

variable {m n r : ℕ}

def product (X : Matrix (Fin r) (Fin r) ℤ) (N : Matrix (Fin r) (Fin n) ℤ)
    (j : Fin n) : Column :=
  combine (fun k => make (fun i => X i k)) (fun k => N k j)

theorem product_fits (X : Matrix (Fin r) (Fin r) ℤ) (N : Matrix (Fin r) (Fin n) ℤ)
    (j : Fin n) : Fits (product X N j) (fun i => (X * N) i j) :=
  combine_fits X (fun _ => make_fits _) _

def leftCols (pivot : Fin r → Fin n) (p : Fin n → Column) (j : Fin r) : Column :=
  subtract (p (pivot j)) ⟨(2:ℤ)^224 <<< (416*j.val), 2^224⟩

theorem unit_fits (j : Fin r) :
    Fits ⟨(2:ℤ)^224 <<< (416*j.val), 2^224⟩
      (fun i => Matrix.diagonal (fun _ : Fin r => (2:ℤ)^224) i j) := by
  constructor
  · simp [join,Matrix.diagonal_apply,ite_mul,base,Int.shiftLeft_eq,pow_mul]
  · intro i
    simp only [Matrix.diagonal_apply]
    split <;> norm_num

def rightCols (Y : Fin n → Fin m → ℤ) (p : Fin n → Column) (j : Fin m) :=
  combine p (fun k => Y k j)

def leftTest (pivot : Fin r → Fin n) (p : Fin n → Column) : ℤ :=
  sumZ fun j => norm r (leftCols pivot p j)

def rightTest (r : ℕ) (Y : Fin n → Fin m → ℤ) (p : Fin n → Column) : ℤ :=
  sumZ fun j => norm r (rightCols Y p j)

theorem defect_of_test (pivot : Fin r ↪ Fin n)
    (X : Matrix (Fin r) (Fin r) ℤ) (N : Matrix (Fin r) (Fin n) ℤ)
    (p : Fin n → Column) (eq : ∀ j, p j = product X N j)
    (small : leftTest pivot p ≤ 2^444) :
    Round.kernelGram (residual pivot X N) ≤ 2^444 := by
  refine norm_sound _ (leftCols pivot p) ?_ (by decide +kernel) small
  intro j
  rw [leftCols,eq]
  exact (product_fits X N (pivot j)).sub (unit_fits j)

theorem null_of_test (X : Matrix (Fin r) (Fin r) ℤ) (N : Matrix (Fin r) (Fin n) ℤ)
    (Y : Fin n → Fin m → ℤ)
    (p : Fin n → Column) (eq : ∀ j, p j = product X N j)
    (small : rightTest r Y p ≤ 2^474) :
    Round.kernelGram (X * N * Matrix.of Y) ≤ 2^474 := by
  refine norm_sound _ (rightCols Y p) ?_ (by decide +kernel) small
  intro j
  exact combine_fits (X * N) (fun k => (eq k).symm ▸ product_fits X N k) _

end Sic4.Anchor.Columns
