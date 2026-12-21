import Sic4.AnchorPivotData
import Sic4.AnchorUpper
import Sic4.AnchorErrorsTransform

/-! Interface between the packed integer witness, the reference tables
and the twelve simultaneous kernel checks. -/
noncomputable section
namespace Sic4.Anchor.Pivots
open Correction Link.WalshCheck

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 600

abbrev Table (b : Fin 12) := Matrix (Fin (Data.size b)) BasisLabels C

def shift (b : Fin 12) (i : Fin (Data.size b)) := (payload b).shift i

def Y (b : Fin 12) : Fin (Data.size b) → Fin (extra b) → ℤ := (payload b).Y

theorem bound_of_packed {n r k : ℕ} {P : Payload n r k} (e : P.valid)
    (X : Matrix (Fin n) BasisLabels C)
    (packed : ∀ i, ∃ z, ∀ j, X i j = decodeRow z j)
    (a : Fin r) (i : Fin n) : bounded (e.selected X a i) := by
  obtain ⟨z,hz⟩ := packed i
  rw [Payload.valid.selected, component]
  cases e.row a <;> simp only [Sum.elim_inl,Sum.elim_inr,hz,decodeRow,bounded] <;>
    simp only [abs_le] <;> omega

/-- Only the last four real rank bounds require extra relations. -/
theorem ranks (e₈ : (parts (Data.reference 8)).rank ≤ 57)
    (e₉ : (parts (Data.reference 9)).rank ≤ 58)
    (e₁₀ : (parts (Data.reference 10)).rank ≤ 48)
    (e₁₁ : (parts (Data.reference 11)).rank ≤ 40) (b : Fin 12) :
    (parts (Data.reference b)).rank ≤ rank b := by
  by_cases small : b.val < 8
  · have c : rank b = 70 := by revert small; fin_cases b <;> decide +kernel
    rw [c,Data.reference_rank]
    exact basis_rank _
  have last : b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 := by omega
  rcases last with rfl | rfl | rfl | rfl
  · exact e₈
  · exact e₉
  · exact e₁₀
  · exact e₁₁

def numerator (b : Fin 12) (X : Table b) :=
  rowNumerator ((checked b).selected X) (payload b).D

def Defect (b : Fin 12) (X : Table b) : Prop :=
  Round.kernelGram (residual (checked b).pivot (payload b).X (numerator b X)) ≤ 2^444

def Null (b : Fin 12) (X : Table b) : Prop :=
  Round.kernelGram ((payload b).X * numerator b X * Matrix.of (Y b)) ≤ 2^474

/-- All rank and exact evaluation inputs refer to the unnormalized
charged representatives. The target uses the normalized Gram tables. -/
def kernel (b : Fin 12) (X : Table b)
    (rk : (parts (Data.reference b)).rank ≤ rank b)
    (entries : ∀ i j, evalC (X i j) = 4^11 * Data.reference b i j)
    (packed : ∀ i, ∃ z, ∀ j, X i j = decodeRow z j)
    (defect : Defect b X) (null : Null b X) :
    KernelCheck (Fin (rank b)) (Data.reference b) (Data.tables standard b)
      (Round.diagonalScale shift b) (Y b) :=
  (checked b).correction (Data.block b) (Data.chargeB b) (Data.chargeC b)
    ((Data.reference_rank b).symm.trans_le rk) X entries
    (bound_of_packed _ _ packed) defect null

def kernels (X : ∀ b, Table b)
    (rk : ∀ b, (parts (Data.reference b)).rank ≤ rank b)
    (entries : ∀ b i j, evalC (X b i j) = 4^11 * Data.reference b i j)
    (packed : ∀ b i, ∃ z, ∀ j, X b i j = decodeRow z j)
    (defect : ∀ b, Defect b (X b)) (null : ∀ b, Null b (X b)) :
    ∀ b, KernelCheck (Fin (rank b)) (Data.reference b) (Data.tables standard b)
      (Round.diagonalScale shift b) (Y b) :=
  fun b => kernel b _ (rk b) (entries b) (packed b) (defect b) (null b)

end Sic4.Anchor.Pivots
