import Sic4.AnchorCorrectionRank
import Sic4.AnchorCorrectionInt

/-! Recover the charged representative columns before gauging the first
anchor. The scalar is constant on an entire column, so this recovers the
original pivot equations without changing the rank of the real parts and
imaginary parts taken together. -/
noncomputable section
namespace Sic4.Anchor.Correction
open Finset Matrix Link.WalshCheck

variable {n : ℕ}

def restoreFactor (y z : ℤ) (j : BasisLabels) : ℂ :=
  edge standard (orbitReps j).a (orbitReps j).b ^ (-y) *
  edge standard (orbitReps j).a (orbitReps j).c ^ (-z)

def restored (d : Rows n) (y z : ℤ) : Matrix (Fin n) BasisLabels ℂ :=
  Matrix.of fun i j => basisValues d i j * restoreFactor y z j

theorem restoreFactor_ne (y z : ℤ) (j : BasisLabels) : restoreFactor y z j ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (left_ne_zero_of_mul_eq_one
    (edge_cancel standard (orbitReps j).ab))) (zpow_ne_zero _ (left_ne_zero_of_mul_eq_one
    (edge_cancel standard (orbitReps j).ac)))

theorem restored_covers (d : Rows n) (y z : ℤ) :
    covers (restored d y z) (values d standard) := by
  intro p
  obtain ⟨j,u,hj⟩ := covered d p
  refine ⟨j,u / restoreFactor y z j,fun i => ?_⟩
  rw [hj,restored,Matrix.of_apply]
  field_simp [restoreFactor_ne]

theorem restored_reflects (d : Rows n) (y z : ℤ) (p : Samples) :
    ∃ j, ∃ u : ℂ, ∀ i, star (values d standard i p) = u * restored d y z i j := by
  obtain ⟨j,u,hj⟩ := conjugates_covered d p
  refine ⟨j,u / restoreFactor y z j,fun i => ?_⟩
  rw [hj,restored,Matrix.of_apply]
  field_simp [restoreFactor_ne]

variable {I L : Type*} [Fintype I]

theorem rank_rephase_le (V U : Matrix I L ℂ) (c : L → ℂ)
    (h : ∀ i j, U i j = V i j * c j) : (parts U).rank ≤ (parts V).rank := by
  have inc : LinearMap.ker (parts V).mulVecLin ≤ LinearMap.ker (parts U).mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    have r (j : L) : ∑ i, (V i j).re * x i = 0 := congrFun hx (Sum.inl j)
    have t (j : L) : ∑ i, (V i j).im * x i = 0 := congrFun hx (Sum.inr j)
    funext a
    cases a with
    | inl j =>
      change (∑ i, (U i j).re * x i) = 0
      calc
        _ = (c j).re * (∑ i, (V i j).re * x i) -
            (c j).im * (∑ i, (V i j).im * x i) := by
          simp only [h,Complex.mul_re,mul_sum,← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [r,t,mul_zero,mul_zero,sub_zero]
    | inr j =>
      change (∑ i, (U i j).im * x i) = 0
      calc
        _ = (c j).im * (∑ i, (V i j).re * x i) +
            (c j).re * (∑ i, (V i j).im * x i) := by
          simp only [h,Complex.mul_im,mul_sum,← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [r,t,mul_zero,mul_zero,add_zero]
  have dim := Submodule.finrank_mono inc
  have a := (parts V).mulVecLin.finrank_range_add_finrank_ker
  have b := (parts U).mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

theorem restored_rank (d : Rows n) (y z : ℤ) :
    (parts (restored d y z)).rank = (parts (basisValues d)).rank := by
  refine le_antisymm (rank_rephase_le (basisValues d) (restored d y z) (restoreFactor y z)
    (fun _ _ => rfl)) ?_
  refine rank_rephase_le (restored d y z) (basisValues d) (fun j => (restoreFactor y z j)⁻¹) ?_
  intro i j
  rw [restored,Matrix.of_apply,mul_assoc,mul_inv_cancel₀ (restoreFactor_ne y z j),mul_one]

theorem restored_rank_le (d : Rows n) (y z : ℤ) :
    (parts (restored d y z)).rank ≤ 70 := by
  rw [restored_rank]
  exact basis_rank d

variable {J T : Type*} [Fintype T] [DecidableEq T] [Fintype J]

/-- Integer data from the pivot submatrix and the residual checks.
The row lengths, truncations, and dyadic denominators agree with those
used in the reference calculation. -/
structure PivotData (T : Type*) [Fintype T] [DecidableEq T]
    (D : Fin n → ℤ) (Y : Fin n → J → ℤ) where
  row : T → BasisLabels ⊕ BasisLabels
  pivot : T ↪ Fin n
  c : T → Fin n → R
  X : Matrix T T ℤ
  size : Fintype.card T * n ≤ 2^20
  bound : ∀ r i, bounded (c r i)
  scale : ∀ i, |D i| ≤ 2^16
  length : Round.kernelGram X ≤ 2^124
  defect : Round.kernelGram (residual pivot X (rowNumerator c D)) ≤ 2^444
  null : Round.kernelGram (X * rowNumerator c D * Matrix.of Y) ≤ 2^474

variable {D : Fin n → ℤ} {Y : Fin n → J → ℤ}

def PivotData.toKernel (e : PivotData T D Y) (d : Rows n) (y z : ℤ)
    (rk : (parts (basisValues d)).rank ≤ Fintype.card T)
    (rows : ∀ r i, parts (restored d y z) (e.row r) i = evalR (e.c r i) / 4^11) :
    KernelCheck T (restored d y z) (values d standard) D Y where
  row := e.row
  pivot := e.pivot
  c := e.c
  X := e.X
  cov := restored_covers d y z
  rankV := (restored_rank d y z).trans_le rk
  size := by simpa using e.size
  rows := rows
  bound := e.bound
  scale := e.scale
  length := e.length
  defect := e.defect
  null := e.null

/-- For the eight full-rank blocks the orbit argument supplies the rank
upper bound independently of the chosen pivot indices. -/
def PivotData.full (e : PivotData BasisLabels D Y) (d : Rows n) (y z : ℤ)
    (rows : ∀ r i, parts (restored d y z) (e.row r) i = evalR (e.c r i) / 4^11) :
    KernelCheck BasisLabels (restored d y z) (values d standard) D Y :=
  e.toKernel d y z (by simpa [BasisLabels] using basis_rank d) rows

end Sic4.Anchor.Correction
