import Sic4.AnchorCorrectionRows
import Sic4.AnchorCover

/-! For a list of reference columns closed under conjugation, the sum of
the real and imaginary parts on each representative encodes the whole
real constraint. In particular seventy representatives suffice for the
first eight real rank upper bounds. -/
noncomputable section
namespace Sic4.Anchor.Correction
open Finset Matrix

variable {I L : Type*} [Fintype I] [Fintype L]

/-- Recover both parts from one real row per representative using the
row of a conjugate representative for the difference. -/
theorem rank_parts (V : Matrix I L ℂ) (closed : ∀ a, ∃ b, ∀ i, star (V i a) = V i b) :
    (parts V).rank ≤ Fintype.card L := by
  let W : Matrix L I ℝ := Matrix.of fun a i => (V i a).re + (V i a).im
  have inc : LinearMap.ker W.mulVecLin ≤ LinearMap.ker (parts V).mulVecLin := by
    intro x h
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h ⊢
    have both (a : L) : (∑ i, (V i a).re * x i) = 0 ∧ (∑ i, (V i a).im * x i) = 0 := by
      obtain ⟨b,hb⟩ := closed a
      have u := congrFun h a
      have v := congrFun h b
      simp only [W,Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
        add_mul, sum_add_distrib] at u v
      simp only [← hb, Complex.star_def, Complex.conj_re, Complex.conj_im,
        neg_mul, sum_neg_distrib] at v
      constructor <;> linarith only [u,v]
    funext z
    cases z with
    | inl a => exact (both a).1
    | inr a => exact (both a).2
  have dim := Submodule.finrank_mono inc
  have a := (parts V).mulVecLin.finrank_range_add_finrank_ker
  have b := W.mulVecLin.finrank_range_add_finrank_ker
  have u := W.rank_le_card_height
  unfold Matrix.rank at u ⊢
  omega

theorem basis_rank {n : ℕ} (d : Rows n) :
    (parts (basisValues d)).rank ≤ 70 := by
  refine (rank_parts _ ?_).trans (by simp [BasisLabels])
  intro a
  obtain ⟨b,hb⟩ := on_representatives d ((orbitReps a).act Walsh.reflection)
  exact ⟨b,fun i => ((d i).reflection (orbitReps a)).trans (hb i)⟩

end Sic4.Anchor.Correction
