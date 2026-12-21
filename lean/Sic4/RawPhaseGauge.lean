import Sic4.SignGauge
import Sic4.ShapeFiniteness

/-! Rephase the image of a Gram matrix using only raw triangle products. -/

namespace Sic4.SIC
open Matrix

/-- Diagonal similarity restores the marked row and column. The rational
opposite-entry products suffice even when the embedding moves √5. -/
theorem raw_phase_map (S : SIC) (a : Label) (σ : ℂ →+* ℂ) :
    ∃ T : Matrix Label Label ℂ, T.rank ≤ 4 ∧ (∀ i, T i i = 1) ∧
      (∀ i j, i ≠ j → T i j * T j i = 1/5) ∧
      ∀ i j, T i j = (σ (S.triple a i j) / S.triple a i j) * (S.dephaseAt a).signGram i j := by
  let G := (S.dephaseAt a).signGram
  let d (i j : Label) := σ (G i j) / G i j
  have nz (i j : Label) : G i j ≠ 0 := (S.dephaseAt a).overlap_nonzero i j
  have opp (i j : Label) : G i j * G j i = if i = j then 1 else 1/5 :=
    (S.dephaseAt a).overlap_reciprocal i j
  have fifth : σ (1/5) = 1/5 := by rw [map_div₀, map_one, map_ofNat]
  have cancel (i j : Label) : d i j * d j i = 1 := by
    unfold d
    rw [div_mul_div_comm, ← map_mul, opp]
    split
    · rw [map_one, div_one]
    · rw [fifth, div_self (by norm_num)]
  let T := diagonal (d a) * G.map σ * diagonal (fun j => d j a)
  have entry (i j : Label) : T i j = d a i * σ (G i j) * d j a := by
    simp only [T, mul_diagonal, diagonal_mul, Matrix.map_apply]
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
      ((S.dephaseAt a).signGram_map_rank σ))
  · intro i
    rw [entry, show G i i = 1 from (S.dephaseAt a).unit i, map_one, mul_one, cancel]
  · intro i j hij
    rw [entry, entry]
    calc
      _ = (d a i * d i a) * (d a j * d j a) * σ (G i j * G j i) := by
        rw [map_mul]
        ring
      _ = 1/5 := by rw [cancel, cancel, opp, if_neg hij, fifth, one_mul, one_mul]
  · intro i j
    have tr : S.triple a i j = G a i * G i j * G j a := by
      change S.triple a i j = (S.dephaseAt a).triple a i j
      rw [triple_trace, triple_trace, dephase_projector, dephase_projector, dephase_projector]
    have ratio : σ (S.triple a i j) / S.triple a i j = d a i * d i j * d j a := by
      unfold d
      rw [tr, map_mul, map_mul, div_mul_div_comm, div_mul_div_comm]
    have mid : σ (G i j) = d i j * G i j := (div_mul_cancel₀ _ (nz i j)).symm
    rw [entry, ratio, mid]
    change d a i * (d i j * G i j) * d j a = d a i * d i j * d j a * G i j
    ring

end Sic4.SIC
