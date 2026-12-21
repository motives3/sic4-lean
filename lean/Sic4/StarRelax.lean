import Sic4.LinkScore

/-! A rank-four reciprocal array need not come from a Hermitian Gram.
Field embeddings preserve the reciprocal equations. -/

noncomputable section
namespace Sic4.Link
open Finset Matrix

theorem upper_cube (S : SIC) (a b : Label) (ab : a ≠ b) :
    cubic S a b ≤ 6 := by
  rw [← sum_x_sq S a b ab]
  refine sum_le_sum ?_
  intro k hk
  obtain ⟨kb,ka⟩ : k ≠ b ∧ k ≠ a := by simpa [away] using hk
  have le := below_one S a b k ab ka.symm kb.symm
  simpa only [← pow_succ,mul_one] using mul_le_mul_of_nonneg_left le (sq_nonneg (x S a b k))

theorem physical_bound (S : SIC) (a b : Label) (ab : a ≠ b) :
    -3 < weight S a b := by
  have rt : (15 : ℝ) / 7 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [weight]
  linarith [upper_cube S a b ab]

private theorem mapped_dot (σ : ℂ →+* ℂ) (v w : Vec) :
    (fun i => σ (v i)) ⬝ᵥ (fun i => σ (w i)) = σ (v ⬝ᵥ w) := by
  simp only [dotProduct,map_sum,map_mul]

def twist (σ : ℂ →+* ℂ) (R : Reciprocal ℂ (1/5)) : Reciprocal ℂ (1/5) where
  u i k := σ (R.u i k)
  v i k := σ (R.v i k)
  unit i := by rw [mapped_dot,R.unit,map_one]
  angle i j ij := by rw [mapped_dot,mapped_dot,← map_mul,R.angle i j ij,map_div₀,map_one,map_ofNat]
  ne := by norm_num

theorem twist_entries (σ : ℂ →+* ℂ) (S : SIC) :
    (twist σ S.reciprocal).gram = (fun i j => σ (Flow.g S i j)) := by
  funext i j
  exact mapped_dot σ (star (S.v i)) (S.v j)

end Sic4.Link
