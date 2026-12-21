import Sic4.SignGauge
import Sic4.SignComparison
import Sic4.GoodEdges

/-! For a discrepancy by signs, a pair of adjacent unchanged edges
determines the whole array. Squared phases at a single mark suffice
when the two edges through it are good. -/
noncomputable section
namespace Sic4.SIC
open Matrix Finset

variable (S : SIC)

private theorem from_mark (a b c : Label) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (T : Matrix Label Label ℂ) (rt : T.rank ≤ 4)
    (diag : ∀ i, T i i = 1) (pair : ∀ i j, i ≠ j → T i j * T j i = 1/5)
    (q : Label → Label → ℂ)
    (form : ∀ i j, q i j = (if i = j then 1 else (Real.sqrt 5 : ℂ)) * T i j)
    (sg : ∀ i j, q i j = S.trianglePhase a i j ∨ q i j = -S.trianglePhase a i j)
    (same : ∀ i ∈ ({a,b,c} : Finset Label), ∀ j, q i j = S.trianglePhase a i j) :
    ∀ i j, q i j = S.trianglePhase a i j := by
  have nz (i j : Label) : (if i = j then 1 else (Real.sqrt 5 : ℂ)) ≠ 0 := by
    split <;> norm_num
  have eq : (S.dephaseAt a).signGram = T := by
    refine (S.dephaseAt a).sign_gram_unique T rt diag pair ?_ {a,b,c} ?_ ?_
    · intro i j
      have h := sg i j
      rw [form,S.dephase_trianglePhase,← mul_neg] at h
      exact h.imp (mul_left_cancel₀ (nz i j)) (mul_left_cancel₀ (nz i j))
    · simp [ab,ac,bc]
    · intro i hi j
      have h := same i hi j
      rw [form,S.dephase_trianglePhase] at h
      exact mul_left_cancel₀ (nz i j) h.symm
  intro i j
  rw [form,S.dephase_trianglePhase,eq]

theorem adjacent_marks (T : SIC) {a b c : Label} (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c)
    (sq : ∀ i j, T.trianglePhase a i j ^ 2 = S.trianglePhase a i j ^ 2)
    (brow : ∀ k, T.trianglePhase a b k = S.trianglePhase a b k)
    (crow : ∀ k, T.trianglePhase a c k = S.trianglePhase a c k) :
    S.EquivalentVia T 1 := by
  have eq := S.from_mark a b c ab ac bc (T.dephaseAt a).signGram
    (T.dephaseAt a).signGram_rank (T.dephaseAt a).unit (T.dephaseAt a).signGram_pair
    (T.trianglePhase a) (T.dephase_trianglePhase a)
    (fun i j => sq_eq_sq_iff_eq_or_eq_neg.mp (sq i j)) (by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · simp
      · exact brow
      · exact crow)
  apply (S.equivalentVia_iff_triple T 1 a).mpr
  intro i j
  have d := S.trianglePhase_ratio T a i j
  rw [eq,div_self (S.trianglePhase_ne_zero a i j),triangleRatio] at d
  exact ((div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (S.overlap_nonzero a i)
    (S.overlap_nonzero i j)) (S.overlap_nonzero j a))).mp d.symm).symm

/-- Only squares through a are compared. Good edges are required on S alone. -/
theorem squares_at_good_pair (T : SIC) {a b c : Label}
    (ab : S.GoodEdge a b) (ac : S.GoodEdge a c) (bc : b ≠ c)
    (sq : ∀ i j, T.trianglePhase a i j ^ 2 = S.trianglePhase a i j ^ 2) :
    S.EquivalentVia T 1 := by
  have row (x : Label) (h : S.GoodEdge a x) :=
    S.good_edge_equal h (T.trianglePhase a x) (T.trianglePhase_right _ _)
      (T.trianglePhase_middle _ _) (fun k => sq_eq_sq_iff_eq_or_eq_neg.mp (sq x k))
      (T.phase_edge_sum h.1)
  exact S.adjacent_marks T ab.1 ac.1 bc sq (row b ab) (row c ac)

/-- No continuity or compatibility with conjugation is imposed on the field map. -/
theorem phase_sign_fixed_pair {a b c : Label} (ab : S.GoodEdge a b) (ac : S.GoodEdge a c)
    (bc : b ≠ c) (σ : ℂ →+* ℂ) (sq : σ (Real.sqrt 5 : ℂ) = (Real.sqrt 5 : ℂ))
    (h : ∀ i j, σ (S.trianglePhase a i j) = S.trianglePhase a i j ∨
      σ (S.trianglePhase a i j) = -S.trianglePhase a i j) :
    ∀ i j, σ (S.trianglePhase a i j) = S.trianglePhase a i j := by
  let T := (S.dephaseAt a).signGram.map σ
  have diag (i) : T i i = 1 := by
    change σ (overlap ((S.dephaseAt a).v i) ((S.dephaseAt a).v i)) = 1
    rw [unit,map_one]
  have pair (i j) (ne : i ≠ j) : T i j * T j i = 1/5 := by
    change σ ((S.dephaseAt a).signGram i j) * σ ((S.dephaseAt a).signGram j i) = _
    rw [← map_mul,signGram_pair _ _ _ ne,map_div₀,map_one,map_ofNat]
  have row (x : Label) (hx : S.GoodEdge a x) :
      ∀ k, σ (S.trianglePhase a x k) = S.trianglePhase a x k := by
    apply S.good_edge_equal hx _ (by simp) (by simp) (h x)
    rw [← map_sum,S.phase_edge_sum hx.1,map_mul,map_ofNat,sq]
  refine S.from_mark a b c ab.1 ac.1 bc T ((S.dephaseAt a).signGram_map_rank σ) diag pair
    (fun i j => σ (S.trianglePhase a i j)) ?_ h ?_
  · intro i j
    dsimp only [T,Matrix.map_apply]
    rw [dephase_trianglePhase,map_mul]
    by_cases e : i = j
    · rw [if_pos e,map_one]
    · rw [if_neg e,sq]
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · simp
    · exact row _ ab
    · exact row _ ac

end Sic4.SIC
