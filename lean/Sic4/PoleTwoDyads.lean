import Sic4.ReciprocalRank

/-!
Small reciprocal blocks over fields of characteristic other than two
and five. The equality constraint holds in the field. In characteristic
zero it also gives the obstruction at nine labels in dimension three.
-/

namespace Sic4

/-- Allow the residue-field bounds to be used directly in characteristic zero. -/
scoped instance neZeroFive {K : Type*} [Field K] [CharZero K] : NeZero (5 : K) :=
  ⟨by norm_num⟩

namespace PoleTwoDyads
open Matrix Finset

variable {ι K : Type*} [Fintype ι] [Field K] {N : Matrix ι ι K}

/-- A rank bound yields a factorization padded to any prescribed width. -/
theorem rank_factor {d : ℕ} (rk : N.rank ≤ d) :
    ∃ (V : Matrix ι (Fin d) K) (U : Matrix (Fin d) ι K), N = V * U := by
  classical
  let L := N.mulVecLin
  let M := LinearMap.range L
  let D := Fin (d - N.rank) → K
  have hd : Module.finrank K (M × D) = Module.finrank K (Fin d → K) := by
    rw [Module.finrank_prod]
    have hn : Module.finrank K M = N.rank := rfl
    have hp : Module.finrank K D = d - N.rank :=
      (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_fin _)
    rw [hn, hp, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hd
  let f : (ι → K) →ₗ[K] (Fin d → K) :=
    e.toLinearMap.comp ((LinearMap.inl K M D).comp L.rangeRestrict)
  let g : (Fin d → K) →ₗ[K] (ι → K) :=
    M.subtype.comp ((LinearMap.fst K M D).comp e.symm.toLinearMap)
  refine ⟨g.toMatrix', f.toMatrix', ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  change L x = (e.symm (e (L.rangeRestrict x, 0))).1.val
  rw [e.symm_apply_apply]
  rfl

/-- At the dimension bound the identity expands in the dyad basis.
The trace and its pairings give separate constraints on the coefficients. -/
theorem dyad_bound_field [NeZero (2 : K)] [NeZero (5 : K)]
    {d : ℕ} (P : ι → Matrix (Fin d) (Fin d) K)
    (tr : ∀ i, (P i).trace = 1)
    (pair : ∀ i j, i ≠ j → (P i * P j).trace = 1/5)
    (sq : ∀ i, (P i * P i).trace = 1) :
    Fintype.card ι ≤ d*d ∧ (Fintype.card ι = d*d → (d : K) * (d-1) * (d-4) = 0) := by
  classical
  have four : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2*2 by ring]
    exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
  have htr (z : ι → K) : (∑ i, z i • P i).trace = ∑ i, z i := by
    simp only [trace_sum, trace_smul, tr, smul_eq_mul, mul_one]
  have eval (z : ι → K) (j : ι) :
      5 * ((∑ i, z i • P i) * P j).trace = (∑ i, z i) + 4 * z j := by
    have hh (i : ι) :
        5 * (z i * (P i * P j).trace) = z i + if i = j then 4 * z i else 0 := by
      by_cases he : i = j
      · subst i; rw [sq, if_pos rfl]; ring
      · rw [pair i j he, if_neg he, add_zero, mul_left_comm, one_div,
          mul_inv_cancel₀ (NeZero.ne _), mul_one]
    simp only [sum_mul, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul,
      Finset.mul_sum, hh, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  have independent : LinearIndependent K P := by
    apply Fintype.linearIndependent_iff.mpr
    intro z hz j
    have ht := eval z j
    rw [hz, zero_mul, trace_zero, ← htr z, hz, trace_zero, mul_zero, zero_add] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_left four
  have dim : Module.finrank K (Matrix (Fin d) (Fin d) K) = d*d := by
    simp [Module.finrank_matrix]
  refine ⟨?_, ?_⟩
  · rw [← dim]
    exact independent.fintype_card_le_finrank
  intro hc
  by_cases hd : d = 0
  · rw [hd, Nat.cast_zero, zero_mul, zero_mul]
  letI : Nonempty ι := Fintype.card_pos_iff.mp (by
    rw [hc]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hd))
  let b : Module.Basis ι K (Matrix (Fin d) (Fin d) K) :=
    basisOfLinearIndependentOfCardEqFinrank independent (hc.trans dim.symm)
  let z : ι → K := fun i => b.repr 1 i
  have hb : (∑ i, z i • P i) = 1 := by
    have he : ⇑b = P := coe_basisOfLinearIndependentOfCardEqFinrank independent (hc.trans dim.symm)
    simpa only [he] using b.sum_repr 1
  have ht : (∑ i, z i) = (d : K) := by
    rw [← htr, hb, trace_one, Fintype.card_fin]
  have hz (j : ι) : 4 * z j = 5 - d := by
    have ee := eval z j
    rw [hb, one_mul, tr, mul_one, ht] at ee
    linear_combination -ee
  have he : 4 * (d : K) = (d : K)*d*(5-d) := by
    calc
      _ = ∑ i, 4 * z i := by rw [← Finset.mul_sum, ht]
      _ = ∑ _i : ι, (5-(d : K)) := Finset.sum_congr rfl fun i _ => hz i
      _ = _ := by rw [sum_const, card_univ, hc, nsmul_eq_mul, Nat.cast_mul]
  linear_combination he

private theorem equality_dimension [CharZero K] {d : ℕ}
    (hh : (d : K) * (d-1) * (d-4) = 0) : d = 0 ∨ d = 1 ∨ d = 4 := by
  rw [mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hh
  rcases hh with (h | h) | h
  · left; exact_mod_cast h
  · right; left; exact_mod_cast h
  · right; right; exact_mod_cast h

/-- In characteristic zero the equality dimension is determined in ℕ. -/
theorem dyad_bound [CharZero K] {d : ℕ} (P : ι → Matrix (Fin d) (Fin d) K)
    (tr : ∀ i, (P i).trace = 1)
    (pair : ∀ i j, i ≠ j → (P i * P j).trace = 1/5)
    (sq : ∀ i, (P i * P i).trace = 1) :
    Fintype.card ι ≤ d*d ∧ (Fintype.card ι = d*d → d = 0 ∨ d = 1 ∨ d = 4) := by
  obtain ⟨le,eq⟩ := dyad_bound_field P tr pair sq
  exact ⟨le, fun h => equality_dimension (eq h)⟩

variable (diag : ∀ i, N i i = 1) (opp : ∀ i j, i ≠ j → N i j * N j i = 1/5)
include diag opp

/-- The absolute cardinality bound and the field equation for equality. -/
theorem card_bound_field [NeZero (2 : K)] [NeZero (5 : K)] {d : ℕ} (rk : N.rank ≤ d) :
    Fintype.card ι ≤ d*d ∧ (Fintype.card ι = d*d → (d : K) * (d-1) * (d-4) = 0) := by
  obtain ⟨V,U,rfl⟩ := rank_factor rk
  let P := fun i => vecMulVec (U.col i) (V.row i)
  have ht (i : ι) : (P i).trace = 1 := by
    dsimp only [P]
    rw [trace_vecMulVec, dotProduct_comm]
    exact diag i
  have he (i j : ι) : (P i * P j).trace = (V * U) i j * (V * U) j i := by
    dsimp only [P]
    rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (U.col i)]
    rfl
  refine dyad_bound_field P ht (fun i j h => (he i j).trans (opp i j h)) ?_
  intro i
  rw [he, diag, one_mul]

/-- The absolute cardinality bound and its possible equality dimensions
for a reciprocal matrix of angle squared one fifth. -/
theorem card_bound [CharZero K] {d : ℕ} (rk : N.rank ≤ d) :
    Fintype.card ι ≤ d*d ∧ (Fintype.card ι = d*d → d = 0 ∨ d = 1 ∨ d = 4) := by
  obtain ⟨le,eq⟩ := card_bound_field diag opp rk
  exact ⟨le, fun h => equality_dimension (eq h)⟩

/-- At least two labels already force rank at least two. -/
theorem rank_ge_two [NeZero (2 : K)] [NeZero (5 : K)] (size : 2 ≤ Fintype.card ι) :
    2 ≤ N.rank := by
  by_contra! h
  have h₁ := (card_bound_field diag opp (show N.rank ≤ 1 by omega)).1
  omega

/-- Rank at most two allows at most three labels. -/
theorem card_le_three [NeZero (2 : K)] [NeZero (5 : K)] (rk : N.rank ≤ 2) :
    Fintype.card ι ≤ 3 := by
  obtain ⟨hl,he⟩ := card_bound_field diag opp rk
  by_contra! h
  have eq := he (by omega)
  push_cast at eq
  exact mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne (2 : K)) (by linear_combination -eq)

/-- Rank at most three allows at most eight labels. -/
theorem card_le_eight [CharZero K] (rk : N.rank ≤ 3) : Fintype.card ι ≤ 8 := by
  obtain ⟨hl,he⟩ := card_bound diag opp rk
  omega

theorem rank_ge_three [NeZero (2 : K)] [NeZero (5 : K)] (size : 4 ≤ Fintype.card ι) :
    3 ≤ N.rank := by
  by_contra! h
  have h₂ := card_le_three diag opp (by omega)
  omega

theorem rank_ge_four [CharZero K] (size : 9 ≤ Fintype.card ι) : 4 ≤ N.rank := by
  by_contra! h
  have h₃ := card_le_eight diag opp (by omega)
  omega

end PoleTwoDyads
end Sic4
