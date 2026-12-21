import Sic4.TernaryIntegral

/-! The symmetric anchor convention for an arbitrary reciprocal matrix. -/
namespace Sic4.SIC
open IsLocalRing FourierTail Matrix

variable {K : Type} [Field K] (V : ValuationSubring K) [CharP (ResidueField V) 3]

private theorem root_unit {q : K} (e : q^2 = 5) : q ≠ 0 ∧ q ∈ V ∧ q⁻¹ ∈ V := by
  have five : Reduces V 5 5 := by simpa using reduces_nat V 5
  have nz := (PoleReduction.Ground.five (V := V) ⟨.inr inferInstance⟩).out
  have n : (5 : K) ≠ 0 := by
    intro h
    rw [h] at five
    exact nz (five.unique ⟨0,rfl,map_zero _⟩)
  have hn : q ≠ 0 := by intro h; rw [h,sq,zero_mul] at e; exact n e.symm
  have mem : q ∈ V := by
    rcases V.mem_or_inv_mem q with h|h
    · exact h
    have r := V.mul_mem _ _ five.mem h
    rwa [← e,sq,mul_inv_cancel_right₀ hn] at r
  have hi := V.mul_mem _ _ mem (five.inv nz).mem
  rw [← e,sq,mul_inv,← mul_assoc,mul_inv_cancel₀ hn,one_mul] at hi
  exact ⟨hn,mem,hi⟩

/-- It suffices to normalize the off-diagonal entries in one row.
The opposite column then has the same normalization by reciprocity. -/
theorem scaled_units_three {q : K} (root : q^2 = 5)
    (T : Matrix Label Label K) (rk : T.rank ≤ 4) (diag : ∀ i, T i i = q)
    (opp : ∀ i j, i ≠ j → T i j * T j i = 1)
    (a : Label) (row : ∀ j, j ≠ a → T a j = 1) :
    ∀ i j, T i j ∈ V ∧ (T i j)⁻¹ ∈ V := by
  obtain ⟨qn,mem,inv⟩ := root_unit V root
  let d := T a
  have u (i) : d i ≠ 0 ∧ d i ∈ V ∧ (d i)⁻¹ ∈ V := by
    by_cases h : i = a
    · rw [h,show d a = q from diag a]; exact ⟨qn,mem,inv⟩
    rw [show d i = 1 from row i h,inv_one]
    exact ⟨one_ne_zero,V.one_mem,V.one_mem⟩
  let G := diagonal d * T * diagonal (fun i => (d i * q)⁻¹)
  have g (i j) : G i j = d i * T i j / (d j * q) := by
    unfold G
    rw [mul_diagonal, diagonal_mul, div_eq_mul_inv]
  have low : G.rank ≤ 4 := (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans rk)
  have gd (i) : G i i = 1 := by rw [g,diag,div_self (mul_ne_zero (u i).1 qn)]
  have gp (i j) (ne : i ≠ j) : G i j * G j i = 1/5 := by
    rw [g,g,div_mul_div_comm,mul_mul_mul_comm (d i),opp _ _ ne,mul_one,
      mul_mul_mul_comm (d j) q,mul_comm (d j) (d i),← sq,root]
    simpa only [mul_one] using mul_div_mul_left (1 : K) 5 (mul_ne_zero (u i).1 (u j).1)
  have ne : (1:K)/5 ≠ 1 := by
    intro e
    have h := (div_eq_iff (root ▸ pow_ne_zero 2 qn : (5:K) ≠ 0)).mp e
    have one : Reduces V 1 1 := ⟨1,rfl,map_one _⟩
    have five : Reduces V 5 5 := by simpa using reduces_nat V 5
    rw [one_mul] at h
    rw [h] at one
    have h3 : (3 : ResidueField V) = 0 := by simpa using CharP.cast_eq_zero (ResidueField V) 3
    apply (one_ne_zero : (1 : ResidueField V) ≠ 0)
    linear_combination five.unique one - h3
  obtain ⟨R,eq⟩ := Reciprocal.of_gram_rank_le G low gd gp ne
  have ga (i) : R.gram a i = 1 := by
    change R.gramMatrix a i = 1
    rw [eq,g,show d a = q from diag a, mul_comm, div_self (mul_ne_zero (u i).1 qn)]
  have all (i j) : T i j ∈ V := by
    have hh := integral_three V R ga i j
    change R.gramMatrix i j ∈ V at hh
    rw [eq,g] at hh
    have p := V.mul_mem _ _ (u i).2.2 (V.mul_mem _ _ hh (V.mul_mem _ _ (u j).2.1 mem))
    rwa [div_mul_cancel₀ _ (mul_ne_zero (u j).1 qn),inv_mul_cancel_left₀ (u i).1] at p
  intro i j
  refine ⟨all i j,?_⟩
  by_cases e : i = j
  · rw [e,diag]; exact inv
  rw [inv_eq_of_mul_eq_one_right (opp i j e)]
  exact all j i

end Sic4.SIC
