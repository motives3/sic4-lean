import Sic4.DyadicPair

/-! A five-label alternating quotient and the sum of its unsymmetrized entries. -/
namespace Sic4.Dyadic
open Finset

variable {F : Type} [Field F] [CharP F 2]

private theorem five_wedge_full (p z a b : Fin 5 → F)
    (eq : ∀ i j, p i*a j + a i*p j + z i*b j + b i*z j = if i=j then 0 else 1) :
    (∑ i, p i) = 0 ∧ (∑ i, z i) = 0 ∧ (∑ i, p i*z i) = 0 ∧
    (∑ i, p i*a i) = 1 ∧ (∑ i, z i*b i) = 1 := by
  -- Adjoin two labels and a third pair. The new coordinates are (0,1)
  -- and (1,1) on the added labels, and (1,0) on each original label.
  let pad (x y : F) (s : Fin 5 → F) : Fin 7 → F := Fin.cons x (Fin.cons y s)
  let t (s : Fin 5 → F) := pad 0 0 s
  let u := pad 0 1 (fun _ => 1)
  let v := pad 1 1 (fun _ => 0)
  let M : Matrix (Fin 7) (Fin 6) F :=
    Matrix.of fun i => ![t p i, t a i, t z i, t b i, u i, v i]
  let L : Matrix (Fin 6) (Fin 7) F :=
    Matrix.of fun j i => ![t a i, t p i, t b i, t z i, v i, u i] j
  have nz₀ : ∀ i : Fin 5, (0 : Fin 7) ≠ i.succ.succ := by decide
  have nz₁ : ∀ i : Fin 5, (1 : Fin 7) ≠ i.succ.succ := by decide
  have prod : ∀ i j, (M * L) i j = (if i = j then 0 else 1) := by
    intro i j
    rw [Matrix.mul_apply]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [Fin.sum_univ_succ, M, L, t, u, v, pad]
      | succ j =>
        induction j using Fin.cases <;> simp [Fin.sum_univ_succ, M, L, t, u, v, pad]
        exact nz₀ _
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp [Fin.sum_univ_succ, M, L, t, u, v, pad]
        | succ j =>
          induction j using Fin.cases <;>
            simp [Fin.sum_univ_succ, M, L, t, u, v, pad, CharTwo.add_self_eq_zero]
          exact nz₁ _
      | succ i =>
        induction j using Fin.cases with
        | zero => simp [Fin.sum_univ_succ, M, L, t, u, v, pad]
        | succ j =>
          induction j using Fin.cases with
          | zero =>
            simp [Fin.sum_univ_succ, M, L, t, u, v, pad]
            exact (nz₁ i).symm
          | succ j =>
            simp [Fin.sum_univ_succ, M, L, t, u, v, pad]
            rw [← eq]
            ring
  have rev := reverse_product M L prod
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Matrix.mul_apply, Fin.sum_univ_succ, M, L, t, u, pad] using
      congrArg (fun Z => Z 1 4) rev
  · simpa [Matrix.mul_apply, Fin.sum_univ_succ, M, L, t, u, pad] using
      congrArg (fun Z => Z 3 4) rev
  · simpa [Matrix.mul_apply, Fin.sum_univ_succ, M, L, t, pad] using
      congrArg (fun Z => Z 1 2) rev
  · simpa [Matrix.mul_apply, Fin.sum_univ_succ, M, L, t, pad] using
      congrArg (fun Z => Z 1 1) rev
  · simpa [Matrix.mul_apply, Fin.sum_univ_succ, M, L, t, pad] using
      congrArg (fun Z => Z 3 3) rev

/-- Two alternating pairs giving the off-diagonal matrix on five labels
have zero column sums and mutually orthogonal first columns. -/
theorem five_wedge (p z a b : Fin 5 → F)
    (eq : ∀ i j, p i*a j + a i*p j + z i*b j + b i*z j = if i=j then 0 else 1) :
    (∑ i, p i) = 0 ∧ (∑ i, z i) = 0 ∧ (∑ i, p i*z i) = 0 := by
  obtain ⟨hp,hz,hpz,_⟩ := five_wedge_full p z a b eq
  exact ⟨hp,hz,hpz⟩

/-- Absorb the square correction into the second alternating pair.
The vanishing sums annihilate all four terms of the total of B. -/
theorem five_total (p z a b c d : Fin 5 → F) (B : Fin 5 → Fin 5 → F)
    (form : ∀ i j, B i j = p i*a j + z i*b j + c i*p j + d i*z j)
    (eq : ∀ i j, (B i j + B j i) + (p i^2*z j + z i*p j^2) = if i=j then 0 else 1) :
    (∑ i, ∑ j, B i j) = 0 ∧ (∑ i, p i) = 0 ∧ (∑ i, z i) = 0 ∧ (∑ i, p i*z i) = 0 := by
  have wedge := five_wedge p z (fun i => a i + c i) (fun i => b i + d i + p i^2) (by
    intro i j
    rw [← eq, form i j, form j i]
    ring)
  refine ⟨?_, wedge⟩
  simp only [form, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    wedge.1, wedge.2.1, mul_zero, zero_mul, add_zero]

/-- With a binary second direction the square correction has trace zero,
whereas the five prescribed diagonal entries have trace one. -/
theorem five_trace (p z a b : Fin 5 → F) (bin : ∀ i, z i ^ 2 = z i)
    (diag : ∀ i, p i*a i + z i*b i = 1)
    (eq : ∀ i j, p i*a j + a i*p j + z i*b j + b i*z j + (p i^2*z j + z i*p j^2) =
      if i=j then 0 else 1) : False := by
  obtain ⟨_,_,orth,pa,zb⟩ := five_wedge_full p z a (fun i => b i + p i^2) (by
    intro i j
    rw [← eq]
    ring)
  have corr : (∑ i, z i * p i^2) = 0 := by
    calc
      _ = ∑ i, (p i*z i)^2 := Finset.sum_congr rfl fun i _ => by
        rw [mul_pow, bin i, mul_comm]
      _ = (∑ i, p i*z i)^2 := by simp [Fin.sum_univ_succ, add_sq, CharTwo.two_eq_zero]
      _ = 0 := by rw [orth]; simp
  simp only [mul_add, sum_add_distrib, corr, add_zero] at zb
  have tr : (∑ i, (p i * a i + z i * b i)) = ∑ _ : Fin 5, (1:F) :=
    Finset.sum_congr rfl fun i _ => diag i
  rw [sum_add_distrib, pa, zb] at tr
  rw [CharTwo.add_self_eq_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at tr
  exact (by decide : ¬ (2 : ℕ) ∣ 5) ((CharP.cast_eq_zero_iff F 2 5).mp tr.symm)

end Sic4.Dyadic
