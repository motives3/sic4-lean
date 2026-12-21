import Sic4.ThirdEntryDef

/-! The eigenbasis entries obey the SIC second moments. Weight-zero
monomials are constant on the three-point orbits, so it suffices to
sum once over each of the five representatives and the fixed line. -/
noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC) {W : Mat} {σ : Equiv.Perm Label} {a : Label}

theorem entry_tr_pair (B : Mat) (h2 : B * Bᴴ = 1) (x y : Label) (hn : x ≠ y) :
    (S.entryRay B x * S.entryRay B y).trace = 1/5 := by
  unfold entryRay
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (Bᴴ * S.P x) B Bᴴ, h2, mul_one, trace_mul_comm]
  simp only [← Matrix.mul_assoc, h2, one_mul, S.tr_pair, if_neg hn]

theorem entry_minor (B : Mat) (x : Label) (i j k l : Fin 4) :
    S.entryRay B x i j * S.entryRay B x k l =
      S.entryRay B x i l * S.entryRay B x k j := by
  simp only [entryRay, P, mul_vecMulVec, vecMulVec_mul, vecMulVec_apply]
  ring

private def test (B : Mat) (i j : Fin 4) : Mat := B * single j i 1 * Bᴴ

private theorem entry_test (B : Mat) (i j : Fin 4) (x : Label) :
    (test B i j * S.P x).trace = S.entryRay B x i j := by
  unfold test entryRay
  rw [Matrix.mul_assoc, ← trace_mul_cycle (single j i 1) _ B,
    Matrix.mul_assoc, trace_single_mul, one_smul]

private theorem test_tr (B : Mat) (h1 : Bᴴ * B = 1) (i j : Fin 4) :
    (test B i j).trace = if i=j then 1 else 0 := by
  rw [test, trace_mul_cycle, h1, one_mul]
  split
  · subst j; simp
  · rename_i h; exact trace_single_eq_of_ne j i 1 (Ne.symm h)

private theorem test_prod (B : Mat) (h1 : Bᴴ * B = 1) (i j k l : Fin 4) :
    (test B i j * test B k l).trace =
      (if i=l then 1 else 0) * (if k=j then 1 else 0) := by
  unfold test
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (B * single j i 1) Bᴴ B, h1, mul_one, trace_mul_comm]
  simp only [← Matrix.mul_assoc, h1, one_mul, trace_single_mul, one_smul]
  by_cases e : i = l
  · subst l
    by_cases f : k = j
    · subst k; simp
    · rw [single_apply_of_col_ne _ _ f, if_neg f, mul_zero]
  · rw [single_apply_of_row_ne (Ne.symm e), if_neg e, zero_mul]

theorem entry_moment (B : Mat) (h1 : Bᴴ * B = 1) (i j k l : Fin 4) :
    (∑ x, S.entryRay B x i j * S.entryRay B x k l) = (4/5:ℂ) *
      ((if i=j then 1 else 0)*(if k=l then 1 else 0) +
       (if i=l then 1 else 0)*(if k=j then 1 else 0)) := by
  have h := S.second_moment (test B i j) (test B k l)
  simp only [S.entry_test, test_tr B h1, test_prod B h1] at h
  linear_combination h / 5

private theorem eigen_unit (w : ℂ) (hw : w^2 + w + 1 = 0) (hs : star w = w^2) (j : Fin 4) :
    eigen3 w j * star (eigen3 w j) = 1 := by
  have h : w*w^2 = 1 := by linear_combination (w-1) * hw
  fin_cases j <;> simp [eigen3, hs, h]
  rw [← mul_pow, h, one_pow]

private theorem eigen_left (B : Mat) (w : ℂ) (h1 : Bᴴ * B = 1) (h2 : B * Bᴴ = 1)
    (hb : ∀ j k : Fin 4, (W * B) j k = eigen3 w k * B j k) :
    Bᴴ * W = diagonal (eigen3 w) * Bᴴ := by
  have he : W * B = B * diagonal (eigen3 w) := by
    ext j k
    rw [hb, mul_diagonal, mul_comm]
  calc
    _ = Bᴴ * W * (B * Bᴴ) := by rw [h2, mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ W, he, ← Matrix.mul_assoc, h1, one_mul]

variable {S}

theorem ThirdData.entries (d : S.ThirdData W σ a) (ho : orderOf σ = 3)
    (B : Mat) (w : ℂ) (h1 : Bᴴ * B = 1) (h2 : B * Bᴴ = 1)
    (hw : w^2 + w + 1 = 0) (hs : star w = w^2)
    (ha : S.entryRay B a = Matrix.single 0 0 1)
    (hb : ∀ j k : Fin 4, (W * B) j k = eigen3 w k * B j k) :
    S.ThirdEntries W σ a B w := by
  have e := eigen_left B w h1 h2 hb
  have act (i : Label) (j k : Fin 4) : S.entryRay B (σ i) j k =
      eigen3 w j * star (eigen3 w k) * S.entryRay B i j k := by
    have pe : S.P (σ i) = W * S.P i * Wᴴ := by
      rw [d.action, Matrix.mul_assoc, Matrix.mul_eq_one_comm.mp d.unit, mul_one]
    have r := congrArg Matrix.conjTranspose e
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      diagonal_conjTranspose] at r
    have eq : S.entryRay B (σ i) = diagonal (eigen3 w) * S.entryRay B i *
        diagonal (star (eigen3 w)) := by
      rw [entryRay, pe, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e,
        Matrix.mul_assoc _ Wᴴ B, r, entryRay]
      simp only [Matrix.mul_assoc]
    rw [eq, mul_diagonal, diagonal_mul, Pi.star_apply]
    ring
  refine ⟨?_, S.entry_minor B, ha, ?_, ?_, S.entry_tr_pair B h2, ?_, ?_, act⟩
  · intro x
    rw [entryRay, conjTranspose_mul, conjTranspose_mul, S.P_hermitian,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  · intro x hx
    have hn : a ≠ x := by
      intro he
      subst x
      have fix : σ a = a := (Finset.mem_filter.mp (show a ∈ fixed σ by simp [d.fixed_set])).2
      exact (Finset.mem_filter.mp hx).2.1.ne fix.symm
    have hp := S.entry_tr_pair B h2 a x hn
    rwa [ha, trace_single_mul, one_smul] at hp
  · intro x
    rw [entryRay, trace_mul_cycle, h2, one_mul, S.tr_P]
  · intro i j k l he
    have inv (x : Label) : S.entryRay B (σ x) i j * S.entryRay B (σ x) k l =
        S.entryRay B x i j * S.entryRay B x k l := by
      rw [act, act]
      calc
        _ = (eigen3 w i * eigen3 w k) * star (eigen3 w j) * star (eigen3 w l) *
            (S.entryRay B x i j * S.entryRay B x k l) := by ring
        _ = _ := by
          rw [he, mul_right_comm (eigen3 w j) (eigen3 w l), eigen_unit w hw hs,
            one_mul, eigen_unit w hw hs, one_mul]
    rw [add_comm, ← third_sum σ ho a d.fixed_set
      (fun x => S.entryRay B x i j * S.entryRay B x k l) inv, S.entry_moment B h1]
  · intro x
    rw [phase, ← one_mul (W * S.P x), ← h2, Matrix.mul_assoc,
      trace_mul_comm B, ← Matrix.mul_assoc Bᴴ W, e, entryRay]
    simp only [Matrix.mul_assoc, trace, diag_apply, diagonal_mul]

theorem ThirdEntries.tr_pair {B : Mat} {w : ℂ} (d : S.ThirdEntries W σ a B w)
    (x y : Label) (hx : x ∈ thirdReps σ) (hy : y ∈ thirdReps σ)
    (hne : x ≠ y) (ho : orderOf σ = 3) :
    (S.entryRay B x * S.entryRay B y).trace + (S.entryRay B x * S.entryRay B (σ y)).trace +
      (S.entryRay B x * S.entryRay B (σ (σ y))).trace = 3/5 := by
  have cub : σ (σ (σ y)) = y := by
    change (σ ^ 3) y = y
    rw [← ho, pow_orderOf_eq_one]
    rfl
  have h := (Finset.mem_filter.mp hx).2
  have k := (Finset.mem_filter.mp hy).2
  have h1 : x ≠ σ y := by
    intro e
    rw [e, cub] at h
    exact (lt_asymm k.1 h.2)
  have h2 : x ≠ σ (σ y) := by
    intro e
    rw [e, cub] at h
    exact (lt_asymm k.2 h.1)
  rw [d.pair _ _ hne, d.pair _ _ h1, d.pair _ _ h2]
  norm_num

end Sic4.SIC
