import Sic4.GroupJoint

/-! Walsh inversion for the probabilities in the four joint eigenspaces.
Each of the four possible heavy coordinates occurs on a single orbit. -/
noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC) {U V : Mat} {σ τ : Equiv.Perm Label}

def heavy (U V : Mat) (ε δ : ℂ) : Finset Label :=
  Finset.univ.filter fun i => S.signHalf U rootFive i = ε ∧ S.signHalf V rootFive i = δ

private theorem projected_nonneg (E : Mat) (eh : Eᴴ = E) (ei : E * E = E)
    (i : Label) : 0 ≤ (E * S.P i).trace.re := by
  let v := E *ᵥ S.v i
  have hm : (E * S.P i).trace = star v ⬝ᵥ v := by
    calc
      _ = (E * S.P i * Eᴴ).trace := by rw [trace_mul_cycle, eh, ei]
      _ = _ := by
        rw [P, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, trace_vecMulVec, dotProduct_comm]
  rw [hm, dotProduct]
  simp only [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    show (Complex.ofReal : ℝ → ℂ) = Complex.ofRealHom from rfl, ← map_sum]
  rw [Complex.ofRealHom_eq_coe, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem joint_formula (U V : Mat) (ε δ : ℂ) (i : Label) :
    4 * rootFive * (joint U V ε δ * S.P i).trace = rootFive +
      ε * S.signHalf U rootFive i + δ * S.signHalf V rootFive i +
      ε * δ * S.signHalf (U * V) rootFive i := by
  simp only [joint, eigHalf, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, add_mul, mul_add,
    trace_add, trace_smul, smul_eq_mul, S.tr_P, signHalf]
  ring

private theorem sign_square {x : ℂ} (h : x = 1 ∨ x = -1) : x^2 = 1 := by
  rcases h with rfl | rfl <;> norm_num

namespace JointData
variable {S} (d : S.JointData U V σ τ)
include d

/-- Positivity rules out the Walsh sign pattern whose smallest entry
would be (1 - 3/√5)/4. -/
theorem product_sign (i : Label) : S.signHalf (U*V) rootFive i =
    S.signHalf U rootFive i * S.signHalf V rootFive i := by
  let a := S.signHalf U rootFive i
  let b := S.signHalf V rootFive i
  have ha : a^2 = 1 := sign_square (d.first.signs i)
  have hb : b^2 = 1 := sign_square (d.second.signs i)
  have hc : S.signHalf (U*V) rootFive i ^ 2 = (a*b)^2 := by
    rw [mul_pow, ha, hb, one_mul, sign_square (d.signs i)]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hc).resolve_right ?_
  intro hn
  obtain ⟨eh, ei, _⟩ :=
    d.joint_rank_one (-a) (-b) (by rw [neg_sq, ha]) (by rw [neg_sq, hb])
  have hp := S.projected_nonneg _ eh ei i
  have eq := S.joint_formula U V (-a) (-b) i
  rw [hn] at eq
  have ex : 4 * rootFive * (joint U V (-a) (-b) * S.P i).trace = rootFive - 3 := by
    rw [eq]
    change rootFive + -a*a + -b*b + -a * -b * -(a*b) = _
    rw [neg_mul, ← sq, ha, neg_mul, ← sq, hb, neg_mul_neg, mul_neg, ← sq, mul_pow, ha, hb]
    ring
  have er := congrArg Complex.re ex
  simp [rootFive] at er
  have nn := mul_nonneg (Real.sqrt_nonneg (5:ℝ)) hp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem indicator_formula (ε δ : ℂ) (he : ε^2 = 1) (hd : δ^2 = 1) (i : Label) :
    4 * rootFive * (joint U V ε δ * S.P i).trace = rootFive - 1 +
      (if i ∈ S.heavy U V ε δ then (4 : ℂ) else 0) := by
  let a := S.signHalf U rootFive i
  let b := S.signHalf V rootFive i
  have ha : a^2 = ε^2 := (sign_square (d.first.signs i)).trans he.symm
  have hb : b^2 = δ^2 := (sign_square (d.second.signs i)).trans hd.symm
  have zz : (1 + ε*a)*(1 + δ*b) = if i ∈ S.heavy U V ε δ then (4:ℂ) else 0 := by
    split
    · rename_i h
      obtain ⟨e, f⟩ := (Finset.mem_filter.mp h).2
      rw [show a = ε from e, show b = δ from f, ← sq, he, ← sq, hd]
      norm_num
    · rename_i h
      by_cases e : a = ε
      · have f : b ≠ δ := fun q => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, q⟩)
        rw [(sq_eq_sq_iff_eq_or_eq_neg.mp hb).resolve_left f, mul_neg, ← sq, hd,
          add_neg_cancel, mul_zero]
      · rw [(sq_eq_sq_iff_eq_or_eq_neg.mp ha).resolve_left e, mul_neg, ← sq, he,
          add_neg_cancel, zero_mul]
  rw [S.joint_formula, d.product_sign, ← zz]
  unfold a b
  ring

theorem masses (ε δ : ℂ) (he : ε^2 = 1) (hd : δ^2 = 1) (i : Label) :
    (joint U V ε δ * S.P i).trace = if i ∈ S.heavy U V ε δ then
      (1 + 3 / rootFive) / 4 else (1 - 1 / rootFive) / 4 := by
  have nz : rootFive ≠ 0 := by
    intro h
    have q := sq_rootFive
    rw [h] at q
    norm_num at q
  apply mul_left_cancel₀ (mul_ne_zero (show (4:ℂ) ≠ 0 by norm_num) nz)
  rw [d.indicator_formula ε δ he hd i]
  split <;> field_simp <;> ring

theorem heavy_card (ε δ : ℂ) (he : ε^2 = 1) (hd : δ^2 = 1) :
    (S.heavy U V ε δ).card = 4 := by
  have h := congrArg (fun f : Label → ℂ => ∑ i, f i)
    (funext (d.indicator_formula ε δ he hd))
  simp only [← Finset.mul_sum, S.sum_tr, (d.joint_rank_one ε δ he hd).2.2.1,
    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Label, Fintype.card_fin, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter] at h
  push_cast at h
  have hc : ((S.heavy U V ε δ).card : ℂ) = 4 := by linear_combination -h / 4
  exact_mod_cast hc


omit d in
private theorem cross_sign {X Y : Mat} {π : Equiv.Perm Label} (ru : S.PermutesRays Y π)
    (hu : Yᴴ * Y = 1) (c : X * Y = Y * X) (i : Label) :
    S.signHalf X rootFive (π i) = S.signHalf X rootFive i := by
  rw [signHalf, signHalf, ← S.projector_action ru i, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, c, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hu, one_mul]

theorem heavy_orbit (i : Label) :
    S.heavy U V (S.signHalf U rootFive i) (S.signHalf V rootFive i) =
      {i, σ i, τ i, σ (τ i)} := by
  let ε := S.signHalf U rootFive i
  let δ := S.signHalf V rootFive i
  have hs : σ (τ i) ≠ i := d.free i
  have hc : σ i ≠ τ i := by
    intro eq
    exact hs (by rw [← eq, d.first.period])
  have hy : σ i ≠ σ (τ i) := fun h => d.second.free i (σ.injective h).symm
  have hn : τ i ≠ σ (τ i) := (d.first.free _).symm
  have h4 : ({i, σ i, τ i, σ (τ i)} : Finset Label).card = 4 := by
    simp [hc, hy, hn, (d.first.free i).symm, (d.second.free i).symm, hs.symm]
  have uu (x : Label) : S.signHalf V rootFive (σ x) = S.signHalf V rootFive x :=
    cross_sign d.first.action d.first.unitary d.commuting.symm x
  have vv (x : Label) : S.signHalf U rootFive (τ x) = S.signHalf U rootFive x :=
    cross_sign d.second.action d.second.unitary d.commuting x
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;>
      simp only [heavy, Finset.mem_filter, Finset.mem_univ, d.first.sameSign, d.second.sameSign,
        uu, vv, and_self]
  · rw [h4, d.heavy_card ε δ (sign_square (d.first.signs i)) (sign_square (d.second.signs i))]

end JointData
end Sic4.SIC
