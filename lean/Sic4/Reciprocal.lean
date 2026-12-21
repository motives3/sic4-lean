import Sic4.Basic

/-! Reciprocal dyads over a field. No conjugation, positivity or
characteristic-zero hypothesis is used in the algebraic identities.
In particular the argument does not divide by 3. -/

noncomputable section
namespace Sic4
open Matrix Finset

abbrev MatK (K : Type*) := Matrix (Fin 4) (Fin 4) K

/-- A column and a covector for each label. Their evaluation is bilinear. -/
structure Reciprocal (K : Type*) [Field K] (c : K) where
  u : Label → Fin 4 → K
  v : Label → Fin 4 → K
  unit : ∀ i, v i ⬝ᵥ u i = 1
  angle : ∀ i j, i ≠ j → (v i ⬝ᵥ u j) * (v j ⬝ᵥ u i) = c
  ne : c ≠ 1

namespace Reciprocal
variable {K : Type*} [Field K] {c : K}

/-- Equivalent input format using the two trace equations directly. -/
def ofTraces (u v : Label → Fin 4 → K)
    (ht : ∀ i, (vecMulVec (u i) (v i)).trace = 1)
    (hp : ∀ i j, i ≠ j →
      (vecMulVec (u i) (v i) * vecMulVec (u j) (v j)).trace = c)
    (hne : c ≠ 1) : Reciprocal K c where
  u := u
  v := v
  unit i := by rw [← ht i, trace_vecMulVec, dotProduct_comm]
  angle i j ne := by
    rw [← hp i j ne, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (u i)]
  ne := hne

variable (R : Reciprocal K c)

def P (i : Label) : MatK K := vecMulVec (R.u i) (R.v i)

def gram (i j : Label) : K := R.v i ⬝ᵥ R.u j

@[simp] theorem tr_P (i : Label) : (R.P i).trace = 1 := by
  rw [P, trace_vecMulVec, dotProduct_comm, R.unit]

@[simp] theorem P_idem (i : Label) : R.P i * R.P i = R.P i := by
  rw [P, vecMulVec_mul_vecMulVec, R.unit, one_smul]

theorem minor (i : Label) (j k l m : Fin 4) :
    R.P i j k * R.P i l m = R.P i j m * R.P i l k := by
  simp only [P, vecMulVec_apply]
  ring

theorem tr_pair (i j : Label) :
    (R.P i * R.P j).trace = if i = j then 1 else c := by
  split
  · subst j
    rw [P_idem, tr_P]
  · rename_i h
    rw [P, P, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (R.u i), R.angle i j h]

theorem tr_combination (z : Label → K) :
    (∑ i, z i • R.P i).trace = ∑ i, z i := by
  simp only [trace_sum, trace_smul, tr_P, smul_eq_mul, mul_one]

theorem tr_combination_pair (z : Label → K) (j : Label) :
    ((∑ i, z i • R.P i) * R.P j).trace = c * (∑ i, z i) + (1-c)*z j := by
  have pair (i : Label) :
      z i * (R.P i * R.P j).trace = c*z i + (if i = j then (1-c)*z i else 0) := by
    rw [tr_pair]
    split <;> ring
  simp only [Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul, pair,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum]

/-- Taking the ordinary trace first works even when the all-ones vector
would be in the kernel of the formal constant-angle Gram matrix. -/
theorem independent : LinearIndependent K R.P := by
  apply Fintype.linearIndependent_iff.mpr
  intro z hz j
  have h := R.tr_combination_pair z j
  rw [hz, zero_mul, trace_zero, ← R.tr_combination z, hz, trace_zero,
    mul_zero, zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr R.ne.symm)

def basis : Module.Basis Label K (MatK K) :=
  basisOfLinearIndependentOfCardEqFinrank R.independent (by
    simp [Label, MatK, Module.finrank_matrix])

theorem expansion (A : MatK K) : ∃ z : Label → K, ∑ i, z i • R.P i = A := by
  refine ⟨fun i => R.basis.repr A i, ?_⟩
  have b : ⇑R.basis = R.P := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  simpa only [b] using R.basis.sum_repr A

theorem coordinates (A : MatK K) :
    (∑ i, (((A*R.P i).trace - c*A.trace)/(1-c)) • R.P i) = A := by
  obtain ⟨z, rfl⟩ := R.expansion A
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tr_combination_pair, tr_combination]
  congr 1
  apply (div_eq_iff (sub_ne_zero.mpr R.ne.symm)).mpr
  ring

theorem scaled_coordinates (A : MatK K) :
    (∑ i, ((A*R.P i).trace - c*A.trace) • R.P i) = (1-c) • A := by
  conv => rhs; rhs; rw [← R.coordinates A]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_div_cancel₀ _ (sub_ne_zero.mpr R.ne.symm)]

theorem entry_formula (A : MatK K) (k l : Fin 4) :
    (∑ i, (A*R.P i).trace * R.P i k l) =
      (1-c)*A k l + c*A.trace*(∑ i, R.P i k l) := by
  have h := congrArg (fun M : MatK K => M k l) (R.scaled_coordinates A)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib,
    ← mul_sum] at h
  linear_combination h

include R in
/-- The value of the angle is forced even in characteristic three.
The rank-one minor identity lets us compare two different matrix units;
taking only a trace here would lose information modulo three. -/
theorem forced_angle : 5 * c = 1 := by
  let s := ∑ i, R.P i 1 1
  have off : (∑ i, R.P i 1 0 * R.P i 0 1) = 1-c := by
    have h := R.entry_formula (single 0 1 1) 0 1
    rw [trace_single_eq_of_ne 0 1 _ (by decide), single_apply_same] at h
    simpa only [trace_single_mul, one_smul, mul_one, mul_zero, zero_mul, add_zero] using h
  have diag : (∑ i, R.P i 0 0 * R.P i 1 1) = c*s := by
    have h := R.entry_formula (single 0 0 1) 1 1
    rw [show (single 0 0 1 : MatK K) 1 1 = 0 by simp [Matrix.single]] at h
    simpa [trace_single_mul, s] using h
  have a : 1-c = c*s := by
    rw [← off, ← diag]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, R.minor i 0 1 1 0]
  have b : s = (1-c) + c*4*s := by
    have h := R.entry_formula 1 1 1
    simpa [s, trace_one] using h
  have ns : s ≠ 0 := by
    intro hs
    rw [hs, mul_zero] at a
    exact R.ne (sub_eq_zero.mp a).symm
  apply mul_right_cancel₀ ns
  linear_combination -a - b


include R in
theorem angle_ne_zero : c ≠ 0 := by
  intro h
  have hc := R.forced_angle
  rw [h, mul_zero] at hc
  exact zero_ne_one hc

theorem gram_ne (i j : Label) : R.gram i j ≠ 0 := by
  by_cases ne : i = j
  · rw [gram, ne, R.unit]
    exact one_ne_zero
  exact left_ne_zero_of_mul (by rw [R.angle i j ne]; exact R.angle_ne_zero :
    (R.v i ⬝ᵥ R.u j)*(R.v j ⬝ᵥ R.u i) ≠ 0)

theorem tight (hc : 5*c = 1) : (∑ i, R.P i) = (4:K) • (1 : MatK K) := by
  have h := R.scaled_coordinates 1
  have he : 1-c*4 = c := by linear_combination -hc
  have he' : 1-c = c*4 := by linear_combination -hc
  simp only [one_mul, tr_P, trace_one, Fintype.card_fin, Nat.cast_ofNat, he,
    ← Finset.smul_sum, he', MulAction.mul_smul] at h
  exact (smul_right_injective (MatK K) R.angle_ne_zero) h

theorem sum_tr (hc : 5*c = 1) (A : MatK K) :
    (∑ i, (A*R.P i).trace) = 4*A.trace := by
  rw [← trace_sum, ← Finset.mul_sum, R.tight hc, mul_smul_comm, mul_one, trace_smul,
    smul_eq_mul]

theorem gram_square (hc : 5*c = 1) (i j : Label) :
    (∑ k, R.gram i k * R.gram k j) = 4 * R.gram i j := by
  have term (k : Label) : R.gram i k * R.gram k j = R.v i ⬝ᵥ (R.P k *ᵥ R.u j) := by
    have act : R.P k *ᵥ R.u j = R.gram k j • R.u k := by
      rw [P, vecMulVec_mulVec]
      funext a
      exact mul_comm _ _
    rw [act, dotProduct_smul, smul_eq_mul, mul_comm]
    rfl
  simp only [term, ← dotProduct_sum, ← Matrix.sum_mulVec]
  rw [R.tight hc, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  rfl

theorem second_moment (hc : 5*c = 1) (A B : MatK K) :
    5 * (∑ i, (A*R.P i).trace * (B*R.P i).trace) =
      4 * (A*B).trace + 4 * A.trace * B.trace := by
  have h := congrArg (fun M : MatK K => (B*M).trace) (R.scaled_coordinates A)
  simp only [Finset.mul_sum, mul_smul_comm, trace_sum, trace_smul, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib] at h
  rw [trace_mul_comm B A, ← Finset.mul_sum, R.sum_tr hc B] at h
  linear_combination 5*h + (4*A.trace*B.trace-(A*B).trace)*hc

end Reciprocal

/-- The physical example specializes the second covector to the conjugate
of the first factor. The field-level statements above do not require it. -/
def SIC.reciprocal (S : SIC) : Reciprocal ℂ (1/5) :=
  Reciprocal.ofTraces S.v (fun i => star (S.v i)) S.tr_P
    (fun i j ne => (S.tr_pair i j).trans (if_neg ne)) (by norm_num)

@[simp] theorem SIC.reciprocal_P (S : SIC) (i : Label) : S.reciprocal.P i = S.P i := rfl

@[simp] theorem SIC.reciprocal_gram (S : SIC) (i j : Label) :
    S.reciprocal.gram i j = overlap (S.v i) (S.v j) := rfl

end Sic4
