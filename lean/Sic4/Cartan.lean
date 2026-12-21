import Sic4.ReciprocalRank

/-! Cartan contractions for dimension four. The common triangle coefficient
is written as 4*c, so the proof also applies in characteristic three. -/

noncomputable section
namespace Sic4.Reciprocal
open Matrix Finset

variable {K : Type*} [Field K] {c : K} (R : Reciprocal K c)

/-- Raw oriented triangle product, with labels allowed to coincide. -/
def triple (i j k : Label) : K := R.gram i j * R.gram j k * R.gram k i

def cartan (i j k : Label) : K := R.triple i j k - R.triple i k j

theorem triple_cycle (i j k : Label) : R.triple i j k = R.triple j k i := by
  unfold triple
  ring

theorem triple_trace (i j k : Label) :
    R.triple i j k = (R.P i * R.P j * R.P k).trace := by
  rw [P, P, P, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec,
    trace_vecMulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (R.u i)]
  unfold triple gram
  ring

theorem triple_opposite (i j k : Label) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    R.triple i j k * R.triple i k j = c^3 := by
  have pair (a b : Label) (h : a ≠ b) : R.gram a b * R.gram b a = c := R.angle a b h
  calc
    _ = (R.gram i j * R.gram j i) * (R.gram i k * R.gram k i) * (R.gram j k * R.gram k j) := by
      unfold triple
      ring
    _ = _ := by rw [pair i j ij, pair i k ik, pair j k jk]; ring

theorem cartan_trace (i j k : Label) :
    R.cartan i j k = ((R.P i * R.P j - R.P j * R.P i) * R.P k).trace := by
  rw [cartan, R.triple_trace, R.triple_trace, Matrix.sub_mul, trace_sub,
    trace_mul_cycle (R.P i) (R.P k) (R.P j)]

theorem cartan_cycle (i j k : Label) : R.cartan i j k = R.cartan j k i := by
  rw [cartan,cartan,R.triple_cycle i j k,R.triple_cycle j i k]

theorem cartan_swap (i j k : Label) : R.cartan i j k = -R.cartan i k j := by
  rw [cartan,cartan,neg_sub]

private theorem sandwich (i : Label) (A : MatK K) :
    R.P i * A * R.P i = (R.P i * A).trace • R.P i := by
  rw [P, vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    trace_vecMulVec, dotProduct_comm (R.u i)]

private theorem moment (A B : MatK K) :
    (∑ i, (A*R.P i).trace * (B*R.P i).trace) =
      4*c*((A*B).trace + A.trace*B.trace) := by
  apply mul_left_cancel₀ R.five_ne_zero
  rw [R.second_moment R.forced_angle]
  linear_combination -(4*((A*B).trace + A.trace*B.trace))*R.forced_angle

private theorem commutator_pair (i j k : Label) :
    ((R.P i * R.P j - R.P j * R.P i) * (R.P k * R.P i - R.P i * R.P k)).trace =
      R.triple i j k + R.triple i k j - 2 * (R.P i * R.P j).trace * (R.P i * R.P k).trace := by
  have a : ((R.P i * R.P j) * (R.P k * R.P i)).trace = R.triple i j k := by
    rw [← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc, R.P_idem, R.triple_trace]
  have b : ((R.P i * R.P j) * (R.P i * R.P k)).trace =
      (R.P i * R.P j).trace * (R.P i * R.P k).trace := by
    rw [← Matrix.mul_assoc, R.sandwich, smul_mul_assoc, trace_smul, smul_eq_mul]
  have m : ((R.P j * R.P i) * (R.P k * R.P i)).trace =
      (R.P i * R.P k).trace * (R.P i * R.P j).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc,
      R.sandwich, smul_mul_assoc, trace_smul, smul_eq_mul]
  have n : ((R.P j * R.P i) * (R.P i * R.P k)).trace = R.triple i k j := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.P i), R.P_idem,
      trace_mul_comm, R.triple_trace]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
    a, b, m, n]
  ring

/-- Two-step contraction, with no distinctness assumption. -/
theorem cartan_anchor (i j k : Label) :
    (∑ l, R.cartan i j l * R.cartan i l k) =
    4*c*(R.triple i j k + R.triple i k j -
      2 * (R.P i * R.P j).trace * (R.P i * R.P k).trace) := by
  have e (l : Label) : R.cartan i l k = R.cartan k i l := R.cartan_cycle k i l |>.symm
  simp only [e, R.cartan_trace]
  rw [R.moment, R.commutator_pair, trace_sub, trace_mul_comm (R.P i) (R.P j),
    sub_self, zero_mul, add_zero]

/-- Formula (4), for three distinct labels. -/
theorem cartan_triangle (i j k : Label) (ij : i ≠ j) (ik : i ≠ k) :
    (∑ l, R.cartan i j l * R.cartan i l k) =
    4*c*(R.triple i j k + R.triple i k j - 2*c^2) := by
  rw [R.cartan_anchor, R.tr_pair, R.tr_pair, if_neg ij, if_neg ik]
  ring

private theorem triple_sum (i j : Label) :
    (∑ p, R.triple p i j) = 4 * (R.P i * R.P j).trace := by
  simp only [R.triple_cycle _ i j, R.triple_trace]
  exact R.sum_tr R.forced_angle _

/-- Formula (5), including the diagonal. -/
theorem cartan_contraction (i j : Label) :
    (∑ p, ∑ q, R.cartan i p q * R.cartan j p q) =
      -2 * (4*c)^2 * (4 * (R.P i * R.P j).trace - 1) := by
  have row (p : Label) :
      (∑ q, R.cartan i p q * R.cartan j p q) =
      -(4*c*(R.triple p i j + R.triple p j i -
        2 * (R.P i * R.P p).trace * (R.P j * R.P p).trace)) := by
    have e (q : Label) : R.cartan i p q * R.cartan j p q =
        -(R.cartan p i q * R.cartan p q j) := by
      rw [R.cartan_cycle i p q, R.cartan_cycle j p q, R.cartan_swap p q i]
      ring
    simp only [e, Finset.sum_neg_distrib]
    rw [R.cartan_anchor, trace_mul_comm (R.P p) (R.P i), trace_mul_comm (R.P p) (R.P j)]

  simp only [row, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_assoc (2:K)]
  rw [R.triple_sum, R.triple_sum, R.moment, R.tr_P, R.tr_P, trace_mul_comm (R.P j) (R.P i)]
  linear_combination 32*c*(R.P i * R.P j).trace*R.forced_angle

/-- At fixed i, on the labels other than i, join j and k whenever
the two orientations of the triangle have different products. -/
theorem cartan_diameter_two (i j k : Label) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    R.cartan i j k ≠ 0 ∨
    ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k ∧ R.cartan i j l ≠ 0 ∧ R.cartan i l k ≠ 0 := by
  by_cases h : R.cartan i j k = 0
  · have eq := sub_eq_zero.mp h
    have nonzero : (∑ l, R.cartan i j l * R.cartan i l k) ≠ 0 := by
      rw [R.cartan_triangle i j k ij ik]
      apply mul_ne_zero (mul_ne_zero R.four_ne_zero R.angle_ne_zero)
      intro he
      have u : R.triple i j k = c^2 := by
        apply mul_left_cancel₀ R.two_ne_zero
        linear_combination he + eq
      have opp := R.triple_opposite i j k ij ik jk
      rw [← eq, u] at opp
      apply R.ne
      apply mul_left_cancel₀ (pow_ne_zero 3 R.angle_ne_zero)
      linear_combination opp
    obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
    have hl1 := left_ne_zero_of_mul hl
    have hl2 := right_ne_zero_of_mul hl
    right
    refine ⟨l, ?_, ?_, ?_, hl1, hl2⟩
    · rintro rfl
      apply hl1
      rw [R.cartan_cycle, R.cartan_cycle, R.cartan_trace, sub_self, zero_mul, trace_zero]
    · rintro rfl
      exact hl2 h
    · rintro rfl
      exact hl1 h
  · exact Or.inl h
private theorem cartan_off_ne (i j : Label) (ij : i ≠ j) :
    (∑ p, ∑ q, R.cartan i p q * R.cartan j p q) ≠ 0 := by
  have e : 4*c-1 = -c := by linear_combination R.forced_angle
  rw [R.cartan_contraction, R.tr_pair, if_neg ij, e]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr R.two_ne_zero)
    (pow_ne_zero 2 (mul_ne_zero R.four_ne_zero R.angle_ne_zero))) (neg_ne_zero.mpr R.angle_ne_zero)

variable (S : Reciprocal K c)

theorem cartan_scale (z : K) (h : ∀ i j k, S.cartan i j k = z * R.cartan i j k) :
    z = 1 ∨ z = -1 := by
  have same :
      (∑ p, ∑ q, S.cartan 0 p q * S.cartan 1 p q) =
      (∑ p, ∑ q, R.cartan 0 p q * R.cartan 1 p q) := by
    rw [S.cartan_contraction, R.cartan_contraction, S.tr_pair, R.tr_pair]
  have e (p q : Label) : S.cartan 0 p q * S.cartan 1 p q =
      z^2 * (R.cartan 0 p q * R.cartan 1 p q) := by
    rw [h,h]
    ring
  simp only [e, ← Finset.mul_sum] at same
  have sq : z^2 = 1 := by
    apply mul_right_cancel₀ (R.cartan_off_ne 0 1 (by decide))
    rw [one_mul]
    exact same
  have fac : (z - 1) * (z + 1) = 0 := by linear_combination sq
  rcases mul_eq_zero.mp fac with u|u
  · exact Or.inl (sub_eq_zero.mp u)
  · exact Or.inr (eq_neg_of_add_eq_zero_left u)

theorem cartan_triples (h : ∀ i j k, S.cartan i j k = R.cartan i j k) :
    ∀ i j k, S.triple i j k = R.triple i j k := by
  intro i j k
  by_cases ij : i = j
  · subst j
    rw [S.triple_trace,R.triple_trace,S.P_idem,R.P_idem,S.tr_pair,R.tr_pair]
  by_cases ik : i = k
  · subst k
    rw [S.triple_cycle, S.triple_cycle, R.triple_cycle, R.triple_cycle,
      S.triple_trace,R.triple_trace,S.P_idem,R.P_idem,S.tr_pair,R.tr_pair]
  have u := S.cartan_triangle i j k ij ik
  simp only [h] at u
  rw [R.cartan_triangle i j k ij ik] at u
  have v := mul_left_cancel₀ (mul_ne_zero R.four_ne_zero R.angle_ne_zero) u
  have w := h i j k
  unfold cartan at w
  apply mul_left_cancel₀ R.two_ne_zero
  linear_combination w - v

def gaugeRelated (a b : Label → Label → K) : Prop :=
  ∃ z : Label → K, (∀ i, z i ≠ 0) ∧ ∀ i j, a i j = z i * b i j / z j

private theorem gauge_triples (h : ∀ i j k, S.triple i j k = R.triple i j k) :
    gaugeRelated R.gram S.gram := by
  let z := fun i => S.gram 0 i / R.gram 0 i
  have nz (i) : z i ≠ 0 := div_ne_zero (S.gram_ne _ _) (R.gram_ne _ _)
  have f (i) : z i * R.gram 0 i = S.gram 0 i := div_mul_cancel₀ _ (R.gram_ne _ _)
  have g (i) : z i * S.gram i 0 = R.gram i 0 := by
    apply mul_left_cancel₀ (R.gram_ne 0 i)
    rw [← mul_assoc, mul_comm (R.gram 0 i) (z i), f]
    by_cases ne : (0 : Label) = i
    · subst i; simp [gram,S.unit,R.unit]
    · unfold gram
      rw [R.angle 0 i ne, S.angle 0 i ne]
  refine ⟨z,nz,?_⟩
  intro i j
  apply (eq_div_iff (nz j)).mpr
  apply mul_left_cancel₀ (R.gram_ne 0 i)
  apply mul_right_cancel₀ (S.gram_ne j 0)
  rw [mul_assoc (R.gram 0 i), mul_assoc (R.gram i j), g,
    ← mul_assoc (R.gram 0 i), ← mul_assoc (R.gram 0 i), mul_comm (R.gram 0 i) (z i), f]
  exact (h 0 i j).symm

def reverse : Reciprocal K c where
  u := R.v
  v := R.u
  unit i := by rw [dotProduct_comm, R.unit]
  angle i j ne := by
    rw [dotProduct_comm (R.u i),dotProduct_comm (R.u j),R.angle j i ne.symm]
  ne := R.ne

@[simp] theorem reverse_gram (i j : Label) : R.reverse.gram i j = R.gram j i :=
  dotProduct_comm _ _

theorem reverse_cartan (i j k : Label) : R.reverse.cartan i j k = -R.cartan i j k := by
  simp only [cartan, triple, reverse_gram]
  ring

/-- Proportional alternating triangle tables determine the ordered array
up to a diagonal gauge and a single global change of orientation. -/
theorem cartan_recovery (z : K) (h : ∀ i j k, S.cartan i j k = z * R.cartan i j k) :
    gaugeRelated R.gram S.gram ∨ gaugeRelated R.gram (fun i j => S.gram j i) := by
  rcases R.cartan_scale S z h with hz|hz
  · left
    apply R.gauge_triples S
    apply R.cartan_triples S
    simpa only [hz,one_mul] using h
  · right
    have e : gaugeRelated R.gram S.reverse.gram := by
      apply R.gauge_triples S.reverse
      apply R.cartan_triples S.reverse
      intro i j k
      rw [S.reverse_cartan,h,hz,neg_one_mul,neg_neg]
    simpa only [show S.reverse.gram = (fun i j => S.gram j i) by
      funext i j; exact S.reverse_gram i j] using e

end Sic4.Reciprocal
