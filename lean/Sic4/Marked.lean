import Sic4.ThirdClassification

/-! The cubic marked moment and its two lower row moments.
The normalized triple is oriented a → i → j → a. Reversing this orientation
conjugates the triple and leaves the real cubic moment unchanged. -/

noncomputable section
namespace Sic4.SIC
open Matrix Finset

variable (S : SIC)

/-- Unit modulus for three distinct labels. -/
def markedPhase (a i j : Label) : ℂ :=
  (5 * (Real.sqrt 5 : ℂ)) * S.triple a i j

/-- Ordered pairs of distinct labels other than the mark. -/
def J (a : Label) : ℝ :=
  ∑ i ∈ univ.erase a, ∑ j ∈ (univ.erase a).erase i, (S.markedPhase a i j ^ 3).re

theorem marked_unit (a i j : Label) (hi : i ≠ a) (hj : j ≠ a) (hij : j ≠ i) :
    Complex.normSq (S.markedPhase a i j) = 1 := by
  simp only [markedPhase, triple, map_mul, S.angle a i hi.symm, S.angle i j hij.symm,
    S.angle j a hj, Complex.normSq_ofReal, ← sq,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

private theorem omit_two (f : Label → ℂ) (a i : Label) (hi : i ≠ a) :
    (∑ j ∈ (univ.erase a).erase i, f j) = (∑ j, f j) - f a - f i := by
  have h := sum_erase_add (univ.erase a) f (show i ∈ univ.erase a by simp [hi])
  have g := sum_erase_add univ f (mem_univ a)
  linear_combination h + g

/-- The diagonal and the marked term each contribute 1/5 before normalization. -/
theorem marked_phase_sums (a i : Label) (hi : i ≠ a) :
    (∑ j ∈ (univ.erase a).erase i, S.markedPhase a i j) = 2 * (Real.sqrt 5 : ℂ) ∧
    (∑ j ∈ (univ.erase a).erase i, S.markedPhase a i j ^ 2) = -2 := by
  let A := S.P a * S.P i
  have tr : A.trace = 1/5 := by rw [show A = S.P a * S.P i from rfl, tr_pair, if_neg hi.symm]
  have aa : A * A = (1/5 : ℂ) • A := by
    unfold A
    rw [← Matrix.mul_assoc, sandwich, tr_pair, if_neg hi.symm, Matrix.smul_mul]
  have left : (A * S.P a).trace = 1/5 := by
    unfold A
    rw [sandwich, trace_smul, tr_P, smul_eq_mul, mul_one]
    exact tr
  have right : (A * S.P i).trace = 1/5 := by
    unfold A
    rw [Matrix.mul_assoc, P_idem]
    exact tr
  have sm : (∑ j, (A * S.P j).trace ^ 2) = 8/125 := by
    have hh := S.second_moment A A
    rw [aa, trace_smul, smul_eq_mul, tr] at hh
    simp only [sq]
    linear_combination hh / 5
  have hq : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have he (j : Label) : S.markedPhase a i j = (5 * (Real.sqrt 5 : ℂ)) * (A * S.P j).trace :=
    congrArg (_ * ·) (S.triple_trace a i j)
  constructor
  · simp only [he, ← mul_sum]
    rw [omit_two _ a i hi, left, right, S.sum_tr, tr]
    ring
  · simp only [he, mul_pow, hq, ← mul_sum]
    rw [omit_two _ a i hi, left, right, sm]
    norm_num

theorem marked_row (a i : Label) (hi : i ≠ a) :
    (∑ j ∈ (univ.erase a).erase i, (S.markedPhase a i j).re) = 2 * Real.sqrt 5 := by
  have h := congrArg Complex.re (S.marked_phase_sums a i hi).1
  simp only [← Complex.coe_reAddGroupHom, map_sum] at h
  simpa using h

private theorem phase_square (z : ℂ) (hu : Complex.normSq z = 1) :
    2 * z.re ^ 2 = (z ^ 2).re + 1 := by
  rw [Complex.normSq_apply] at hu
  rw [sq z, Complex.mul_re]
  linear_combination hu

theorem marked_row_sq (a i : Label) (hi : i ≠ a) :
    (∑ j ∈ (univ.erase a).erase i, (S.markedPhase a i j).re ^ 2) = 6 := by
  have hc : ((univ.erase a).erase i).card = 14 := by
    rw [card_erase_of_mem (by simp [hi]), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
  have h := congrArg Complex.re (S.marked_phase_sums a i hi).2
  simp only [← Complex.coe_reAddGroupHom, map_sum] at h
  have hr : (∑ j ∈ (univ.erase a).erase i, (S.markedPhase a i j ^ 2).re) = -2 := by
    simpa using h
  have row (j : Label) (hj : j ∈ (univ.erase a).erase i) :
      2 * (S.markedPhase a i j).re ^ 2 = (S.markedPhase a i j ^ 2).re + 1 := by
    exact phase_square _ (S.marked_unit a i j hi (mem_erase.mp (mem_erase.mp hj).2).1
      (mem_erase.mp hj).1)
  have hh := sum_congr rfl row
  rw [← mul_sum, sum_add_distrib, hr, sum_const, hc, nsmul_eq_mul] at hh
  norm_num at hh
  linear_combination hh / 2

private theorem phase_cube (z : ℂ) (hu : Complex.normSq z = 1) :
    (z ^ 3).re = 4 * z.re ^ 3 - 3 * z.re := by
  rw [Complex.normSq_apply] at hu
  rw [pow_succ, sq z, Complex.mul_re, Complex.mul_re, Complex.mul_im]
  linear_combination -3 * z.re * hu

theorem J_cubic (a : Label) :
    S.J a = ∑ i ∈ univ.erase a, ∑ j ∈ (univ.erase a).erase i,
      (4 * (S.markedPhase a i j).re ^ 3 - 3 * (S.markedPhase a i j).re) := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  exact phase_cube _ (S.marked_unit a i j (mem_erase.mp hi).1
    (mem_erase.mp (mem_erase.mp hj).2).1 (mem_erase.mp hj).1)

variable {S T : SIC} {σ : Equiv.Perm Label}

theorem EquivalentVia.J_eq (h : S.EquivalentVia T σ) (a : Label) :
    S.J a = T.J (σ a) := by
  have same := (S.equivalentVia_iff_triple T σ a).mp h
  unfold J
  refine sum_equiv σ (by simp) fun i _ => sum_equiv σ (by simp) fun j _ => ?_
  rw [markedPhase, markedPhase, same]

theorem IsStandard.J_eq (h : S.IsStandard) (a : Label) : S.J a = standard.J 0 := by
  obtain ⟨σ, he⟩ := h
  haveI := standard_transitive
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq standard.symmetryGroup (σ a) (0 : Label)
  have eg : standard.EquivalentVia standard g.val := g.property
  have eq : g.val (σ a) = 0 := hg
  rw [he.J_eq a, eg.J_eq (σ a), eq]

end Sic4.SIC
