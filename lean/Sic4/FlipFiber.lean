import Sic4.FlipComparison

/-! A labelled square table with a proper relative field extension.
An embedding fixing the squares acts on both inputs at once. Its action
on the second input gives the symmetric difference of two supports,
with the polarized equation still taken in the first input. -/

noncomputable section
namespace Sic4.SIC
open Finset
open scoped Classical

variable (S T : SIC)

private def translatedCut (a b : Label) (σ : ℂ →+* ℂ) : Finset Label :=
  univ.filter fun i => σ (T.triple a i b) ≠ S.triple a i b

/-- Mapping the second input and restoring the marked gauge does not
require an embedding to commute with complex conjugation. -/
private theorem translated_polar {a b : Label} (ab : a ≠ b)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (σ : ℂ →+* ℂ) (fix : ∀ z ∈ S.squaredMark a, σ z = z) :
    (S.dephaseAt a).PolarPart (S.mixedColumn a b) (S.translatedCut T a b σ) ∧
      (S.translatedCut T a b σ).card ≤ 9 := by
  let G := (S.dephaseAt a).signGram
  obtain ⟨R, rt, diag, pair, he⟩ := T.raw_phase_map a σ
  have nz (i j) : G i j ≠ 0 := (S.dephaseAt a).overlap_nonzero i j
  have entry (i j) : R i j = σ (T.triple a i j) / S.triple a i j * G i j := by
    have deph : (T.dephaseAt a).signGram i j = S.triangleRatio T a i j * G i j :=
      S.dephase_triangleRatio T a i j
    rw [he, deph, triangleRatio, ← mul_assoc,
      div_mul_div_cancel₀ (T.triple_nz a i j)]
  have eq (i j) : G i j = R i j ↔ σ (T.triple a i j) = S.triple a i j := by
    rw [entry, eq_comm, ← div_eq_one_iff_eq (S.triple_nz a i j)]
    exact ⟨fun e => mul_right_cancel₀ (nz i j) (e.trans (one_mul _).symm),
      fun e => by rw [e, one_mul]⟩
  have sg (i j) : R i j = G i j ∨ R i j = -G i j := by
    have sq : σ (T.triple a i j) ^ 2 = S.triple a i j ^ 2 := by
      rw [← map_pow, power, fix _ (S.mem_squaredMark a i j)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e | e
    · exact Or.inl ((eq i j).mpr e).symm
    · right
      rw [entry, e, neg_div, div_self (S.triple_nz _ _ _), neg_one_mul]
  have col (i) : G i a = R i a := (eq i a).mpr (by
    simp only [triple, unit, mul_one, overlap_reciprocal]
    split <;> simp [map_ofNat])
  have row (i) : G a i = R a i := (eq a i).mpr (by
    simp only [triple, unit, one_mul, overlap_reciprocal]
    split <;> simp [map_ofNat])
  have cut : S.translatedCut T a b σ = univ.filter fun i => G i b ≠ R i b :=
    filter_congr fun i _ => (not_congr (eq i b)).symm
  rw [cut]
  refine ⟨(S.dephaseAt a).polar_cut R rt diag pair sg a col b, ?_⟩
  have bound := (S.dephaseAt a).flip_distance R rt diag pair sg a b ab
  let C := univ.filter fun i => G i a * G i b * G a b ≠ R i a * R i b * R a b
  have e : C = univ.filter fun i => G i b ≠ R i b := by
    apply filter_congr
    intro i _
    change G i a * G i b * G a b ≠ R i a * R i b * R a b ↔ _
    rw [← row, ← col]
    exact not_congr ((mul_left_inj' (nz a b)).trans (mul_right_inj' (nz i a)))
  change C.card = 0 ∨ (4 ≤ C.card ∧ C.card ≤ 9) at bound
  rw [e] at bound
  omega

private theorem translated_xor (a b : Label)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (σ : ℂ →+* ℂ) (act : S.SignAction a σ) :
    S.translatedCut T a b σ =
      (S.disagreement T a b ∪ S.movedOn a b σ) \ (S.disagreement T a b ∩ S.movedOn a b σ) := by
  ext i
  have n : -S.triple a i b ≠ S.triple a i b := by
    intro e
    apply S.triple_nz a i b
    linear_combination -e / 2
  simp only [translatedCut, disagreement, movedOn, mem_filter, mem_univ, true_and,
    mem_sdiff, mem_union, mem_inter]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (power i b) with p | p <;>
    rcases act i b with q | q <;> rw [p] <;> simp [map_neg, q, n]

/-- A second labelled realization of the same squares must differ on
precisely the entries moved by any embedding nontrivial on this edge. -/
theorem square_fiber_moved {a b : Label} (ab : a ≠ b)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (diff : ¬ S.EquivalentVia T 1) (σ : ℂ →+* ℂ)
    (fix : ∀ z ∈ S.squaredMark a, σ z = z) (m : (S.movedOn a b σ).Nonempty) :
    S.disagreement T a b = S.movedOn a b σ := by
  have ns : ¬ S.IsStandard := by
    intro std
    obtain ⟨j, hj⟩ := m
    apply (mem_filter.mp hj).2
    exact fix _ (by rw [S.standard_squares std a]; exact S.mem_orientedField _ _ _)
  have nstd : ¬ (S.dephaseAt a).IsStandard := by
    rintro ⟨_, e⟩
    exact ns ⟨_, (S.dephase_equivalent a).trans e⟩
  have live : (S.disagreement T a b).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5) (S.edge_separation T ns ab power diff).1)
  have act := S.signs_of_fixed_squares σ fix
  have first := S.translated_polar T ab power (RingHom.id ℂ) (fun _ _ => rfl)
  have second := S.moved_polar ab σ act
  have third := S.translated_polar T ab power σ fix
  rw [S.translated_xor T a b power σ act] at third
  exact (S.dephaseAt a).polar_parts nstd _ (S.mixedColumn_ne a b)
    (S.disagreement T a b) (S.movedOn a b σ) first.1 second.1 third.1
      first.2 second.2 third.2 live m

/-- In the proper-extension case the square field determines the whole
disagreement pattern of any second realization. -/
theorem square_fiber_outside {a b : Label} (ab : a ≠ b)
    (proper : S.squaredMark a ≠ S.orientedField)
    (power : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (diff : ¬ S.EquivalentVia T 1) :
    S.disagreement T a b = univ.filter (fun i => S.triple a i b ∉ S.squaredMark a) := by
  obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5) (S.outside_count ab proper).1)
  have ex : ∃ σ : ℂ →+* ℂ, (∀ z ∈ S.squaredMark a, σ z = z) ∧
      σ (S.triple a i b) ≠ S.triple a i b := by
    by_contra! h
    apply (mem_filter.mp hi).2
    apply complex_descent _ _ _ h
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    exact isAlgebraic_algebraMap (R := S.squaredMark a) (A := ℂ) ⟨_, S.mem_squaredMark a i b⟩
  obtain ⟨σ, fix, n⟩ := ex
  have m : (S.movedOn a b σ).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, n⟩⟩
  exact (S.square_fiber_moved T ab power diff σ fix m).trans (S.moved_exact ab σ fix m)

/-- For a proper extension there is at most one other labelled unitary
class over the marked square table of S. Neither comparison input is
assumed to be an image of S under a field map. -/
theorem square_fiber_unique (U : SIC) (a : Label)
    (proper : S.squaredMark a ≠ S.orientedField)
    (pt : ∀ i j, T.triple a i j ^ 2 = S.triple a i j ^ 2)
    (pu : ∀ i j, U.triple a i j ^ 2 = S.triple a i j ^ 2)
    (dt : ¬ S.EquivalentVia T 1) (du : ¬ S.EquivalentVia U 1) : T.EquivalentVia U 1 := by
  apply (T.equivalentVia_iff_triple U 1 a).mpr
  intro i j
  change T.triple a i j = U.triple a i j
  by_cases aj : a = j
  · subst j
    simp only [triple, unit, mul_one, overlap_reciprocal]
  have eq := (S.square_fiber_outside T aj proper pt dt).trans
    (S.square_fiber_outside U aj proper pu du).symm
  have iff : T.triple a i j ≠ S.triple a i j ↔ U.triple a i j ≠ S.triple a i j := by
    simpa only [disagreement, mem_filter, mem_univ, true_and] using
      (show i ∈ S.disagreement T a j ↔ i ∈ S.disagreement U a j by rw [eq])
  by_cases e : T.triple a i j = S.triple a i j
  · exact e.trans (not_ne_iff.mp (fun n => (iff.mpr n) e)).symm
  exact ((sq_eq_sq_iff_eq_or_eq_neg.mp (pt i j)).resolve_left e).trans
    ((sq_eq_sq_iff_eq_or_eq_neg.mp (pu i j)).resolve_left (iff.mp e)).symm

end Sic4.SIC
