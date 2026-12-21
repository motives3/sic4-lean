import Sic4.FlipPieces
import Sic4.FlipBase
import Sic4.FlipDistance

/-! Field maps over the marked squares give polarized cuts. -/
noncomputable section
namespace Sic4.SIC
open Finset
open scoped Classical

variable (S : SIC)

def SignAction (a : Label) (σ : ℂ →+* ℂ) : Prop :=
  ∀ i j, σ (S.triple a i j) = S.triple a i j ∨ σ (S.triple a i j) = -S.triple a i j

def movedOn (a b : Label) (σ : ℂ →+* ℂ) : Finset Label :=
  univ.filter fun i => σ (S.triple a i b) ≠ S.triple a i b

theorem signs_of_fixed_squares {a : Label} (σ : ℂ →+* ℂ)
    (fix : ∀ z ∈ S.squaredMark a, σ z = z) : S.SignAction a σ := by
  intro i j
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,fix _ (S.mem_squaredMark a i j)]

private theorem fixed_mark (a i : Label) (σ : ℂ →+* ℂ) :
    σ (S.triple a i a) = S.triple a i a ∧ σ (S.triple a a i) = S.triple a a i := by
  simp only [triple, S.unit, mul_one, one_mul, S.overlap_reciprocal]
  split <;> simp [map_ofNat]

def mixedColumn (a b : Label) (i : Label) : ℂ :=
  5 * (S.dephaseAt a).signGram i a * (S.dephaseAt a).signGram i b

theorem mixedColumn_ne (a b i : Label) : S.mixedColumn a b i ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) ((S.dephaseAt a).overlap_nonzero i a))
    ((S.dephaseAt a).overlap_nonzero i b)

/-- A cut induced by a single field map inherits a common linear
equation and has at most nine elements. -/
theorem moved_polar {a b : Label} (ab : a ≠ b) (σ : ℂ →+* ℂ) (act : S.SignAction a σ) :
    (S.dephaseAt a).PolarPart (S.mixedColumn a b) (S.movedOn a b σ) ∧
    (S.movedOn a b σ).card ≤ 9 := by
  let G := (S.dephaseAt a).signGram
  obtain ⟨T,rt,diag,pair,he⟩ := S.raw_phase_map a σ
  have nz (i j) : G i j ≠ 0 := (S.dephaseAt a).overlap_nonzero i j
  have fixed (i j) : G i j = T i j ↔ σ (S.triple a i j) = S.triple a i j := by
    rw [he]
    change G i j = _ * G i j ↔ _
    rw [eq_comm, ← div_eq_one_iff_eq (S.triple_nz a i j)]
    exact ⟨fun e => mul_right_cancel₀ (nz i j) (e.trans (one_mul _).symm),
      fun e => by rw [e,one_mul]⟩
  have col (i) : G i a = T i a := (fixed _ _).mpr (S.fixed_mark a i σ).1
  have row (i) : G a i = T a i := (fixed _ _).mpr (S.fixed_mark a i σ).2
  have sg (i j) : T i j = G i j ∨ T i j = -G i j := by
    rcases act i j with e|e
    · exact Or.inl ((fixed _ _).mpr e).symm
    right
    rw [he,e,neg_div,div_self (S.triple_nz _ _ _),neg_one_mul]
  have support : S.movedOn a b σ = univ.filter fun i => G i b ≠ T i b :=
    filter_congr fun i _ => (not_congr (fixed i b)).symm
  rw [support]
  refine ⟨(S.dephaseAt a).polar_cut T rt diag pair sg a col b,?_⟩
  have d := (S.dephaseAt a).flip_distance T rt diag pair sg a b ab
  let U := univ.filter fun i => G i a * G i b * G a b ≠ T i a * T i b * T a b
  have e : U = univ.filter fun i => G i b ≠ T i b := by
    apply filter_congr
    intro i _
    change G i a * G i b * G a b ≠ T i a * T i b * T a b ↔ _
    rw [← row,← col]
    exact not_congr ((mul_left_inj' (nz a b)).trans (mul_right_inj' (nz i a)))
  rw [← e]
  change U.card = 0 ∨ (4 ≤ U.card ∧ U.card ≤ 9) at d
  omega

theorem SignAction.comp {S : SIC} {a : Label} {σ τ : ℂ →+* ℂ}
    (h : S.SignAction a σ) (k : S.SignAction a τ) : S.SignAction a (σ.comp τ) := by
  intro i j
  rw [RingHom.comp_apply]
  rcases k i j with e|e
  · rw [e]
    exact h i j
  rw [e,map_neg]
  rcases h i j with r|r <;> simp [r]

theorem moved_comp (a b : Label) (σ τ : ℂ →+* ℂ)
    (h : S.SignAction a σ) (k : S.SignAction a τ) :
    S.movedOn a b (σ.comp τ) =
      (S.movedOn a b σ ∪ S.movedOn a b τ) \ (S.movedOn a b σ ∩ S.movedOn a b τ) := by
  ext i
  have n : -S.triple a i b ≠ S.triple a i b := by
    intro e
    apply S.triple_nz a i b
    linear_combination -e / 2
  simp only [movedOn, mem_filter, mem_univ, true_and, mem_sdiff, mem_union, mem_inter,
    RingHom.comp_apply]
  rcases h i b with p|p <;> rcases k i b with q|q <;> rw [q] <;> simp [map_neg,p,n]

/-- On a nonstandard input all field maps acting nontrivially on
a given list by signs change precisely the same subset of entries. -/
theorem same_moved {a b : Label} (ns : ¬ S.IsStandard) (ab : a ≠ b) (σ τ : ℂ →+* ℂ)
    (h : S.SignAction a σ) (k : S.SignAction a τ)
    (m : (S.movedOn a b σ).Nonempty) (n : (S.movedOn a b τ).Nonempty) :
    S.movedOn a b σ = S.movedOn a b τ := by
  have nstd : ¬ (S.dephaseAt a).IsStandard := by
    rintro ⟨_,e⟩
    exact ns ⟨_,(S.dephase_equivalent a).trans e⟩
  obtain ⟨pa,ma⟩ := S.moved_polar ab σ h
  obtain ⟨pb,mb⟩ := S.moved_polar ab τ k
  have c := S.moved_polar ab (σ.comp τ) (h.comp k)
  rw [S.moved_comp a b σ τ h k] at c
  exact (S.dephaseAt a).polar_parts nstd _ (S.mixedColumn_ne a b) _ _ pa pb c.1 ma mb c.2 m n

end Sic4.SIC
