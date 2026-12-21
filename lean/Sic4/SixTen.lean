import Sic4.SixMirror

/-! Ten oriented entries and one common permutation. -/
noncomputable section
namespace Sic4.Six
open Matrix Finset

def ten (S : SIC) (B : Finset Label) (a : Label) (τ : Equiv.Perm Label) : Prop :=
  ∀ i ∈ B.erase a, ∀ j ∈ B.erase a, i < j →
    S.triple a i j = star (S.triple (τ a) (τ i) (τ j))

private theorem flip (S : SIC) (x y z : Label) :
    S.triple x y z = star (S.triple x z y) := by
  have e (i j : Label) : star (overlap (S.v i) (S.v j)) = overlap (S.v j) (S.v i) :=
    (Matrix.star_dotProduct _ _).symm
  simp only [SIC.triple,StarMul.star_mul,e]
  ring

private theorem repeat_value (S : SIC) (a i j : Label) (τ : Equiv.Perm Label)
    (e : i = a ∨ j = a ∨ i = j) :
    S.triple a i j = star (S.triple (τ a) (τ i) (τ j)) := by
  rw [S.triple_trace,S.triple_trace]
  rcases e with h|h|h
  · subst i; simp [S.tr_pair,apply_ite star]
  · subst j
    rw [trace_mul_comm,← Matrix.mul_assoc,trace_mul_comm _ (S.P (τ a)),← Matrix.mul_assoc]
    simp [S.tr_pair,apply_ite star]
  · subst j
    rw [Matrix.mul_assoc, Matrix.mul_assoc (S.P (τ a))]
    simp [S.tr_pair,apply_ite star]

theorem ten_iff (S : SIC) (B : Finset Label) (a : Label) (τ : Equiv.Perm Label) :
    ten S B a τ ↔ tripleMatch S B a τ := by
  refine ⟨?_,fun h i hi j hj _ => h i (mem_erase.mp hi).2 j (mem_erase.mp hj).2⟩
  intro h i hi j hj
  by_cases e : i = a ∨ j = a ∨ i = j
  · exact repeat_value S a i j τ e
  push_neg at e
  have m := mem_erase.mpr ⟨e.1,hi⟩
  have n := mem_erase.mpr ⟨e.2.1,hj⟩
  rcases lt_or_gt_of_ne e.2.2 with lt|gt
  · exact h i m j n lt
  · rw [flip S a i j,h j n i m gt,star_star,← flip]

theorem ten_test (S : SIC) (fs : S.FullSpark4) (B : Finset Label) (hb : B.card = 6)
    (d : determines S B) (a : Label) (ha : a ∈ B) :
    (B.erase a).card = 5 ∧ (S.IsStandard ↔ ∃ τ : Equiv.Perm Label, ten S B a τ) := by
  refine ⟨by rw [card_erase_of_mem ha,hb], ?_⟩
  simp only [ten_iff,one_test S fs B hb d a]

/-- Every input satisfying four-column independence admits such a
choice of six labels. Only the existence of the matching is unresolved. -/
theorem six_reduction (S : SIC) (fs : S.FullSpark4) :
    ∃ B : Finset Label, B.card = 6 ∧ determines S B ∧
      ∀ a ∈ B, (S.IsStandard ↔ ∃ τ : Equiv.Perm Label, ten S B a τ) := by
  obtain ⟨B,hb,d⟩ := determining_six S fs
  exact ⟨B,hb,d,fun a ha => (ten_test S fs B hb d a ha).2⟩

end Sic4.Six
