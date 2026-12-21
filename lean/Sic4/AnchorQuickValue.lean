import Sic4.AnchorFactors
import Sic4.AnchorScaleTable

/-! A complete chunk has 128 selector values. The last chunk includes
some unused selectors and the default lookup past it has zero norm. -/
namespace Sic4.Anchor.Data

set_option Elab.async false
set_option exponentiation.threshold 800
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192

def quickValue (t : ℕ) : ℤ :=
  let z := rowNumber t
  let r := decode z
  (r.rad : ℤ) * ((4320 / r.den : ℕ) : ℤ)^2 * normDigits z

theorem quickValue_eq (t : Fin 16384) : quickValue t.val = scaleValue t := by
  simp only [quickValue,scaleValue,normDigits_ok]

private theorem beyond {α : Type} (L : List α) (x : α) (i : ℕ)
    (h : L.length ≤ i) : L.getD i x = x := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none_iff.mpr h,Option.getD_none]

theorem quickValue_empty (t : ℕ) (h : 11904 ≤ t) : quickValue t = 0 := by
  have eq : rowNumber t = 0 := by
    unfold rowNumber
    rw [beyond _ [] (t / 128)]
    · exact beyond _ _ _ (Nat.zero_le _)
    · change 93 ≤ t / 128
      omega
  unfold quickValue
  rw [eq]
  decide +kernel

def FitsNorm (j : ℕ) : Prop :=
  ∀ i : Fin 32, quickValue (32*j+i.val) ≤ (v (32*j+i.val) : ℤ)

instance (j : ℕ) : Decidable (FitsNorm j) := by unfold FitsNorm; infer_instance

theorem use_norms (all : ∀ j : Fin 372, FitsNorm j.val) (t : Fin 16384) :
    scaleValue t ≤ (v t.val : ℤ) := by
  rw [← quickValue_eq]
  by_cases h : t.val < 11904
  · have eq : 32 * (t.val / 32) + t.val % 32 = t.val := by omega
    have e := all ⟨t.val / 32, by omega⟩ ⟨t.val % 32, by omega⟩
    simpa only [eq] using e
  rw [quickValue_empty _ (le_of_not_gt h)]
  exact Int.natCast_nonneg _

end Sic4.Anchor.Data
