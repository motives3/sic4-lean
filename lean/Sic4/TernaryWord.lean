import Sic4.Basic

/-! Interpolation on an arbitrary finite family of labelled matrices.
Repeated matrices contribute their total coefficient. -/
noncomputable section
namespace Sic4.SIC
open scoped Classical
open Finset

abbrev Letter := Label × Label

def wordVal {F : Type} [Field F] (G : Matrix Label Label F) (w : List Letter) : F :=
  (w.map fun e => G e.1 e.2).prod

variable {I : Type} [Fintype I] (P : I → Matrix Label Label ℂ)
  (c : I → ℂ)

private theorem separate_aux (Y : Matrix Label Label ℂ)
    (s : Finset (Matrix Label Label ℂ)) (avoid : Y ∉ s)
    (support : ∀ i, P i ≠ Y → P i ∉ s → c i = 0)
    (zero : ∀ w : List Letter, w.length ≤ s.card → ∑ i, c i * wordVal (P i) w = 0) :
    ∑ i, (if P i = Y then c i else 0) = 0 := by
  induction s using Finset.induction_on generalizing c with
  | empty =>
    refine Eq.trans ?_ (zero [] (Nat.zero_le _))
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : P i = Y
    · simp [wordVal,h]
    · simp [h,support i h (notMem_empty _)]
  | @insert X s fresh ih =>
    obtain ⟨ne,out⟩ := not_or.mp (mt Finset.mem_insert.mpr avoid)
    have d : ∃ x y, Y x y ≠ X x y := by
      by_contra! h
      exact ne (Matrix.ext h)
    obtain ⟨x,y,diff⟩ := d
    let b (i : I) := (P i x y - X x y) * c i
    have small (i : I) (h : P i ≠ Y) (k : P i ∉ s) : b i = 0 := by
      by_cases e : P i = X
      · simp [b,e]
      · simp [b,support i h (fun u => (Finset.mem_insert.mp u).elim e k)]
    have vanishes (w : List Letter) (hw : w.length ≤ s.card) :
        ∑ i, b i * wordVal (P i) w = 0 := by
      have hw' : ((x,y) :: w).length ≤ (insert X s).card := by
        rw [card_insert_of_notMem fresh,List.length_cons]
        exact Nat.succ_le_succ hw
      have h := zero ((x,y) :: w) hw'
      have k := zero w ((Nat.le_succ _).trans hw')
      calc
        _ = (∑ i, c i * wordVal (P i) ((x,y) :: w)) -
            X x y * ∑ i, c i * wordVal (P i) w := by
          rw [Finset.mul_sum,← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          simp only [b,wordVal,List.map_cons,List.prod_cons]
          ring
        _ = 0 := by rw [h,k,mul_zero,sub_zero]
    apply mul_left_cancel₀ (sub_ne_zero.mpr diff)
    rw [mul_zero,Finset.mul_sum]
    refine Eq.trans ?_ (ih b out small vanishes)
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : P i = Y <;> simp [h,b]

/-- At most one letter is needed per distinct matrix other than the target. -/
theorem word_separates_bounded (Y : Matrix Label Label ℂ)
    (zero : ∀ w : List Letter, w.length ≤ ((univ.image P).erase Y).card →
      ∑ i, c i * wordVal (P i) w = 0) :
    ∑ i, (if P i = Y then c i else 0) = 0 := by
  apply separate_aux P c Y _ (notMem_erase _ _) _ zero
  intro i ne out
  exact (out (mem_erase.mpr ⟨ne,mem_image_of_mem P (mem_univ i)⟩)).elim

theorem word_separates (zero : ∀ w : List Letter, ∑ i, c i * wordVal (P i) w = 0)
    (Y : Matrix Label Label ℂ) :
    ∑ i, (if P i = Y then c i else 0) = 0 :=
  word_separates_bounded P c Y (fun w _ => zero w)

end Sic4.SIC
