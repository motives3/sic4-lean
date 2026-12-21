import Sic4.FlowTable
import Sic4.FlowWidth
import Sic4.SixTen

/-! A missing simultaneous match forces a nonzero signed moment on six labels.
The counts include all ordered injections, even if some have equal tables. -/
noncomputable section
namespace Sic4.Flow
open Finset Sic4.SIC
open scoped Classical

def small (B : Finset Label) (a : Label) (w : List Letter) : Prop :=
  w.length ≤ 1155 ∧ (∀ e, w.count e ≤ width B a e) ∧
  (∀ e, w.count e = 0 ∨ w.count e.swap = 0) ∧
  (∏ e, (w.count e + 1)) ≤ 11531520

private theorem matching (S : SIC) (B : Finset Label) (a : Label) (ha : a ∈ B)
    (x : Copies B)
    (eq : table S B a (false,⟨cut B 1,1,rfl⟩) = table S B a (true,x)) :
    Six.ten S B a (lift x) := by
  intro i hi j hj lt
  have ok : keep B a (i,j) := ⟨hi,hj,lt.ne⟩
  have e := congrArg (fun M : Matrix Label Label ℂ => M i j) eq
  simp only [table,Matrix.of_apply,if_pos ok] at e
  let f := lift (B := B) ⟨cut B 1,1,rfl⟩
  change S.chartGram (f a) (f i) (f j) =
    S.conjugateFrame.chartGram (lift x a) (lift x i) (lift x j) at e
  rw [show f a = a from label_lift B 1 a ha,
      show f i = i from label_lift B 1 i (mem_erase.mp hi).2,
      show f j = j from label_lift B 1 j (mem_erase.mp hj).2] at e
  rw [← conjugateFrame_triple,chart_triple,chart_triple,e]
  simp only [(lift x).injective.eq_iff]

theorem missing_nonzero (S : SIC) (B : Finset Label) (a : Label) (ha : a ∈ B)
    (miss : ∀ τ, ¬ Six.ten S B a τ) :
    ∃ w, difference S B a w ≠ 0 := by
  by_contra! h
  let y : Bool × Copies B := (false,⟨cut B 1,1,rfl⟩)
  let M := table S B a
  let A := univ.filter (fun x => M x = M y)
  have z := word_separates M (sign B) h (M y)
  rw [← sum_filter] at z
  have one (x : Bool × Copies B) (hx : x ∈ A) : sign B x = 1 := by
    rcases x with ⟨_|_, t⟩
    · rfl
    · exact (miss _ (matching S B a ha t (mem_filter.mp hx).2.symm)).elim
  have card : (A.card : ℂ) = 0 := by
    simpa only [sum_congr (rfl : A = A) one,sum_const,nsmul_eq_mul,mul_one] using
      (show ∑ x ∈ A, sign B x = 0 from z)
  have emp := card_eq_zero.mp (show A.card = 0 from by exact_mod_cast card)
  have here : y ∈ A := mem_filter.mpr ⟨mem_univ _,rfl⟩
  exact notMem_empty _ (emp ▸ here)

private theorem letter_count (e : Letter) (w : List Letter) :
    @List.count Letter instBEqOfDecidableEq e w = w.count e := by
  induction w with
  | nil => rfl
  | cons l u ih => simp only [List.count_cons,beq_iff_eq,ih]

theorem missing_short (S : SIC) (B : Finset Label) (sz : B.card = 6)
    (a : Label) (ha : a ∈ B) (miss : ∀ τ, ¬ Six.ten S B a τ) :
    ∃ w, small B a w ∧ difference S B a w ≠ 0 := by
  let P (x : Bool × Copies B) (e : Letter) := table S B a x e.1 e.2
  have cap (e : Letter) : width B a e ≤ 560 := by unfold width; split <;> decide
  have fixed (e : Letter) (h : e.swap = e) : width B a e = 0 := by
    have ne : ¬ keep B a e := fun k => k.2.2 (congrArg Prod.snd h)
    exact if_neg ne
  obtain ⟨w,nz,l,c,s,u⟩ := short (sign B) P (copy_count B sz)
    (width B a) cap (table_count S B a) Prod.swap (table_pair S B a)
    fixed (missing_nonzero S B a ha miss)
  simp only [letter_count] at c s u
  exact ⟨w,⟨l,c,s,u⟩,nz⟩

theorem six_witness (S : SIC) (fs : S.FullSpark4) (ns : ¬ S.IsStandard) :
    ∃ B : Finset Label, B.card = 6 ∧ Six.determines S B ∧
      ∀ a ∈ B, ∃ w, small B a w ∧ difference S B a w ≠ 0 := by
  obtain ⟨B,h,d,e⟩ := Six.six_reduction S fs
  refine ⟨B,h,d,fun a ha => missing_short S B h a ha ?_⟩
  exact fun τ t => ns ((e a ha).mpr ⟨τ,t⟩)

end Sic4.Flow
