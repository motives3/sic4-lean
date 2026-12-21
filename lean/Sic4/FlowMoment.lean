import Sic4.FlowWitness
import Sic4.FlowSymmetry

/-! A finite criterion in characteristic zero, using raw triangle products
of a single physical input and ordinary complex conjugation. -/
noncomputable section
namespace Sic4.Flow
open Finset Sic4.SIC
open scoped Classical

def monomial (S : SIC) {B : Finset Label} (a : Label) (x : Copies B)
    (w : List Letter) : ℂ :=
  (w.map (fun e => S.triple (lift x a) (lift x e.1) (lift x e.2))).prod

def moment (S : SIC) (B : Finset Label) (a : Label) (w : List Letter) : ℂ :=
  ∑ x : Copies B, monomial S a x w

private theorem scale (S : SIC) {B : Finset Label} (a : Label)
    (w : List Letter) (hw : ∀ l ∈ w, keep B a l) (x : Copies B) :
    wordVal (table S B a (false,x)) w = 5^w.length * monomial S a x w ∧
    wordVal (table S B a (true,x)) w = 5^w.length * star (monomial S a x w) := by
  induction w with
  | nil => simp [wordVal,monomial]
  | cons l w ih =>
    have h := hw l List.mem_cons_self
    have ne := (lift x).injective.ne (mem_erase.mp h.2.1).1.symm
    have one : table S B a (false,x) l.1 l.2 =
        5 * S.triple (lift x a) (lift x l.1) (lift x l.2) := by
      simp only [table,Matrix.of_apply,if_pos h]
      change S.chartGram (lift x a) (lift x l.1) (lift x l.2) = _
      rw [chart_triple, if_neg ne]
      ring
    have two : table S B a (true,x) l.1 l.2 =
        5 * star (S.triple (lift x a) (lift x l.1) (lift x l.2)) := by
      simp only [table,Matrix.of_apply,if_pos h]
      change S.conjugateFrame.chartGram (lift x a) (lift x l.1) (lift x l.2) = _
      rw [← conjugateFrame_triple,chart_triple,if_neg ne]
      ring
    obtain ⟨p,q⟩ := ih (fun e he => hw e (List.mem_cons_of_mem l he))
    simp only [wordVal,monomial,List.map_cons,List.prod_cons,List.length_cons,pow_succ,
      one,two,StarMul.star_mul] at p q ⊢
    rw [p,q]
    constructor <;> ring

private theorem signed {I : Type} [Fintype I] (v : Bool × I → ℂ) (z : I → ℂ)
    (t : ℂ) (eq : ∀ i, v (false,i) = t * z i ∧ v (true,i) = t * star (z i)) :
    (∑ x : Bool × I, (if x.1 then (-1 : ℂ) else 1) * v x) =
    t * ((∑ i, z i) - star (∑ i, z i)) := by
  have one (i) := (eq i).1
  have two (i) := (eq i).2
  rw [Fintype.sum_prod_type,Fintype.sum_bool,mul_sub,star_sum,mul_sum,mul_sum]
  simp [one,two,sum_neg_distrib,sub_eq_neg_add]

theorem raw_difference (S : SIC) (B : Finset Label) (a : Label)
    (w : List Letter) (h : small B a w) :
    difference S B a w = 5^w.length * (moment S B a w - star (moment S B a w)) := by
  have hw (l : Letter) (hl : l ∈ w) : keep B a l := by
    by_contra no
    have p := List.count_pos_iff.mpr hl
    have q := h.2.1 l
    rw [width,if_neg no] at q
    exact (not_lt_of_ge q) p
  exact signed (fun x => wordVal (table S B a x) w)
    (fun x => monomial S a x w) _ (scale S a w hw)

def realTest (S : SIC) : Prop :=
  ∀ B : Finset Label, B.card = 6 → ∀ a ∈ B, ∀ w, small B a w →
    moment S B a w = star (moment S B a w)

theorem real_iff_standard (S : SIC) (fs : S.FullSpark4) :
    realTest S ↔ S.IsStandard := by
  constructor
  · intro test
    by_contra ns
    obtain ⟨B,h,_,v⟩ := six_witness S fs ns
    obtain ⟨a,ha⟩ := card_pos.mp (show B.card > 0 by omega)
    obtain ⟨w,sw,n⟩ := v a ha
    apply n
    rw [raw_difference S B a w sw,sub_eq_zero.mpr (test B h a ha w sw),mul_zero]
  · intro st B _ a ha w sw
    have z := standard_zero S st B a ha w
    rw [raw_difference S B a w sw] at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (by norm_num)))

end Sic4.Flow
