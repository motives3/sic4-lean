import Sic4.TernaryWordBox
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex

/-! Divisors of a leading moment give linearly independent evaluations. -/
noncomputable section
namespace Sic4.SIC
open Finset

namespace InitialMoment
variable {E K I : Type} [Field K] [Fintype I] [Fintype E]

/-- An arbitrary order of the variables suffices. -/
def key (m : E → ℕ) : ℕ ×ₗ (Lex (Fin (Fintype.card E) → ℕ)) :=
  toLex (∑ e, m e, toLex (fun j => m ((Fintype.equivFin E).symm j)))

theorem key_injective : Function.Injective (key (E := E)) := by
  intro m n h
  have e := congrArg (fun p => ofLex (ofLex p).2) h
  funext i
  simpa only [key, ofLex_toLex, Equiv.symm_apply_apply] using congrFun e (Fintype.equivFin E i)

theorem key_shift {m n : E → ℕ} (h : key m < key n) (r : E → ℕ) :
    key (m+r) < key (n+r) := by
  simp only [key, Prod.Lex.lt_iff, ofLex_toLex, Pi.add_apply, sum_add_distrib] at h ⊢
  rcases h with l|⟨he,j,hj,d⟩
  · exact Or.inl (Nat.add_lt_add_right l _)
  · refine Or.inr ⟨by rw [he],j,?_,?_⟩
    · exact fun i hi => congrArg (· + r ((Fintype.equivFin E).symm i)) (hj i hi)
    · exact Nat.add_lt_add_right d _

def box (m : E → ℕ) := (e : E) → Fin (m e + 1)

instance [DecidableEq E] (m : E → ℕ) : Fintype (box m) := by unfold box; infer_instance

def exponent {m : E → ℕ} (d : box m) : E → ℕ := fun e => (d e).val

def ev (P : I → E → K) (m : E → ℕ) (i : I) := ∏ e, (P i e) ^ m e

def value (c : I → K) (P : I → E → K) (m : E → ℕ) := ∑ i, c i * ev P m i

omit [Fintype I] in
theorem ev_add (P : I → E → K) (m r : E → ℕ) (i : I) :
    ev P (m+r) i = ev P m i * ev P r i := by
  simp only [ev, Pi.add_apply, pow_add, prod_mul_distrib]

variable (V : ValuationSubring K) (c : I → K) (P : I → E → K)

/-- In a dependence use the largest exponent among coefficients of
maximal norm. Multiplication by its complement isolates that term. -/
theorem independent (m : E → ℕ) (nz : value c P m ≠ 0)
    (hi : ∀ n, V.valuation (value c P n) ≤ V.valuation (value c P m))
    (lo : ∀ n, V.valuation (value c P m) ≤ V.valuation (value c P n) → key m ≤ key n) :
    LinearIndependent K (fun d : box m => ev P (exponent d)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro b dep d
  by_contra bd
  obtain ⟨k,_,top⟩ := exists_max_image univ
    (fun j => toLex (V.valuation (b j), key (exponent j))) ⟨d,mem_univ d⟩
  have cmp (i : box m) : V.valuation (b i) < V.valuation (b k) ∨
      V.valuation (b i) = V.valuation (b k) ∧ key (exponent i) ≤ key (exponent k) :=
    Prod.Lex.le_iff.mp (top i (mem_univ i))
  have pos : 0 < V.valuation (b k) := by
    have dpos : 0 < V.valuation (b d) := V.valuation.pos_iff.mpr bd
    exact dpos.trans_le ((cmp d).elim LT.lt.le (fun h => h.1.le))
  let r := m - exponent k
  have kr : exponent k + r = m := by
    funext e
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ (k e).isLt)
  let t (j : box m) := b j * value c P (exponent j + r)
  have st : ∑ j, t j = 0 := by
    simp only [t,value,ev_add,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    have ai := congrFun dep i
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at ai
    calc
      _ = c i * (∑ j, b j * ev P (exponent j) i) * ev P r i := by
        rw [mul_sum,sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [ai,mul_zero,zero_mul]
  have tk : V.valuation (t k) = V.valuation (b k) * V.valuation (value c P m) := by
    unfold t
    rw [kr,map_mul]
  have vp : 0 < V.valuation (value c P m) := V.valuation.pos_iff.mpr nz
  have small : V.valuation (∑ j ∈ univ.erase k, t j) < V.valuation (t k) := by
    apply V.valuation.map_sum_lt (tk.trans_ne (mul_pos pos vp).ne')
    intro j hj
    rw [tk]
    unfold t
    rw [map_mul]
    rcases cmp j with lt|⟨eq,le⟩
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hi _) zero_le')
        (mul_lt_mul_of_pos_right lt vp)
    · rw [eq]
      apply mul_lt_mul_of_pos_left _ pos
      apply lt_of_not_ge
      intro h
      have ne : key (exponent j) ≠ key (exponent k) := by
        intro e
        apply (mem_erase.mp hj).1
        exact funext fun i => Fin.ext (congrFun (key_injective e) i)
      have shift := key_shift (lt_of_le_of_ne le ne) r
      rw [kr] at shift
      exact shift.not_ge (lo _ h)
  have erase := (sum_erase_add univ t (mem_univ k)).trans st
  rw [eq_neg_of_add_eq_zero_left erase,V.valuation.map_neg] at small
  exact lt_irrefl _ small

variable [DecidableEq E]

def multiplicity (w : List E) : E → ℕ := fun e => w.count e

theorem realize (m : E → ℕ) : ∃ w, multiplicity w = m := by
  refine ⟨univ.toList.flatMap (fun e => List.replicate (m e) e),?_⟩
  funext e
  simp only [multiplicity,List.count_flatMap,sum_map_toList,Function.comp_apply,
    List.count_replicate,beq_iff_eq,sum_ite_eq',mem_univ,if_true]

theorem value_word (w : List E) :
    value c P (multiplicity w) = ∑ i, c i * (w.map (P i)).prod := by
  apply sum_congr rfl
  intro i _
  rw [prod_list_map_count]
  apply congrArg (c i * ·)
  exact (prod_subset (subset_univ _) (fun e _ h => by
    unfold multiplicity
    rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr h), pow_zero])).symm

end InitialMoment
open InitialMoment

/-- Among the words attaining the maximum norm, choose one of minimum
degree and break ties lexicographically. Its monomial divisors are
independent on the evaluation points, even when some points coincide. -/
theorem divisor_maximum {E K I : Type} [Field K] [Fintype I] [Fintype E] [DecidableEq E]
    (V : ValuationSubring K) (c : I → K) (P : I → E → K) (hp : ∀ i e, P i e ∈ V)
    (nonzero : ∃ w : List E, (∑ i, c i * (w.map (P i)).prod) ≠ 0) :
    ∃ w : List E, (∏ e, (w.count e + 1)) ≤ Fintype.card I ∧
      (∀ u : List E, V.valuation (∑ i, c i * (u.map (P i)).prod) ≤
        V.valuation (∑ i, c i * (w.map (P i)).prod)) ∧
      (∀ u : List E, V.valuation (∑ i, c i * (w.map (P i)).prod) ≤
        V.valuation (∑ i, c i * (u.map (P i)).prod) → w.length ≤ u.length) := by
  classical
  let f (w : List E) := ∑ i, c i * (w.map (P i)).prod
  obtain ⟨v,hv⟩ := word_maximum V c P hp
  change ∀ w, V.valuation (f w) ≤ V.valuation (f v) at hv
  let s := finite_short_words E v.length
  let t := s.toFinset.filter fun w => V.valuation (f v) ≤ V.valuation (f w)
  have ne : t.Nonempty := ⟨v,mem_filter.mpr ⟨s.mem_toFinset.mpr (le_refl v.length), le_rfl⟩⟩
  obtain ⟨w,hw,hmin⟩ := exists_min_image t (fun w => key (multiplicity w)) ne
  obtain ⟨wl,vw⟩ := mem_filter.mp hw
  have maxi (u) := (hv u).trans vw
  have size (u : List E) : (ofLex (key (multiplicity u))).1 = u.length := sum_counts u
  have least (u) (h : V.valuation (f w) ≤ V.valuation (f u)) :
      key (multiplicity w) ≤ key (multiplicity u) := by
    by_cases small : u.length ≤ v.length
    · exact hmin u (mem_filter.mpr ⟨s.mem_toFinset.mpr small, vw.trans h⟩)
    · apply Prod.Lex.le_iff.mpr
      left
      rw [size,size]
      exact lt_of_le_of_lt (s.mem_toFinset.mp wl) (lt_of_not_ge small)
  refine ⟨w,?_,maxi,fun u hu => ?_⟩
  · have nz : value c P (multiplicity w) ≠ 0 := by
      rw [value_word]
      intro h
      obtain ⟨u,n⟩ := nonzero
      obtain ⟨x,hx⟩ := (V.valuation_le_iff _ _).mp (maxi u)
      change f w = 0 at h
      rw [h,mul_zero] at hx
      exact n hx.symm
    have ind := InitialMoment.independent V c P (multiplicity w) nz (by
      intro n
      obtain ⟨u,rfl⟩ := realize n
      rw [value_word,value_word]
      exact maxi u) (by
      intro n
      obtain ⟨u,rfl⟩ := realize n
      rw [value_word,value_word]
      exact least u)
    have card := ind.fintype_card_le_finrank
    simp only [box,Fintype.card_pi,Fintype.card_fin,Module.finrank_pi,InitialMoment.multiplicity] at card
    exact card
  · have le := Prod.Lex.le_iff.mp (least u hu)
    rw [size,size] at le
    exact le.elim LT.lt.le (fun eq => eq.1.le)

end Sic4.SIC
