import Sic4.TernaryMoments
import Mathlib.Data.Set.Card

/-! Independent multiplicity bounds for the letters of a maximal word. -/
noncomputable section
namespace Sic4.SIC
open Finset

variable {K : Type} [Field K] (V : ValuationSubring K) {I E : Type} [Fintype I]

/-- Group equal scalar values. The one-letter problem then has only as
many points as distinct values, regardless of cancellation in each group. -/
private theorem scalar_cut (c p : I → K) (hp : ∀ i, p i ∈ V) (n : ℕ) :
    ∃ m : ℕ, m ≤ (Set.range p).ncard - 1 ∧
      V.valuation (∑ i, c i * p i ^ n) ≤ V.valuation (∑ i, c i * p i ^ m) := by
  classical
  let r := Set.range p
  letI : Fintype r := (Set.finite_range p).fintype
  let val (i : I) : r := ⟨p i,i,rfl⟩
  let coeff (x : r) := ∑ i, if val i = x then c i else 0
  let q (x : r) (_ : Unit) : K := x.val
  have intg (x : r) (e : Unit) : q x e ∈ V := by
    obtain ⟨i,h⟩ := x.property
    change x.val ∈ V
    rw [← h]
    exact hp i
  have reindex (u : List Unit) :
      (∑ x : r, coeff x * (u.map (q x)).prod) = ∑ i, c i * p i ^ u.length := by
    simp only [coeff,q,List.map_const', List.prod_replicate, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp [val]
  obtain ⟨w,hw,h⟩ := short_word_maximum V coeff q intg
  refine ⟨w.length,?_,?_⟩
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact hw
  · simpa only [reindex,List.length_replicate] using h (List.replicate n ())

private theorem letter_split [DecidableEq E] (w : List E) (e : E) (p : E → K) :
    (w.map p).prod = ((w.filter (· != e)).map p).prod * p e ^ w.count e := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases h : a = e
    · subst a
      simp only [List.map_cons,List.prod_cons,ih,List.count_cons_self,pow_succ]
      simp
      ring
    · simp [h,ih,mul_assoc]

private theorem letter_length [DecidableEq E] (w : List E) (e : E) :
    (w.filter (· != e)).length + w.count e = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases h : a = e
    · subst a
      simp
      omega
    · simp [h]
      omega

theorem sum_counts [DecidableEq E] [Fintype E] (w : List E) :
    (∑ e, w.count e) = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.count_cons, beq_iff_eq, sum_add_distrib, ih, sum_ite_eq,
      mem_univ, if_true, List.length_cons]

/-- A shortest maximal word uses each letter strictly fewer times than the
number of distinct column values, provided the index set is nonempty. -/
theorem box_maximum [Fintype E] (c : I → K) (P : I → E → K) (hp : ∀ i e, P i e ∈ V)
    (b : E → ℕ) (hb : ∀ e, (Set.range (fun i => P i e)).ncard ≤ b e + 1) :
    ∃ w : List E, w.length ≤ ∑ e, b e ∧ ∀ u : List E,
      V.valuation (∑ i, c i * (u.map (P i)).prod) ≤
      V.valuation (∑ i, c i * (w.map (P i)).prod) := by
  classical
  let f (u : List E) := ∑ i, c i * (u.map (P i)).prod
  have exists_len : ∃ n : ℕ, ∃ w : List E, w.length = n ∧
      ∀ u : List E, V.valuation (f u) ≤ V.valuation (f w) := by
    obtain ⟨w,hw⟩ := word_maximum V c P hp
    exact ⟨w.length,w,rfl,hw⟩
  obtain ⟨w,hw,h⟩ := Nat.find_spec exists_len
  refine ⟨w,?_,h⟩
  rw [← sum_counts w]
  apply sum_le_sum
  intro e _
  let v := w.filter (· != e)
  let d (i : I) := c i * (v.map (P i)).prod
  obtain ⟨m,hm,hcut⟩ := scalar_cut V d (fun i => P i e) (fun i => hp i e) (w.count e)
  let u := v ++ List.replicate m e
  have start : f w = ∑ i, d i * P i e ^ w.count e := by
    exact sum_congr rfl fun i _ => by rw [letter_split w e,mul_assoc]
  have finish : f u = ∑ i, d i * P i e ^ m := by
    simp only [f,u,d,List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,mul_assoc]
  have change_word : V.valuation (f w) ≤ V.valuation (f u) := by rwa [start,finish]
  have short : w.length ≤ u.length := hw.le.trans
    (Nat.find_min' exists_len ⟨u,rfl,fun x => (h x).trans change_word⟩)
  rw [show u.length = v.length + m by simp [u]] at short
  have size : v.length + w.count e = w.length := letter_length w e
  have bound := hb e
  omega

private theorem unit_pow_mul {d : K} (hd : d ∈ V) (hi : d⁻¹ ∈ V)
    (hn : d ≠ 0) (n : ℕ) (x : K) :
    V.valuation (d^n * x) = V.valuation x := by
  have one : V.valuation d = 1 := by
    apply le_antisymm ((V.valuation_le_one_iff _).mpr hd)
    rw [← V.valuation.map_one]
    exact (V.valuation_le_iff _ _).mpr ⟨⟨d⁻¹,hi⟩,inv_mul_cancel₀ hn⟩
  rw [map_mul,map_pow,one,one_pow,one_mul]

/-- Multiplication by the reversed column to the power b shifts the
exponent interval from [0,2b] to [-b,b] up to a common unit. -/
private theorem balanced_scalar (c p q : I → K) (hp : ∀ i, p i ∈ V)
    (b : ℕ) (hb : (Set.range p).ncard ≤ 2*b + 1)
    {d : K} (hd : d ∈ V) (hi : d⁻¹ ∈ V) (hn : d ≠ 0)
    (pair : ∀ i, p i * q i = d) (n : ℕ) :
    ∃ k : ℕ, k ≤ b ∧
      (V.valuation (∑ i, c i * p i ^ n) ≤ V.valuation (∑ i, c i * p i ^ k) ∨
       V.valuation (∑ i, c i * p i ^ n) ≤ V.valuation (∑ i, c i * q i ^ k)) := by
  have pos (j : ℕ) :
      V.valuation (∑ i, c i * q i ^ b * p i ^ (j+b)) = V.valuation (∑ i, c i * p i ^ j) := by
    refine Eq.trans ?_ (unit_pow_mul V hd hi hn b _)
    apply congrArg V.valuation
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [pow_add,← pair i,mul_pow]
    ring
  obtain ⟨m,hm,cut⟩ := scalar_cut V (fun i => c i * q i ^ b) p hp (n+b)
  rw [pos] at cut
  rcases le_total b m with l|l
  · refine ⟨m-b,by omega,Or.inl ?_⟩
    rw [← pos (m-b),Nat.sub_add_cancel l]
    exact cut
  · refine ⟨b-m,by omega,Or.inr (cut.trans_eq ?_)⟩
    refine Eq.trans ?_ (unit_pow_mul V hd hi hn m _)
    apply congrArg V.valuation
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [show q i ^ b = q i ^ (b-m) * q i ^ m by rw [← pow_add,Nat.sub_add_cancel l],
      ← pair i,mul_pow]
    ring

/-- The box and reversal restrictions hold for every shortest maximizer.
This lets us break ties by an independent monomial order. -/
theorem balanced_of_shortest [Fintype E] [DecidableEq E] (c : I → K) (P : I → E → K)
    (hp : ∀ i e, P i e ∈ V) (b : E → ℕ)
    (hb : ∀ e, (Set.range (fun i => P i e)).ncard ≤ 2*b e + 1) (rev : E → E)
    (pair : ∀ e, ∃ d : K, d ∈ V ∧ d⁻¹ ∈ V ∧ d ≠ 0 ∧ ∀ i, P i e * P i (rev e) = d)
    (fixed : ∀ e, rev e = e → b e = 0)
    (w : List E) (least : ∀ u : List E, V.valuation (∑ i, c i * (w.map (P i)).prod) ≤
      V.valuation (∑ i, c i * (u.map (P i)).prod) → w.length ≤ u.length) :
    (∀ e, w.count e ≤ b e) ∧ (∀ e, w.count e = 0 ∨ w.count (rev e) = 0) := by
  classical
  let f (u : List E) := ∑ i, c i * (u.map (P i)).prod
  change ∀ u, V.valuation (f w) ≤ V.valuation (f u) → w.length ≤ u.length at least
  have cut (e) : w.count e ≤ b e := by
    obtain ⟨d,hd,hi,hn,eq⟩ := pair e
    let v := w.filter (· != e)
    let coeff (i : I) := c i * (v.map (P i)).prod
    obtain ⟨k,hk,hcut⟩ := balanced_scalar V coeff _ _ (fun i => hp i e)
      (b e) (hb e) hd hi hn eq (w.count e)
    have start : f w = ∑ i, coeff i * P i e ^ w.count e :=
      sum_congr rfl fun i _ => by rw [letter_split w e,mul_assoc]
    have shorter (a : E)
        (ha : V.valuation (∑ i, coeff i * P i e ^ w.count e) ≤
          V.valuation (∑ i, coeff i * P i a ^ k)) : w.count e ≤ b e := by
      let u := v ++ List.replicate k a
      have finish : f u = ∑ i, coeff i * P i a ^ k := by
        simp only [f,u,coeff,List.map_append,List.map_replicate,List.prod_append,
          List.prod_replicate,mul_assoc]
      have short := least u (by rwa [start,finish])
      rw [show u.length = v.length + k by simp [u]] at short
      have size : v.length + w.count e = w.length := letter_length w e
      omega
    exact hcut.elim (shorter e) (shorter (rev e))
  refine ⟨cut,fun e => ?_⟩
  by_cases same : rev e = e
  · exact Or.inl (Nat.eq_zero_of_le_zero ((cut e).trans_eq (fixed e same)))
  by_contra! both
  have mem : e ∈ w := by_contradiction fun ne => both.1 (List.count_eq_zero_of_not_mem ne)
  have opp : rev e ∈ w.erase e := (List.mem_erase_of_ne same).mpr
    (by_contradiction fun ne => both.2 (List.count_eq_zero_of_not_mem ne))
  obtain ⟨d,hd,_,_,eq⟩ := pair e
  let u := (w.erase e).erase (rev e)
  have reduce : f w = d * f u := by
    unfold f
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← List.prod_map_erase (P i) mem,← List.prod_map_erase (P i) opp,← eq i]
    unfold u
    ring
  have short := least u ((V.valuation_le_iff _ _).mpr ⟨⟨d,hd⟩,reduce.symm⟩)
  have one := List.length_erase_add_one mem
  have two : u.length + 1 = (w.erase e).length := List.length_erase_add_one opp
  omega

/-- Some maximal word contains no opposite pair and uses at most b
copies of a letter whose column takes at most 2b+1 distinct values.
The reversal map need not be an involution. -/
theorem balanced_maximum [Fintype E] [DecidableEq E] (c : I → K) (P : I → E → K)
    (hp : ∀ i e, P i e ∈ V) (b : E → ℕ)
    (hb : ∀ e, (Set.range (fun i => P i e)).ncard ≤ 2*b e + 1) (rev : E → E)
    (pair : ∀ e, ∃ d : K, d ∈ V ∧ d⁻¹ ∈ V ∧ d ≠ 0 ∧ ∀ i, P i e * P i (rev e) = d)
    (fixed : ∀ e, rev e = e → b e = 0) :
    ∃ w : List E, (∀ e, w.count e ≤ b e) ∧ (∀ e, w.count e = 0 ∨ w.count (rev e) = 0) ∧
      ∀ u : List E, V.valuation (∑ i, c i * (u.map (P i)).prod) ≤
        V.valuation (∑ i, c i * (w.map (P i)).prod) := by
  classical
  let f (u : List E) := ∑ i, c i * (u.map (P i)).prod
  have exists_len : ∃ n : ℕ, ∃ w : List E, w.length = n ∧
      ∀ u : List E, V.valuation (f u) ≤ V.valuation (f w) := by
    obtain ⟨w,hw⟩ := word_maximum V c P hp
    exact ⟨w.length,w,rfl,hw⟩
  obtain ⟨w,hw,h⟩ := Nat.find_spec exists_len
  have least (u) (hu : V.valuation (f w) ≤ V.valuation (f u)) : w.length ≤ u.length :=
    hw.le.trans (Nat.find_min' exists_len ⟨u,rfl,fun x => (h x).trans hu⟩)
  obtain ⟨cut,side⟩ := balanced_of_shortest V c P hp b hb rev pair fixed w least
  exact ⟨w,cut,side,h⟩

end Sic4.SIC
