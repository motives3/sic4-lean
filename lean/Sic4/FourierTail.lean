import Sic4.PoleReduction
import Mathlib.Tactic.LinearCombination

/-! A five-term bound for simultaneous escape of reciprocal ratios. All
residues refer to the same valuation ring. -/
noncomputable section
namespace Sic4.FourierTail
open Finset IsLocalRing
variable {K : Type} [Field K] {V : ValuationSubring K}
variable {ι : Type} [Fintype ι]

/-- The element is integral and has the stated residue. -/
def Reduces (V : ValuationSubring K) (x : K) (t : ResidueField V) : Prop :=
  ∃ r : V, (r : K) = x ∧ residue V r = t

theorem Reduces.mem {x : K} {u : ResidueField V} (h : Reduces V x u) : x ∈ V := by
  obtain ⟨r,rfl,_⟩ := h
  exact r.property

theorem Reduces.unique {x : K} {u v : ResidueField V}
    (h : Reduces V x u) (g : Reduces V x v) : u=v := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,e,rfl⟩ := g
  exact congrArg (residue V) (Subtype.ext e.symm)

theorem Reduces.mul {x y : K} {u v : ResidueField V}
    (h : Reduces V x u) (g : Reduces V y v) : Reduces V (x*y) (u*v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  exact ⟨a*b,rfl,map_mul _ _ _⟩

theorem Reduces.sq {x : K} {u : ResidueField V} (h : Reduces V x u) :
    Reduces V (x^2) (u^2) := by simpa only [pow_two] using h.mul h

theorem reduces_sum {x : ι → K} {f : ι → ResidueField V} (hx : ∀ i, Reduces V (x i) (f i)) :
    Reduces V (∑ i, x i) (∑ i, f i) := by
  choose r hr he using hx
  refine ⟨∑ i, r i,?_,?_⟩
  · change V.toSubring.subtype (∑ i, r i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hr i
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => he i

theorem red_of_mem {x : K} (h : x ∈ V) :
    ∃ t : ResidueField V, Reduces V x t := ⟨_,⟨x,h⟩,rfl,rfl⟩

theorem inv_red_of_pole {x : K} (h : x ∉ V) : Reduces V x⁻¹ 0 := by
  let a : V := ⟨x⁻¹,(V.mem_or_inv_mem _).resolve_left h⟩
  refine ⟨a,rfl,?_⟩
  rw [IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]
  apply lt_of_le_of_ne (V.valuation_le_one a)
  intro he
  apply h
  rw [← V.valuation_le_one_iff]
  change V.valuation x⁻¹ = 1 at he
  rw [map_inv₀,inv_eq_one] at he
  exact he.le

private theorem three_terms {F : Type} [Field F] [NeZero (2 : F)]
    {u : ι → F} (h : ∑ i, u i = 0) (k : ∑ i, u i ^ 2 = 0)
    (e : ∃ i, u i ≠ 0) :
    ∃ s : Finset ι, 3 ≤ s.card ∧ ∀ i ∈ s, u i ≠ 0 := by
  classical
  let s := univ.filter (fun i => u i ≠ 0)
  have nz (i) (hi : i ∈ s) : u i ≠ 0 := (mem_filter.mp hi).2
  have zero (i) (hi : i ∉ s) : u i = 0 := by simpa [s] using hi
  obtain ⟨i,hi⟩ := e
  have pos : 0 < s.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have h₁ : ∑ i ∈ s, u i = 0 :=
    (sum_subset (subset_univ _) fun j _ hj => zero j hj).trans h
  have h₂ : ∑ i ∈ s, u i ^ 2 = 0 :=
    (sum_subset (subset_univ _) fun j _ hj => by simp [zero j hj]).trans k
  refine ⟨s,?_,nz⟩
  by_contra ht
  have hh : s.card = 1 ∨ s.card = 2 := by omega
  rcases hh with ha|hb
  · obtain ⟨a,hs⟩ := card_eq_one.mp ha
    rw [hs,sum_singleton] at h₁
    exact nz a (by simp [hs]) h₁
  obtain ⟨a,b,hab,hs⟩ := card_eq_two.mp hb
  have hn : a ∉ ({b} : Finset ι) := by simpa using hab
  rw [hs,sum_insert hn,sum_singleton] at h₁ h₂
  rw [eq_neg_of_add_eq_zero_left h₁,neg_sq,← two_mul] at h₂
  exact mul_ne_zero (NeZero.ne (2 : F)) (pow_ne_zero _ (nz b (by simp [hs]))) h₂

/-- Bounded first and second power sums force at least three poles
as soon as one term has a pole. -/
theorem three_poles [NeZero (2 : ResidueField V)] {x : ι → K}
    (h : (∑ i, x i) ∈ V) (k : (∑ i, x i ^ 2) ∈ V) (he : ∃ i, x i ∉ V) :
    ∃ s : Finset ι, 3 ≤ s.card ∧ ∀ i ∈ s, x i ∉ V := by
  classical
  obtain ⟨a,ha⟩ := he
  letI : Nonempty ι := ⟨a⟩
  obtain ⟨m,_,hm⟩ := exists_max_image univ (fun i => V.valuation (x i)) univ_nonempty
  have hp : x m ∉ V := by
    intro hn
    exact ha ((V.valuation_le_one_iff _).mp ((hm _ (mem_univ _)).trans
      ((V.valuation_le_one_iff _).mpr hn)))
  have hn : x m ≠ 0 := fun h0 => hp (h0.symm ▸ V.zero_mem)
  have ht := inv_red_of_pole hp
  have bounded (i) : x i * (x m)⁻¹ ∈ V := by
    obtain ⟨b,hb⟩ := (V.valuation_le_iff _ _).mp (hm i (mem_univ _))
    rw [← hb,mul_assoc,mul_inv_cancel₀ hn,mul_one]
    exact b.property
  choose u hu using fun i => red_of_mem (bounded i)
  have h₁ : ∑ i, u i = 0 := by
    obtain ⟨t,ht'⟩ := red_of_mem h
    have H := reduces_sum hu
    rw [← sum_mul] at H
    exact (H.unique (ht'.mul ht)).trans (mul_zero _)
  have h₂ : ∑ i, (u i)^2 = 0 := by
    obtain ⟨t,ht'⟩ := red_of_mem k
    have H := reduces_sum fun i => (hu i).sq
    simp only [mul_pow,← sum_mul] at H
    simpa using H.unique (ht'.mul ht.sq)
  have um : u m = 1 := by
    apply (hu m).unique
    rw [mul_inv_cancel₀ hn]
    exact ⟨1,rfl,map_one _⟩
  obtain ⟨s,hs,ns⟩ := three_terms h₁ h₂ ⟨m,um.symm ▸ one_ne_zero⟩
  refine ⟨s,hs,fun i hi hb => ?_⟩
  obtain ⟨t,ht'⟩ := red_of_mem hb
  exact ns i hi (((hu i).unique (ht'.mul ht)).trans (mul_zero _))

/-- First and second sums for a ratio and its reciprocal. -/
structure PairData (V : ValuationSubring K) (x : ι → K) (S U : ResidueField V) : Prop where
  first : Reduces V (∑ i, x i) S
  second : Reduces V (∑ i, (x i)^2) U
  revFirst : Reduces V (∑ i, (x i)⁻¹) U
  revSecond : Reduces V (∑ i, (x i)⁻¹^2) S

variable {x y z : ι → K} {S U : ResidueField V}

theorem PairData.flip (h : PairData V x S U) : PairData V x⁻¹ U S := by
  refine ⟨h.revFirst,h.revSecond,?_,?_⟩ <;> simp only [Pi.inv_apply,inv_inv]
  · exact h.first
  · exact h.second

section Five
variable [NeZero (2 : ResidueField V)] (hc : Fintype.card ι = 5)
include hc

/-- Two directions of the same edge cannot both have a pole.
Their pole sets would be disjoint triples among five labels. -/
theorem one_side (h : PairData V x S U) : (∀ i, x i ∈ V) ∨ ∀ i, (x i)⁻¹ ∈ V := by
  classical
  by_contra! e
  obtain ⟨s,hs,ns⟩ := three_poles h.first.mem h.second.mem e.1
  obtain ⟨t,ht,nt⟩ := three_poles h.revFirst.mem h.revSecond.mem e.2
  have hd : Disjoint s t := disjoint_left.mpr fun i hi hj =>
    nt i hj ((V.mem_or_inv_mem _).resolve_left (ns i hi))
  have hcard := card_le_univ (s ∪ t)
  rw [card_union_of_disjoint hd] at hcard
  omega

omit [NeZero (2 : ResidueField V)] in
/-- Two entries supported on at most two common sites have singular
centered second moment matrix when centered with divisor two. -/
theorem two_sites {F : Type} [Field F] (X Y : ι → F) {s : Finset ι}
    (hs : 3 ≤ s.card) (h : ∀ i ∈ s, X i = 0 ∧ Y i = 0) :
    (2*(∑ i, X i * Y i) - (∑ i, X i)*(∑ i, Y i))^2 =
    (2*(∑ i, X i ^ 2) - (∑ i, X i)^2)*(2*(∑ i, Y i ^ 2) - (∑ i, Y i)^2) := by
  classical
  obtain ⟨t,ts,ht⟩ := exists_subset_card_eq hs
  have ht' : (univ \ t).card = 2 := by rw [card_sdiff_of_subset (subset_univ _),card_univ,hc,ht]
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp ht'
  have sum2 (f : ι → F) (hz : ∀ i ∈ s, f i = 0) : ∑ i, f i = f a + f b := by
    have H : ∑ i ∈ univ \ t, f i = ∑ i, f i := by
      apply sum_subset (subset_univ _)
      intro i hi hx
      exact hz i (ts (by by_contra e; exact hx (mem_sdiff.mpr ⟨hi,e⟩)))
    rw [← H,he,sum_insert (by simpa using hab : a ∉ ({b} : Finset ι)),sum_singleton]
  rw [sum2 X (fun i hi => (h i hi).1),sum2 Y (fun i hi => (h i hi).2),
    sum2 (fun i => X i * Y i) (fun i hi => by simp [(h i hi).1]),
    sum2 (fun i => X i ^ 2) (fun i hi => by simp [(h i hi).1]),
    sum2 (fun i => Y i ^ 2) (fun i hi => by simp [(h i hi).2])]
  ring

/-- A pole in x and one in the reverse of y force a two-site identity.
Whichever orientation of z is bounded supplies three common zeros. -/
theorem mixed_identity (hx : PairData V x S U) (hy : PairData V y S U)
    (hz : PairData V z S U) (prod : ∀ i, x i * y i * z i = 1)
    (mix : Reduces V (∑ i, y i * (x i)⁻¹) 5)
    (ex : ∃ i, x i ∉ V) (ey : ∃ i, (y i)⁻¹ ∉ V) :
    (10 - S*U)^2 = (2*U-S^2)*(2*S-U^2) := by
  have ix := (one_side hc hx).resolve_left (not_forall.mpr ex)
  have by' := (one_side hc hy).resolve_right (not_forall.mpr ey)
  choose X hX using fun i => red_of_mem (by' i)
  choose Y hY using fun i => red_of_mem (ix i)
  have vanish : ∃ s : Finset ι, 3 ≤ s.card ∧ ∀ i ∈ s, X i = 0 ∧ Y i = 0 := by
    rcases one_side hc hz with f|g
    · obtain ⟨s,hs,es⟩ := three_poles hy.revFirst.mem hy.revSecond.mem ey
      refine ⟨s,hs,fun i hi => ?_⟩
      obtain ⟨t,ht⟩ := red_of_mem (f i)
      have e : Reduces V (y i) 0 := by simpa only [inv_inv] using inv_red_of_pole (es i hi)
      have q : (x i)⁻¹ = y i * z i := inv_eq_of_mul_eq_one_right (by rw [← mul_assoc,prod])
      refine ⟨(hX i).unique e,(hY i).unique ?_⟩
      rw [q]
      simpa only [zero_mul] using e.mul ht
    · obtain ⟨s,hs,es⟩ := three_poles hx.first.mem hx.second.mem ex
      refine ⟨s,hs,fun i hi => ?_⟩
      obtain ⟨t,ht⟩ := red_of_mem (g i)
      have e := inv_red_of_pole (es i hi)
      have q : y i = (x i)⁻¹ * (z i)⁻¹ := by
        rw [← mul_inv]
        exact (inv_eq_of_mul_eq_one_right (by rw [mul_right_comm,prod])).symm
      refine ⟨(hX i).unique ?_,(hY i).unique e⟩
      rw [q]
      simpa only [zero_mul] using e.mul ht
  obtain ⟨s,hs,es⟩ := vanish
  have id := two_sites hc X Y hs es
  rw [(reduces_sum hX).unique hy.first, (reduces_sum hY).unique hx.revFirst,
    (reduces_sum fun i => (hX i).sq).unique hy.second,
    (reduces_sum fun i => (hY i).sq).unique hx.revSecond,
    (reduces_sum fun i => (hX i).mul (hY i)).unique mix] at id
  norm_num at id
  exact id

/-- If the centered determinant does not vanish, there are no poles.
Two opposite cyclic directions suffice in the mixed comparison. -/
theorem integral_of_mixed (hx : PairData V x S U) (hy : PairData V y S U)
    (hz : PairData V z S U) (prod : ∀ i, x i * y i * z i = 1)
    (my : Reduces V (∑ i, y i * (x i)⁻¹) 5)
    (mz : Reduces V (∑ i, z i * (x i)⁻¹) 5)
    (hne : (10 - S*U)^2 ≠ (2*U-S^2)*(2*S-U^2)) :
    ∀ i, x i ∈ V := by
  intro i
  by_contra hi
  have ep : ∃ r, x r ∉ V := ⟨i,hi⟩
  have iy : (y i)⁻¹ ∈ V := by
    by_contra he
    exact hne (mixed_identity hc hx hy hz prod my ep ⟨i,he⟩)
  have iz : (z i)⁻¹ ∈ V := by
    by_contra he
    exact hne (mixed_identity hc hx hz hy (fun j => by rw [mul_right_comm,prod]) mz ep ⟨i,he⟩)
  have q : x i = (y i)⁻¹ * (z i)⁻¹ := by
    rw [← mul_inv]
    exact (inv_eq_of_mul_eq_one_right (by rw [mul_comm _ (x i), ← mul_assoc,prod])).symm
  exact hi (q.symm ▸ V.mul_mem _ _ iy iz)

end Five
end Sic4.FourierTail
