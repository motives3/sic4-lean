import Sic4.FourierTransfer

/-! Opposite poles among five cyclic ratios in residue characteristic three. -/

namespace Sic4.Ternary
open IsLocalRing FourierTail Finset

/-- On two sites, clearing the product of the two c-values expresses
the mixed moment of d and b using only first and second moments of b,c.
The identity still holds when either c-value vanishes. -/
private theorem two_tail_relation {F ι : Type} [Field F] [Fintype ι]
    (n : Fintype.card ι = 5) (b c d : ι → F) (rel : ∀ i, b i = c i * d i)
    {s : Finset ι} (hs : 3 ≤ s.card) (e : ∀ i ∈ s, c i = 0) :
    (∑ i, b i)^2 * (∑ i, c i) - 2 * (∑ i, b i) * (∑ i, c i * b i) +
      (∑ i, c i) * (∑ i, (b i)^2) =
    ((∑ i, c i)^2 - ∑ i, (c i)^2) * (∑ i, d i * b i) := by
  classical
  obtain ⟨t,ts,ht⟩ := exists_subset_card_eq hs
  have size : (univ \ t).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,n,ht]
  obtain ⟨u,v,ne,pair⟩ := card_eq_two.mp size
  have sum2 (f : ι → F) (z : ∀ i ∈ s, f i = 0) : ∑ i, f i = f u + f v := by
    have eq : ∑ i ∈ univ \ t, f i = ∑ i, f i := by
      apply sum_subset (subset_univ _)
      intro i hi hx
      exact z i (ts (by by_contra hn; exact hx (mem_sdiff.mpr ⟨hi,hn⟩)))
    rw [← eq,pair,sum_insert (by simpa using ne : u ∉ ({v} : Finset ι)),sum_singleton]
  have eb (i) (hi : i ∈ s) : b i = 0 := by rw [rel,e i hi,zero_mul]
  rw [sum2 b eb, sum2 c e, sum2 (fun i => c i * b i) (fun i hi => by simp [e i hi]),
    sum2 (fun i => (b i)^2) (fun i hi => by simp [eb i hi]),
    sum2 (fun i => (c i)^2) (fun i hi => by simp [e i hi]),
    sum2 (fun i => d i * b i) (fun i hi => by simp [eb i hi]), rel u, rel v]
  ring

/-- A pole in x and one in the reciprocal of y are incompatible with
integral z and the two prescribed mixed moments. -/
theorem no_pole_pair {K ι : Type} [Field K] [Fintype ι] {V : ValuationSubring K}
    [CharP (ResidueField V) 3] {q : ResidueField V} {x y z : ι → K}
    (n : Fintype.card ι = 5) (hq : q^2 = -1)
    (hx : PairData V x (-1+q) (-1-q)) (hy : PairData V y (-1+q) (-1-q))
    (prod : ∀ i, x i * y i * z i = 1)
    (mix : Reduces V (∑ i, y i * (x i)⁻¹) (-1))
    (mz : Reduces V (∑ i, z i * (x i)⁻¹) (-1))
    (ex : ∃ i, x i ∉ V) (ey : ∃ i, (y i)⁻¹ ∉ V) (iz : ∀ i, z i ∈ V) : False := by
  have h3 : (3 : ResidueField V) = 0 := by simpa using CharP.cast_eq_zero (ResidueField V) 3
  have h2 : (2 : ResidueField V) ≠ 0 := by
    intro e
    apply (one_ne_zero : (1 : ResidueField V) ≠ 0)
    linear_combination h3 - e
  letI : NeZero (2 : ResidueField V) := ⟨h2⟩
  have ix := (one_side n hx).resolve_left (not_forall.mpr ex)
  have iy := (one_side n hy).resolve_right (not_forall.mpr ey)
  choose b hb using fun i => red_of_mem (ix i)
  choose c hc using fun i => red_of_mem (iy i)
  choose d hd using fun i => red_of_mem (iz i)
  have rel (i) : b i = c i * d i := by
    have e : (x i)⁻¹ = y i * z i := inv_eq_of_mul_eq_one_right (by rw [← mul_assoc,prod])
    apply (hb i).unique
    rw [e]
    exact (hc i).mul (hd i)
  obtain ⟨s,hs,poles⟩ := three_poles hy.revFirst.mem hy.revSecond.mem ey
  have van (i) (hi : i ∈ s) : c i = 0 := by
    apply (hc i).unique
    simpa only [inv_inv] using inv_red_of_pole (poles i hi)
  have m := two_tail_relation n b c d rel hs van
  rw [(reduces_sum hb).unique hx.revFirst, (reduces_sum hc).unique hy.first,
    (reduces_sum fun i => (hc i).mul (hb i)).unique mix,
    (reduces_sum fun i => (hb i).sq).unique hx.revSecond,
    (reduces_sum fun i => (hc i).sq).unique hy.second,
    (reduces_sum fun i => (hd i).mul (hb i)).unique mz] at m
  have p : (-1-q)*(-1+q) = 2 := by linear_combination -hq
  have ne : -1+q ≠ 0 := right_ne_zero_of_mul (p.trans_ne h2)
  apply mul_ne_zero h2 (pow_ne_zero 2 ne)
  linear_combination m - (-1-q)*p - (-1-q)*h3

end Sic4.Ternary
