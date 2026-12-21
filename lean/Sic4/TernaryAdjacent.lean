import Sic4.TernaryCap
import Sic4.TernaryPair
import Sic4.FourierAdjacent

/-! Two adjacent ternary blocks would cover all sixteen labels by two
sets of endpoints, each of size at most seven. -/

namespace Sic4.Ternary

open IsLocalRing FourierTail Finset
open FourierPair (Idx cross)

variable {K : Type} [Field K] {V : ValuationSubring K}
  {R : Reciprocal K (1/5)} {p : Fin 3 ↪ Label} {u : Idx ↪ Label}
  {q : Bool → ResidueField V} {h : ResidueField V}

private theorem hit_of_ratios {l : Label} (away : ∀ i, p i ≠ l)
    (rat : ∀ i j, Reduces V (ratio R p i j l) 1) : l ∈ hits R V p := by
  refine mem_hits.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · intro hm
    obtain ⟨i, _, hi⟩ := mem_map.mp hm
    exact away i hi
  · intro i j
    simpa only [Pi.one_apply, div_one] using rat i j

variable [CharP (ResidueField V) 3]

/-- A separately normalized column or row that is constant and nonzero
on a triple gives the required column ratios there by reciprocity. -/
private theorem outside_hit (hq : ∀ r, q r ^ 2 = -1) (hh : h ≠ 0)
    (red : ∀ i j, Reduces V (R.gram (u i) (u j)) (pair q h i j))
    (l : Label) (away : ∀ i, u i ≠ l) : ∃ r, l ∈ hits R V (side u r) := by
  obtain ⟨s,t,x,y,a,b,w,hs,ht,xn,yn,hx,hy,ha,hb,pr,dot⟩ :=
    FourierPivot.rescale R V u l away (pair q h) (pair_rank hq hh) red
  obtain ⟨r, hr⟩ := some_constant hq hh ha hb xn yn pr dot
  refine ⟨r, hit_of_ratios (fun i => away (r,i)) ?_⟩
  intro i j
  rcases hr with ⟨c, hc, z⟩ | ⟨c, hc, z⟩
  · have col (k) : Reduces V (R.gram (u (r,k)) l * t) c := by rw [← z k]; exact hx _
    have eq := (col i).div (col j) hc
    rw [mul_div_mul_right _ _ ht, div_self hc] at eq
    exact eq
  · have row (k) : Reduces V (s * R.gram l (u (r,k))) c := by rw [← z k]; exact hy _
    have eq := (row j).div (row i) hc
    rw [mul_div_mul_left _ _ hs, div_self hc] at eq
    have rev : ratio R (side u r) i j l = R.gram l (u (r,j)) / R.gram l (u (r,i)) := by
      apply (div_eq_div_iff (R.gram_ne _ _) (R.gram_ne _ _)).mpr
      exact (R.angle _ _ (away (r,i))).trans (R.angle _ _ (away (r,j)).symm).symm
    rwa [rev]

private theorem opposite_hit (hh : h ≠ 0)
    (red : ∀ i j, Reduces V (R.gram (u i) (u j)) (pair q h i j))
    (r : Bool) (i : Fin 3) : u (!r,i) ∈ hits R V (side u r) := by
  have ne : r ≠ (!r) := by cases r <;> decide
  have hn : cross h r ≠ 0 := by
    have h3 : (3 : ResidueField V) = 0 := by simpa using CharP.cast_eq_zero (ResidueField V) 3
    have h5 : (5 : ResidueField V) ≠ 0 := by
      intro z
      apply (one_ne_zero : (1 : ResidueField V) ≠ 0)
      linear_combination 2 * h3 - z
    cases r
    · exact div_ne_zero one_ne_zero (mul_ne_zero h5 hh)
    · exact hh
  have link (j : Fin 3) : Reduces V (R.gram (u (r,j)) (u (!r,i))) (cross h r) := by
    simpa only [pair, Matrix.of_apply, if_neg ne] using red (r,j) (!r,i)
  apply hit_of_ratios
  · intro j e
    exact ne (congrArg Prod.fst (u.injective e))
  · intro j k
    have eq := (link j).div (link k) hn
    rw [div_self hn] at eq
    exact eq

/-- No diagonal gauge of a reciprocal Gram has two such adjacent triples. -/
theorem no_adjacent_gauge (R : Reciprocal K (1/5)) (u : Idx ↪ Label)
    (hq : ∀ r, q r ^ 2 = -1) (hh : h ≠ 0) (z : Label → K) (hn : ∀ i, z i ≠ 0)
    (red : ∀ i j, Reduces V (z (u i) * R.gram (u i) (u j) / z (u j)) (pair q h i j)) :
    False := by
  obtain ⟨B, hb⟩ := regauge R z hn
  have block : ∀ i j, Reduces V (B.gram (u i) (u j)) (pair q h i j) := by
    simpa only [hb] using red
  let E (r : Bool) := hits B V (side u r)
  have bound (r) : (E r).card ≤ 7 := by
    apply hit_bound (hq r)
    intro i j
    simpa only [pair, Matrix.of_apply, if_true] using block (r,i) (r,j)
  have covers : (univ : Finset Label) ⊆ E false ∪ E true := by
    intro l _
    apply mem_union.mpr
    by_cases inside : ∃ i, u i = l
    · obtain ⟨⟨r,i⟩, rfl⟩ := inside
      cases r
      · exact .inr (opposite_hit hh block true i)
      · exact .inl (opposite_hit hh block false i)
    · obtain ⟨r, hr⟩ := outside_hit hq hh block l (fun i hi => inside ⟨i,hi⟩)
      cases r
      · exact .inl hr
      · exact .inr hr
  have le := (card_le_card covers).trans (card_union_le _ _)
  rw [card_univ, show Fintype.card Label = 16 from Fintype.card_fin 16] at le
  have hf := bound false
  have ht := bound true
  omega

end Sic4.Ternary
