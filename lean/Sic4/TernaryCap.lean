import Sic4.TernaryMoment
import Sic4.TernaryTail

/-! No eight exterior columns have constant residue ratios on a ternary block. -/
noncomputable section
namespace Sic4.Ternary
open IsLocalRing FourierTail Finset
variable {K : Type} [Field K] {V : ValuationSubring K} [CharP (ResidueField V) 3]
    {R : Reciprocal K (1/5)} {p : Fin 3 ↪ Label} {q : ResidueField V}

private theorem as_ratio {D : Finset Label} {f : D → K} {s : ResidueField V}
    (t : Probe (fun x : D => ratio R p 0 1 x) (fun x : D => ratio R p 1 2 x)
      (fun x : D => ratio R p 2 0 x) f s) :
    ∃ i j, (∀ x : D, f x = ratio R p i j x) ∧ s = deg i j := by
  have h3 : (3 : ResidueField V) = 0 := by simpa using CharP.cast_eq_zero (ResidueField V) 3
  have e : (2 : ResidueField V) = -1 := by linear_combination h3
  cases t with
  | one =>
    refine ⟨0,0,fun _ => (div_self (R.gram_ne _ _)).symm,?_⟩
    simp [deg]
  | x => exact ⟨0,1,fun _ => rfl,by simp [deg]⟩
  | y => exact ⟨1,2,fun _ => rfl,by norm_num [deg]⟩
  | z => exact ⟨2,0,fun _ => rfl,by norm_num [deg]; linear_combination h3⟩
  | ix => exact ⟨1,0,fun _ => inv_div _ _,by simp [deg]⟩
  | iy => exact ⟨2,1,fun _ => inv_div _ _,by norm_num [deg]⟩
  | iz => exact ⟨0,2,fun _ => inv_div _ _,by simpa [deg] using e.symm⟩

open Classical in
def hits (R : Reciprocal K (1/5)) (V : ValuationSubring K) (p : Fin 3 ↪ Label) :=
  (outside p).filter (Endpoint R p (1 : Fin 3 → ResidueField V))

omit [CharP (ResidueField V) 3] in
theorem mem_hits {x : Label} : x ∈ hits R V p ↔
    x ∈ outside p ∧ Endpoint R p (1 : Fin 3 → ResidueField V) x := by
  classical
  exact mem_filter

theorem hit_bound (hq : q^2 = -1)
    (m : ∀ i j, Reduces V (R.gram (p i) (p j)) (H q i j)) :
    (hits R V p).card ≤ 7 := by
  classical
  by_contra ht
  obtain ⟨A,hs,n⟩ := exists_subset_card_eq (show 8 ≤ (hits R V p).card by omega)
  have sub : A ⊆ outside p := fun _ h => (mem_hits.mp (hs h)).1
  let D := outside p \ A
  have hd : Fintype.card D = 5 := by
    rw [Fintype.card_coe,show D = outside p \ A from rfl,card_sdiff_of_subset sub,n,outside_card]
  apply no_five_tails hd hq (fun i : D => ratio_product R p i)
  intro f g s t hf hg
  obtain ⟨i,j,hf',rfl⟩ := as_ratio hf
  obtain ⟨l,h,hg',rfl⟩ := as_ratio hg
  have z := tail_moment hq m sub n (fun _ hx => (mem_hits.mp (hs hx)).2) i j l h
  rw [← sum_attach] at z
  simp only [hf',hg']
  exact z

end Sic4.Ternary
