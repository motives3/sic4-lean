import Sic4.FourierLink
import Sic4.FourierRescale
import Sic4.FourierCover

/-! No adjacent pair of compatible Fourier triples in a valued reciprocal Gram. -/
noncomputable section
namespace Sic4.FourierTail
open IsLocalRing Finset FourierKernel FourierPair
variable {K : Type} [Field K] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} {u : Idx ↪ Label}
    {e k : Bool → ResidueField V} {h : ResidueField V}

theorem Reduces.div {x y : K} {v w : ResidueField V}
    (a : Reduces V x v) (b : Reduces V y w) (hw : w ≠ 0) : Reduces V (x/y) (v/w) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact a.mul (b.inv hw)

private theorem from_column {p : Fin 3 ↪ Label} {q : Label} {t : K}
    {x w : Fin 3 → ResidueField V} (ht : t ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hx : ∀ i, Reduces V (R.gram (p i) q * t) (x i))
    (pure : FourierProfiles.PureMode w x) : Endpoint R p w q := by
  intro i j
  have a := (hx i).div (hx j) (pure.nonzero hw j)
  rw [mul_div_mul_right _ _ ht,pure.ratio] at a
  exact a

private theorem from_row {p : Fin 3 ↪ Label} {q : Label} {s : K}
    {y w : Fin 3 → ResidueField V} (hs : s ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hq : ∀ i, p i ≠ q) (hy : ∀ i, Reduces V (s * R.gram q (p i)) (y i))
    (pure : FourierProfiles.PureMode w⁻¹ y) : Endpoint R p w q := by
  intro i j
  have a := (hy j).div (hy i) (pure.nonzero (fun r => inv_ne_zero (hw r)) i)
  have f : ratio R p i j q = R.gram q (p j) / R.gram q (p i) := by
    refine (div_eq_div_iff (R.gram_ne _ _) (R.gram_ne _ _)).mpr ?_
    exact (R.angle _ _ (hq i)).trans (R.angle _ _ (hq j).symm).symm
  rw [mul_div_mul_left _ _ hs,pure.reversed_ratio] at a
  rw [f]
  exact a

variable [CharZero (ResidueField V)]

/-- With an adjacent pair present, every exterior label would have a
complete endpoint profile on at least one of the two triples. -/
theorem exterior_hit (he : ∀ r, e r^2+e r+1 = 0)
    (hk : ∀ r, 15*k r*(1-k r)=4) (hh : h ≠ 0)
    (red : ∀ i j, Reduces V (R.gram (u i) (u j)) (pair e k h i j))
    (q : Label) (hq : q ∈ exterior u) : ∃ r, q ∈ endpoints R (side u r) (e r) := by
  have ne (i) : u i ≠ q := fun hi =>
    (mem_sdiff.mp hq).2 (mem_map.mpr ⟨i,mem_univ _,hi⟩)
  obtain ⟨s,t,x,y,a,b,w,hs,ht,xn,yn,hx,hy,ha,hb,pr,dot⟩ :=
    FourierPivot.rescale R V u q ne (pair e k h) (pair_rank he hk hh) red
  obtain ⟨r, hr⟩ := some_mode he hk hh ha hb xn yn pr dot
  refine ⟨r,mem_endpoints.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩⟩
  · intro hm
    obtain ⟨j,_,hj⟩ := mem_map.mp hm
    exact ne (r,j) hj
  · rcases hr with hc|hl|hr
    · exact .inl (from_column ht (fun _ => one_ne_zero) (fun i => hx (r,i)) hc)
    · exact .inr (from_column ht (mode_ne (he r)) (fun i => hx (r,i)) hl)
    · exact .inr (from_row hs (mode_ne (he r)) (fun i => ne (r,i)) (fun i => hy (r,i)) hr)

/-- An actual six-label block cannot reduce to the two Fourier triples
with reciprocal constant cross blocks. The ten other labels have no
prior valuation conditions. -/
theorem no_adjacent (he : ∀ r, e r^2+e r+1 = 0)
    (hk : ∀ r, 15*k r*(1-k r)=4) (hh : h ≠ 0)
    (red : ∀ i j, Reduces V (R.gram (u i) (u j)) (pair e k h i j)) : False := by
  apply no_cover (R := R) (u := u) he hk _ _ (exterior_hit he hk hh red)
  · intro r i j
    have H := red (r,i) (r,j)
    simpa only [pair,Matrix.of_apply,if_true] using H
  intro r i
  have H (j : Fin 3) : Reduces V (R.gram (side u r j) (u (!r,i))) (cross h r) := by
    have g := red (r,j) (!r,i)
    have ne : r ≠ (!r) := by cases r <;> decide
    simp only [pair, Matrix.of_apply,if_neg ne] at g
    exact g
  refine mem_endpoints.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,.inl ?_⟩
  · intro hm
    obtain ⟨j,_,hj⟩ := mem_map.mp hm
    have heq : r = (!r) := congrArg Prod.fst (u.injective (show u (r,j) = u (!r,i) from hj))
    cases r <;> cases heq
  · intro j l
    have a := (H j).div (H l) (cross_ne hh r)
    rw [div_self (cross_ne hh r)] at a
    simpa only [Pi.one_apply,div_one,ratio] using a

/-- Changing representatives by arbitrary nonzero diagonal factors
preserves the full reciprocal system. -/
theorem regauge (R : Reciprocal K (1/5)) (z : Label → K) (hn : ∀ i, z i ≠ 0) :
    ∃ B : Reciprocal K (1/5), ∀ i j, B.gram i j = z i * R.gram i j / z j := by
  let v := fun i r => z i * R.v i r
  let a := fun i r => R.u i r / z i
  have H (i j) : v i ⬝ᵥ a j = z i * R.gram i j / z j := by
    simp only [v,a,Reciprocal.gram,dotProduct,Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have diag (i) : v i ⬝ᵥ a i = 1 := by rw [H,Reciprocal.gram,R.unit,mul_one,div_self (hn i)]
  have opp (i j) (hij : i ≠ j) : (v i ⬝ᵥ a j)*(v j ⬝ᵥ a i) = 1/5 := by
    have e : R.gram i j * R.gram j i = 1/5 := R.angle _ _ hij
    have hi := hn i
    have hj := hn j
    rw [H,H]
    refine Eq.trans ?_ e
    field_simp
  exact ⟨⟨a,v,diag,opp,R.ne⟩,H⟩

theorem no_adjacent_gauge (R : Reciprocal K (1/5)) (u : Idx ↪ Label)
    (he : ∀ r, e r^2+e r+1 = 0) (hk : ∀ r, 15*k r*(1-k r)=4) (hh : h ≠ 0)
    (z : Label → K) (hn : ∀ i, z i ≠ 0)
    (red : ∀ i j, Reduces V (z (u i) * R.gram (u i) (u j) / z (u j)) (pair e k h i j)) :
    False := by
  obtain ⟨B,hb⟩ := regauge R z hn
  exact no_adjacent (R := B) (u := u) he hk hh (by simpa only [hb] using red)

end Sic4.FourierTail
