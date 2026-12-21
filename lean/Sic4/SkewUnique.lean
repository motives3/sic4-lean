import Sic4.SkewChart

/-! No two distinct skew quartets share three labels. -/
noncomputable section
namespace Sic4.SIC
open Matrix Finset

private theorem skew_overlap (G : Matrix Label Label ℂ) (a b c x y : Label)
    (diag : ∀ i, G i i = 1) (row : ∀ i, G a i = 1) (ba : G b a = 1/5)
    (ca : G c a = 1/5) (xa : G x a = 1/5) (ya : G y a = 1/5)
    (pp : G b c ^ 2 = -1/5) (cb : G c b = -G b c)
    (bx : G b x = -G b c) (cx : G c x = G b c) (xb : G x b = G b c) (xc : G x c = -G b c)
    (by' : G b y = -G b c) (cy : G c y = G b c) (yb : G y b = G b c) (yc : G y c = -G b c)
    (ht : G x y * G y x = 1/5) (rk : G.rank ≤ 4)
    (det : (G.submatrix ![a,b,c,x] ![a,b,c,x]).det = 4/25) :
    3 * (G x y + G y x) = 2 := by
  let L : Fin 4 → Label := ![a,b,c,x]
  let α := (5 * G x y - 3)/2
  let v : Fin 4 → ℂ := ![1-α,-(1-α) * G b c,(1-α) * G b c,α]
  have hu : IsUnit (G.submatrix L L) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by
      rw [show (G.submatrix L L).det = 4/25 from det]
      norm_num))
  have lift : (G.submatrix L L) *ᵥ v = fun i => G (L i) y := by
    funext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,L,v,
      row,diag,ba,ca,xa,cb,bx,cx,xb,xc,by',cy]
    · ring
    · linear_combination (1-α) * pp
    · linear_combination (1-α) * pp
    · unfold α
      linear_combination (5 * G x y - 5) * pp
  obtain ⟨f,h⟩ := FourierPivot.column_lift G L L
    (by rw [rank_of_isUnit _ hu, Fintype.card_fin];exact rk) y
  have fv : f = v := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hu)
    rw [lift]
    exact funext fun i => h (L i)
  have last := h y
  rw [fv] at last
  simp [dotProduct,L,v,Fin.sum_univ_four,diag,ya,yb,yc,α] at last
  linear_combination -2 * last + 5 * ht + 2 * (5 * G x y - 5) * pp

/-- The three faces at a single vertex of a skew quartet
already specify the only possible fourth label. -/
theorem skew_unique_extension (S : SIC) {a b c x y : Label}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ax : a ≠ x) (bx : b ≠ x) (cx : c ≠ x)
    (ay : a ≠ y) (by' : b ≠ y) (cy : c ≠ y)
    (t : (S.triple a b c).re = 0)
    (u : (S.triple a b x).re = 0) (v : (S.triple a c x).re = 0)
    (s : (S.triple a b y).re = 0) (r : (S.triple a c y).re = 0) : x = y := by
  obtain ⟨pp,cb,bx',cx',xb,xc,det⟩ := S.skew_chart ab ac ax bc bx cx t u v
  obtain ⟨_,_,byc,cy',yb,yc,_⟩ := S.skew_chart ab ac ay bc by' cy t s r
  obtain ⟨rk,diag,pair,row⟩ := S.chartGram_mem a
  have back (j : Label) (hj : a ≠ j) : S.chartGram a j a = 1/5 := by
    simpa only [row,one_mul] using pair a j hj
  by_contra xy
  apply S.chart_avoids_two_thirds a x y
  exact skew_overlap _ a b c x y diag row (back b ab) (back c ac) (back x ax) (back y ay)
    pp cb bx' cx' xb xc byc cy' yb yc (pair x y xy) rk det

/-- Distinct skew quartets share at most two labels. -/
theorem SkewSet.inter_le_two {S : SIC} {A B : Finset Label}
    (ha : S.SkewSet A) (hb : S.SkewSet B) (ma : A.card = 4) (mb : B.card = 4)
    (ne : A ≠ B) : (A ∩ B).card ≤ 2 := by
  have n : ¬ A ⊆ B := fun h => ne (eq_of_subset_of_card_le h (le_of_eq (mb.trans ma.symm)))
  have m : ¬ B ⊆ A := fun h => ne (eq_of_subset_of_card_le h (le_of_eq (ma.trans mb.symm))).symm
  obtain ⟨x,xa,xb⟩ := not_subset.mp n
  obtain ⟨y,yb,ya⟩ := not_subset.mp m
  by_contra! h
  obtain ⟨t,sub,size⟩ := exists_subset_card_eq (show 3 ≤ (A ∩ B).card by omega)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp size
  obtain ⟨aa,aa'⟩ := mem_inter.mp (sub (show a ∈ ({a,b,c} : Finset Label) by simp))
  obtain ⟨ba,ba'⟩ := mem_inter.mp (sub (show b ∈ ({a,b,c} : Finset Label) by simp))
  obtain ⟨ca,ca'⟩ := mem_inter.mp (sub (show c ∈ ({a,b,c} : Finset Label) by simp))
  have nx {i : Label} (hi : i ∈ B) : i ≠ x := fun e => xb (e ▸ hi)
  have ny {i : Label} (hi : i ∈ A) : i ≠ y := fun e => ya (e ▸ hi)
  apply nx yb
  exact (S.skew_unique_extension ab ac bc
    (nx aa') (nx ba') (nx ca') (ny aa) (ny ba) (ny ca)
    (ha _ aa _ ba _ ca ab ac bc) (ha _ aa _ ba _ xa ab (nx aa') (nx ba'))
    (ha _ aa _ ca _ xa ac (nx aa') (nx ca')) (hb _ aa' _ ba' _ yb ab (ny aa) (ny ba))
    (hb _ aa' _ ca' _ yb ac (ny aa) (ny ca))).symm

end Sic4.SIC
