import Sic4.FourierObstruction

/-! Removing three marked labels from the polarized Gram identity. -/
noncomputable section
namespace Sic4.FourierTail
open IsLocalRing Finset
variable {K : Type} [Field K] {V : ValuationSubring K}

theorem Reduces.add {x y : K} {u v : ResidueField V}
    (h : Reduces V x u) (g : Reduces V y v) : Reduces V (x+y) (u+v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  exact ⟨a+b,rfl,map_add _ _ _⟩

theorem Reduces.sub {x y : K} {u v : ResidueField V}
    (h : Reduces V x u) (g : Reduces V y v) : Reduces V (x-y) (u-v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := g
  exact ⟨a-b,rfl,map_sub _ _ _⟩

theorem reduces_nat (V : ValuationSubring K) (n : ℕ) :
    Reduces V (n : K) (n : ResidueField V) :=
  ⟨n,map_natCast V.toSubring.subtype n,map_natCast _ _⟩

theorem reduces_finset {ι : Type} {s : Finset ι} {f : ι → K} {u : ι → ResidueField V}
    (h : ∀ i ∈ s, Reduces V (f i) (u i)) :
    Reduces V (∑ i ∈ s, f i) (∑ i ∈ s, u i) := by
  rw [← sum_attach,← sum_attach s u]
  exact reduces_sum (fun i : s => h i i.property)

theorem reduces_constant {ι : Type} {s : Finset ι} {f : ι → K} {u : ResidueField V}
    (h : ∀ i ∈ s, Reduces V (f i) u) :
    Reduces V (∑ i ∈ s, f i) (s.card * u) := by
  simpa only [sum_const,nsmul_eq_mul] using reduces_finset (u := fun _ => u) h

def outside (p : Fin 3 ↪ Label) : Finset Label := univ \ univ.map p

theorem outside_card (p : Fin 3 ↪ Label) : (outside p).card = 13 := by
  rw [outside,card_sdiff_of_subset (subset_univ _),card_map,card_univ,card_univ]
  decide

theorem outside_ne {p : Fin 3 ↪ Label} {x : Label} (hx : x ∈ outside p) (j : Fin 3) :
    p j ≠ x := fun e => (mem_sdiff.mp hx).2 (mem_map.mpr ⟨j,mem_univ _,e⟩)

def ratio (R : Reciprocal K (1/5)) (p : Fin 3 ↪ Label) (i j : Fin 3) (x : Label) : K :=
  R.gram (p i) x / R.gram (p j) x

theorem ratio_product (R : Reciprocal K (1/5)) (p : Fin 3 ↪ Label) (x : Label) :
    ratio R p 0 1 x * ratio R p 1 2 x * ratio R p 2 0 x = 1 := by
  simp only [ratio]
  rw [div_mul_div_cancel₀ (R.gram_ne _ _),div_mul_div_cancel₀ (R.gram_ne _ _),
    div_self (R.gram_ne _ _)]

private theorem ratio_eq (R : Reciprocal K (1/5)) (p : Fin 3 ↪ Label)
    (i j : Fin 3) {x : Label} (hx : x ∈ outside p) :
    ratio R p i j x = 5 * (R.gram (p i) x * R.gram x (p j)) := by
  have eq : R.gram x (p j) * R.gram (p j) x = 1/5 := R.angle _ _ (outside_ne hx j).symm
  rw [ratio,div_eq_iff (R.gram_ne _ _),mul_assoc,mul_assoc,eq]
  rw [← mul_assoc,mul_right_comm,R.forced_angle,one_mul]

/-- Every exterior product of two column ratios is obtained by
subtracting the three internal labels before passing to the residue. -/
theorem exterior_moment (R : Reciprocal K (1/5)) (p : Fin 3 ↪ Label)
    (i j l h : Fin 3) :
    (∑ x ∈ outside p, ratio R p i j x * ratio R p l h x) =
    20 * (R.gram (p i) (p j) * R.gram (p l) (p h) +
      R.gram (p i) (p h) * R.gram (p l) (p j)) -
    25 * (∑ x : Fin 3, R.gram (p i) (p x) * R.gram (p x) (p j) *
      (R.gram (p l) (p x) * R.gram (p x) (p h))) := by
  let f := fun x => R.gram (p i) x * R.gram x (p j) * (R.gram (p l) x * R.gram x (p h))
  have eq : (∑ x ∈ outside p, ratio R p i j x * ratio R p l h x) =
      25 * ∑ x ∈ outside p, f x := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [ratio_eq R p i j hx,ratio_eq R p l h hx]
    dsimp only [f]
    ring
  have total : (∑ x ∈ outside p, f x) + (∑ x : Fin 3, f (p x)) = ∑ x, f x := by
    rw [outside,← sum_map, sum_sdiff (subset_univ _)]
  rw [eq,eq_sub_iff_add_eq,← mul_add]
  change 25 * ((∑ x ∈ outside p, f x) + ∑ x : Fin 3, f (p x)) = _
  rw [total]
  dsimp only [f]
  linear_combination 5 * PoleReduction.polarized_gram R (p i) (p j) (p l) (p h)

/-- The universal exterior moment, with arbitrary bounded internal block. -/
theorem reduce_exterior {R : Reciprocal K (1/5)} {p : Fin 3 ↪ Label}
    {H : Fin 3 → Fin 3 → ResidueField V}
    (b : ∀ i j, Reduces V (R.gram (p i) (p j)) (H i j)) (i j l h : Fin 3) :
    Reduces V (∑ x ∈ outside p, ratio R p i j x * ratio R p l h x)
      (20 * (H i j * H l h + H i h * H l j) -
        25 * (∑ x : Fin 3, H i x * H x j * (H l x * H x h))) := by
  rw [exterior_moment]
  have t : Reduces V 20 20 := by simpa using reduces_nat V 20
  have u : Reduces V 25 25 := by simpa using reduces_nat V 25
  exact (t.mul (((b i j).mul (b l h)).add ((b i h).mul (b l j)))).sub
    (u.mul (reduces_sum (fun x => ((b i x).mul (b x j)).mul ((b l x).mul (b x h)))))

end Sic4.FourierTail
