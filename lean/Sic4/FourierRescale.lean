import Sic4.FourierPivot
import Sic4.FourierExterior

/-!
Independent normalizations of an external column and row at a valuation.
The selected block must saturate rank four. No assumption on the residue
characteristic is needed, since the argument never divides there by five.
-/

namespace Sic4.FourierPivot
open FourierTail IsLocalRing Finset Matrix
open scoped Matrix

variable {L ι : Type} [Field L]

/-- Divide a list by an entry of greatest valuation magnitude, leaving at
least one unit. No uniformizer or discrete valuation is required. -/
theorem normalize [Fintype ι] [Nonempty ι] (V : ValuationSubring L)
    (f : ι → L) (hf : ∀ i, f i ≠ 0) :
    ∃ (t : L) (x : ι → ResidueField V),
      t ≠ 0 ∧ x ≠ 0 ∧ ∀ i, Reduces V (f i * t) (x i) := by
  obtain ⟨m, _, hm⟩ := exists_max_image univ (fun i => V.valuation (f i)) univ_nonempty
  have bounded (i) : f i * (f m)⁻¹ ∈ V := by
    obtain ⟨c, hc⟩ := (V.valuation_le_iff _ _).mp (hm i (mem_univ _))
    rw [← hc, mul_assoc, mul_inv_cancel₀ (hf m), mul_one]
    exact c.property
  choose x hx using fun i => red_of_mem (bounded i)
  refine ⟨(f m)⁻¹, x, inv_ne_zero (hf m), ?_, hx⟩
  have h₁ : x m = 1 := by
    apply (hx m).unique
    rw [mul_inv_cancel₀ (hf m)]
    exact ⟨1, rfl, map_one _⟩
  intro hz
  exact one_ne_zero (h₁.symm.trans (congrFun hz m))

/-- The selected scalings give the specified reductions at every entry. -/
theorem scaled_reduces (V : ValuationSubring L) (R : Reciprocal L (1/5))
    (u : ι → Label) (s t : ι → L)
    (bounded : ∀ i j, s i * R.gram (u i) (u j) * t j ∈ V) (i j : ι) :
    Reduces V (s i * R.gram (u i) (u j) * t j) (scaledResidue V R u s t bounded i j) :=
  ⟨⟨_, bounded i j⟩, rfl, rfl⟩

variable [Fintype ι]

theorem reduced_rank_le (R : Reciprocal L (1/5)) (V : ValuationSubring L) (u : ι → Label)
    (K : Matrix ι ι (ResidueField V))
    (red : ∀ i j, Reduces V (R.gram (u i) (u j)) (K i j)) : K.rank ≤ 4 := by
  have bounded (i j) : 1 * R.gram (u i) (u j) * 1 ∈ V := by
    simpa only [one_mul, mul_one] using (red i j).mem
  have he : K = scaledResidue V R u (fun _ => 1) (fun _ => 1) bounded := by
    ext i j
    have e := scaled_reduces V R u (fun _ => 1) (fun _ => 1) bounded i j
    rw [one_mul, mul_one] at e
    exact (red i j).unique e
  rw [he]
  exact scaledResidueRank V R u (fun _ => 1) (fun _ => 1) bounded

/-- Adjoin a scaled row and column with prescribed reductions. The corner
value is then recovered inside the residue field. -/
theorem adjoin (R : Reciprocal L (1/5)) (V : ValuationSubring L) (u : ι → Label)
    (q : Label) (K : Matrix ι ι (ResidueField V)) (hr : 4 ≤ K.rank)
    (red : ∀ i j, Reduces V (R.gram (u i) (u j)) (K i j))
    (s t : L) (x y : ι → ResidueField V) (z : ResidueField V)
    (hx : ∀ i, Reduces V (R.gram (u i) q * t) (x i))
    (hy : ∀ i, Reduces V (s * R.gram q (u i)) (y i))
    (hz : Reduces V (s * t) z) :
    ∃ a b : ι → ResidueField V, K *ᵥ a = x ∧ b ᵥ* K = y ∧ y ⬝ᵥ a = z := by
  let l : Option ι → Label := fun i => i.elim q u
  let r : Option ι → L := fun i => i.elim s (fun _ => 1)
  let c : Option ι → L := fun i => i.elim t (fun _ => 1)
  let D : Matrix (Option ι) (Option ι) (ResidueField V) := Matrix.of fun i j =>
    i.elim (j.elim z y) (fun a => j.elim (x a) (K a))
  have block (i j : Option ι) : Reduces V (r i * R.gram (l i) (l j) * c j) (D i j) := by
    cases i with
    | none =>
      cases j with
      | none =>
        change Reduces V (s * R.gram q q * t) z
        rw [Reciprocal.gram, R.unit, mul_one]
        exact hz
      | some j =>
        change Reduces V (s * R.gram q (u j) * 1) (y j)
        rw [mul_one]
        exact hy j
    | some i =>
      cases j with
      | none =>
        change Reduces V (1 * R.gram (u i) q * t) (x i)
        rw [one_mul]
        exact hx i
      | some j =>
        change Reduces V (1 * R.gram (u i) (u j) * 1) (K i j)
        rw [one_mul, mul_one]
        exact red i j
  have bounded := fun i j => (block i j).mem
  have hD : scaledResidue V R l r c bounded = D := by
    ext i j
    exact (scaled_reduces V R l r c bounded i j).unique (block i j)
  have he : (scaledResidue V R l r c bounded).submatrix some some = K := by
    rw [hD]
    ext i j
    rfl
  have rank := le_antisymm (reduced_rank_le R V u K red) hr
  have hp := scaledResiduePivot V R l r c bounded K rank he
  dsimp only at hp
  rw [hD] at hp
  exact hp


omit [Fintype ι] in
/-- Reciprocity makes all scaled products equal. The rescaled diagonal is
integral as well, even if neither individual scale belongs to the ring. -/
theorem scaled_products [Nonempty ι] (R : Reciprocal L (1/5)) (V : ValuationSubring L)
    (u : ι → Label) (q : Label) (hq : ∀ i, u i ≠ q)
    (s t : L) (x y : ι → ResidueField V)
    (hx : ∀ i, Reduces V (R.gram (u i) q * t) (x i))
    (hy : ∀ i, Reduces V (s * R.gram q (u i)) (y i)) :
    ∃ w : ResidueField V, (∀ i, x i * y i = w) ∧ Reduces V (s * t) (5 * w) := by
  have prod (i : ι) : Reduces V (1/5 * (s*t)) (x i * y i) := by
    have e : R.gram (u i) q * R.gram q (u i) = 1/5 := R.angle _ _ (hq i)
    rw [← e, show R.gram (u i) q * R.gram q (u i) * (s*t) =
      R.gram (u i) q * t * (s * R.gram q (u i)) by ring]
    exact (hx i).mul (hy i)
  let m := Classical.arbitrary ι
  refine ⟨x m * y m, fun i => (prod i).unique (prod m), ?_⟩
  have five : Reduces V 5 5 := by simpa using reduces_nat V 5
  have e := five.mul (prod m)
  rwa [← mul_assoc, R.forced_angle, one_mul] at e

/-- For an external label at a rank-four pivot, choose separate row and
column scales giving nonzero residue vectors. Their coordinatewise product
is constant, and the recovered corner is five times that constant. -/
theorem rescale [Nonempty ι] (R : Reciprocal L (1/5)) (V : ValuationSubring L)
    (u : ι → Label) (q : Label) (hq : ∀ i, u i ≠ q)
    (K : Matrix ι ι (ResidueField V)) (hr : 4 ≤ K.rank)
    (red : ∀ i j, Reduces V (R.gram (u i) (u j)) (K i j)) :
    ∃ (s t : L) (x y a b : ι → ResidueField V) (w : ResidueField V),
      s ≠ 0 ∧ t ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, Reduces V (R.gram (u i) q * t) (x i)) ∧
      (∀ i, Reduces V (s * R.gram q (u i)) (y i)) ∧
      K *ᵥ a = x ∧ b ᵥ* K = y ∧ (∀ i, x i * y i = w) ∧ y ⬝ᵥ a = 5 * w := by
  obtain ⟨t,x,ht,nx,hx⟩ := normalize V (fun i => R.gram (u i) q) (fun i => R.gram_ne _ _)
  obtain ⟨s,y,hs,ny,hy'⟩ := normalize V (fun i => R.gram q (u i)) (fun i => R.gram_ne _ _)
  have hy (i) : Reduces V (s * R.gram q (u i)) (y i) := by
    rw [mul_comm]
    exact hy' i
  obtain ⟨w,prod,corner⟩ := scaled_products R V u q hq s t x y hx hy
  obtain ⟨a,b,ha,hb,hc⟩ := adjoin R V u q K hr red s t x y (5*w) hx hy corner
  exact ⟨s,t,x,y,a,b,w,hs,ht,nx,ny,hx,hy,ha,hb,prod,hc⟩

end Sic4.FourierPivot
