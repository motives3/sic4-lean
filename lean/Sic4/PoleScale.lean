import Sic4.PoleMaximum
import Sic4.PoleReduction

/-! Relating ordered weights to an actual diagonal gauge and a residue matrix. -/
noncomputable section
namespace Sic4.PoleScale
open PoleReduction PoleCycles
variable {K : Type} [Field K] (V : ValuationSubring K)
abbrev LogGroup := Additive V.ValueGroupˣ

open Classical in
def weight (x : K) : LogGroup V :=
  if h : x ≠ 0 then Additive.ofMul (Units.mk0 (V.valuation x)
    (V.valuation.ne_zero_iff.mpr h)) else 0

theorem weight_val {x : K} (hx : x ≠ 0) : (weight V x).toMul.val = V.valuation x := by
  rw [weight,dif_pos hx]
  rfl

theorem weight_add {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    weight V (x*y) = weight V x + weight V y := by
  apply Additive.toMul.injective
  apply Units.ext
  change _ = (weight V x).toMul.val * (weight V y).toMul.val
  rw [weight_val _ (mul_ne_zero hx hy), weight_val _ hx, weight_val _ hy,map_mul]

theorem weight_zero {x : K} (hx : x ≠ 0) : weight V x = 0 ↔ V.valuation x = 1 := by
  rw [← weight_val _ hx]
  exact ⟨fun h => by rw [h]; rfl,fun h => Additive.toMul.injective (Units.ext h)⟩

theorem weight_le {x : K} (hx : x ≠ 0) : weight V x ≤ 0 ↔ x ∈ V := by
  rw [← V.valuation_le_one_iff, ← weight_val _ hx]
  rfl

theorem weight_sub {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    weight V (x/y) = weight V x - weight V y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← weight_add _ (div_ne_zero hx hy) hy, div_mul_cancel₀ _ hy]

theorem weight_smul (n : ℕ) {x : K} (hx : x ≠ 0) :
    weight V (x^n) = n • weight V x := by
  induction n with
  | zero => rw [pow_zero, zero_smul, weight_zero _ one_ne_zero,map_one]
  | succ n ih => rw [pow_succ, weight_add _ (pow_ne_zero _ hx) hx, ih,succ_nsmul]

theorem weight_surj (t : LogGroup V) : ∃ x : K, x ≠ 0 ∧ weight V x = t := by
  obtain ⟨x,hx⟩ := V.valuation_surjective t.toMul.val
  have hn := V.valuation.ne_zero_iff.mp (hx.symm ▸ t.toMul.ne_zero : V.valuation x ≠ 0)
  refine ⟨x, hn, Additive.toMul.injective (Units.ext ?_)⟩
  rw [weight_val _ hn,hx]

def HasRoots (K : Type) [Field K] : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : K, ∃ y : K, y^n = x

theorem divisible (roots : HasRoots K) (n : ℕ) (hn : 0 < n) (t : LogGroup V) :
    ∃ u : LogGroup V, n • u = t := by
  obtain ⟨x,hx,rfl⟩ := weight_surj V t
  obtain ⟨y,rfl⟩ := roots n hn x
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (zero_pow hn.ne')
  exact ⟨weight V y,(weight_smul V n hy).symm⟩

theorem gram_skew (c : Ground V) (R : Reciprocal K (1/5)) (i j : Label) :
    weight V (R.gram j i) = -weight V (R.gram i j) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← weight_add _ (R.gram_ne _ _) (R.gram_ne _ _)]
  rw [weight_zero _ (mul_ne_zero (R.gram_ne _ _) (R.gram_ne _ _))]
  by_cases e : j = i
  · rw [e,Reciprocal.gram,R.unit,one_mul,map_one]
  have h : R.gram j i * R.gram i j = 1/5 := R.angle _ _ e
  have nz : IsLocalRing.residue V (5:V) ≠ 0 := by
    rw [map_ofNat]
    exact c.five.out
  have v := (V.valuation_eq_one_iff (5 : V)).mp
    ((IsLocalRing.residue_ne_zero_iff_isUnit (5:V)).mp nz)
  have he : V.valuation (5 : K) = 1 := by
    rw [← map_ofNat V.toSubring.subtype 5]
    exact v
  rw [h, one_div, map_inv₀, he, inv_one]

theorem triangle_weight {a : Label} (c : Ground V) (R : Reciprocal K (1/5))
    (ha : ∀ k, R.gram a k = 1) {b d : Label} (he : R.gram b d ∉ V) :
    weight V (R.gram a b) + weight V (R.gram b d) + weight V (R.gram d a) ≠ 0 := by
  rw [gram_skew V c R a d,ha b,ha d,(weight_zero _ one_ne_zero).mpr (map_one _),
      neg_zero,add_zero,zero_add]
  exact fun e => he ((weight_le V (R.gram_ne _ _)).mp e.le)


/-- Realize the potential by actual field elements. Tight edges are exactly
the nonzero entries of the reduced matrix. -/
theorem realize (R : Reciprocal K (1/5)) (roots : HasRoots K)
    (ρ : LogGroup V) (pos : 0 < ρ) (p : Label → LogGroup V)
    (le : ∀ i j, p i + Fintype.card Label • (weight V (R.gram i j) - ρ) ≤ p j) :
    ∃ A : Gauge R V, (A.scale : K) ≠ 0 ∧ weight V (A.scale : K) = -ρ ∧
      IsLocalRing.residue V A.scale = 0 ∧ ∀ i j, A.leading i j ≠ 0 ↔
        p i + Fintype.card Label • (weight V (R.gram i j) - ρ) = p j := by
  let n := Fintype.card Label
  have hn : n ≠ 0 := Fintype.card_pos.ne'
  obtain ⟨s,hs,ws⟩ := weight_surj V (-ρ)
  have st : weight V s < 0 := ws.trans_lt (neg_neg_of_pos pos)
  let t : V := ⟨s,(weight_le _ hs).mp st.le⟩
  have ht : IsLocalRing.residue V t = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff]
    change V.valuation s < 1
    rw [← weight_val _ hs]
    exact st
  choose q hq using fun i => divisible V roots n Fintype.card_pos (p i)
  choose z hz wz using fun i => weight_surj V (q i)
  let m := fun i j => s * (z i / z j) * R.gram i j
  have nz (i j) : m i j ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs (div_ne_zero (hz i) (hz j))) (R.gram_ne i j)
  have hm (i j) : n • weight V (m i j) =
      p i + n • (weight V (R.gram i j) - ρ) - p j := by
    dsimp only [m]
    rw [weight_add _ (mul_ne_zero hs (div_ne_zero (hz i) (hz j))) (R.gram_ne _ _),
      weight_add _ hs (div_ne_zero (hz i) (hz j)),weight_sub _ (hz i) (hz j),
      ws,wz,wz,smul_add,smul_add,nsmul_sub,hq,hq,nsmul_sub,smul_neg]
    abel
  have small (i j) : m i j ∈ V := by
    rw [← weight_le _ (nz i j), ← nsmul_le_nsmul_iff_right hn, hm, smul_zero, sub_nonpos]
    exact le i j
  let A : Gauge R V := ⟨t,z,hz,small⟩
  refine ⟨A,hs,ws,ht,fun i j => ?_⟩
  change IsLocalRing.residue V (A.entry i j) ≠ 0 ↔ _
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, V.valuation_eq_one_iff]
  change V.valuation (m i j) = 1 ↔ p i + n • (weight V (R.gram i j) - ρ) = p j
  rw [← weight_zero _ (nz i j)]
  conv_rhs => rw [← sub_eq_zero, ← hm]
  exact ⟨fun h => by rw [h,smul_zero], fun h => by
    apply le_antisymm <;> rw [← nsmul_le_nsmul_iff_right hn,h,smul_zero]⟩

/-- Starting from an actual nonintegral normalized Gram, obtain a
strict critical matrix with a short directed cycle. -/
theorem critical_matrix (c : Ground V) (roots : HasRoots K)
    (R : Reciprocal K (1/5)) {a b d : Label} (ha : ∀ k, R.gram a k = 1)
    (he : R.gram b d ∉ V) :
    ∃ (A : Gauge R V) (ρ : LogGroup V), (A.scale : K) ≠ 0 ∧
      weight V (A.scale : K) = -ρ ∧ IsLocalRing.residue V A.scale = 0 ∧ 0 < ρ ∧
      Bounded (fun i j => weight V (R.gram i j) - ρ) ∧
      (∀ i j, A.leading i j ≠ 0 ↔ Critical (fun x y => weight V (R.gram x y) - ρ) i j) ∧
      (∀ i, (∃ j, A.leading i j ≠ 0) ↔ ∃ k, A.leading k i ≠ 0) ∧
      (Triangle A.leading ∨ (¬ Triangle A.leading ∧ Quadrangle A.leading)) := by
  let v := fun i j => weight V (R.gram i j)
  obtain ⟨ρ,h,att⟩ := divisibleMaximum (divisible V roots) v
  obtain ⟨pos,p,le,tight,shape⟩ := triangleToLeading (𝕜 := IsLocalRing.ResidueField V)
    (v := v) (gram_skew V c R) (triangle_weight V c R ha he) h att
  obtain ⟨A,hn,hw,hz,sp⟩ := realize V R roots ρ pos p le
  exact ⟨A,ρ,hn,hw,hz,pos,h,fun i j => (sp i j).trans (tight i j),
    (shape A.leading A.leading_rank_le sp).2⟩

end Sic4.PoleScale
