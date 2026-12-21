import Sic4.ReciprocalRank
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Reduction of a bounded diagonal gauge. The gauge and its scale are
inputs. No discreteness condition is imposed on the valuation. -/

noncomputable section
namespace Sic4.PoleReduction

open Matrix

variable {K : Type*} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}

/-- In the polarized identity the two paths may have arbitrary endpoints,
including repeated ones. -/
theorem polarized_gram (R : Reciprocal K (1/5)) (a b c d : Label) :
    5 * (∑ i, (R.gram a i * R.gram i b) * (R.gram c i * R.gram i d)) =
      4 * (R.gram a d * R.gram c b) + 4 * R.gram a b * R.gram c d := by
  let E (x y : Label) := vecMulVec (R.u y) (R.v x)
  have tr (x y : Label) : (E x y).trace = R.gram x y := by
    dsimp only [E]
    rw [trace_vecMulVec, dotProduct_comm]
    rfl
  have pair (x y z w : Label) :
      (E x y * E z w).trace = R.gram x w * R.gram z y := by
    dsimp only [E]
    rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (R.u y)]
    rfl
  have h := R.second_moment R.forced_angle (E a b) (E c d)
  have he (i : Label) : R.P i = E i i := rfl
  simpa only [he, pair, tr] using h

/-- The scale belongs to the valuation ring and the vertex multipliers
need only be nonzero in its fraction field. -/
structure Gauge (R : Reciprocal K (1/5)) (V : ValuationSubring K) where
  scale : V
  weight : Label → K
  nz : ∀ i, weight i ≠ 0
  bounded : ∀ i j, (scale : K) * (weight i / weight j) * R.gram i j ∈ V

namespace Gauge
variable (A : Gauge R V)

def entry (i j : Label) : V := ⟨_, A.bounded i j⟩

/-- The leading matrix is the residue of the scaled, regauged Gram. -/
def leading : Matrix Label Label (IsLocalRing.ResidueField V) :=
  Matrix.of fun i j => IsLocalRing.residue V (A.entry i j)

private def incl (V : ValuationSubring K) : V →+* K := V.toSubring.subtype

private theorem value (i j : Label) :
    incl V (A.entry i j) =
      (A.scale : K) * (A.weight i / A.weight j) * R.gram i j := rfl

private theorem path (a i b : Label) :
    incl V (A.entry a i) * incl V (A.entry i b) =
      (A.scale : K)^2 * (A.weight a / A.weight b) * (R.gram a i * R.gram i b) := by
  rw [A.value, A.value]
  have hi := A.nz i
  have hb := A.nz b
  field_simp

theorem scaled_square (a b : Label) :
    ∑ i, A.entry a i * A.entry i b = 4 * A.scale * A.entry a b := by
  apply (show Function.Injective (incl V) from fun _ _ h => Subtype.ext h)
  simp only [map_sum, map_mul, map_ofNat, A.path, ← Finset.mul_sum,
    R.gram_square R.forced_angle]
  rw [A.value]
  change _ = 4 * (A.scale : K) * _
  ring

theorem scaled_opposite (a b : Label) (hab : a ≠ b) :
    5 * (A.entry a b * A.entry b a) = A.scale ^ 2 := by
  apply (show Function.Injective (incl V) from fun _ _ h => Subtype.ext h)
  rw [map_mul, map_mul, map_ofNat, map_pow, A.path, div_self (A.nz a), mul_one]
  have e : R.gram a b * R.gram b a = 1/5 := R.angle a b hab
  rw [e, mul_left_comm, R.forced_angle, mul_one]
  rfl

theorem scaled_polarized (a b c d : Label) :
    5 * (∑ i, (A.entry a i * A.entry i b) * (A.entry c i * A.entry i d)) =
      4 * A.scale^2 * (A.entry a d * A.entry c b + A.entry a b * A.entry c d) := by
  have pair (x y z w : Label) :
      incl V (A.entry x y) * incl V (A.entry z w) =
        (A.scale : K)^2 * (A.weight x / A.weight y * (A.weight z / A.weight w)) *
          (R.gram x y * R.gram z w) := by
    rw [A.value, A.value]
    ring
  have ratio : A.weight a / A.weight d * (A.weight c / A.weight b) =
      A.weight a / A.weight b * (A.weight c / A.weight d) := by
    rw [div_mul_div_comm, div_mul_div_comm, mul_comm (A.weight d)]
  have term (i : Label) :
      incl V (A.entry a i) * incl V (A.entry i b) *
        (incl V (A.entry c i) * incl V (A.entry i d)) =
      ((A.scale : K)^4 * (A.weight a / A.weight b * (A.weight c / A.weight d))) *
        ((R.gram a i * R.gram i b) * (R.gram c i * R.gram i d)) := by
    rw [A.path, A.path]
    ring
  apply (show Function.Injective (incl V) from fun _ _ h => Subtype.ext h)
  simp only [map_sum, map_mul, map_ofNat, map_add, map_pow, term, ← Finset.mul_sum]
  rw [mul_left_comm, polarized_gram, pair, pair, ratio]
  change _ = 4 * (A.scale : K)^2 * _
  ring

/-- The rational constants supply the characteristic-zero instance for
the residue-field component bound. -/
theorem residue_charZero (constants : ℚ →+* V) :
    CharZero (IsLocalRing.ResidueField V) := by
  let c := (IsLocalRing.residue V).comp constants
  constructor
  intro m n e
  apply (Nat.cast_injective (R := ℚ))
  apply c.injective
  rw [map_natCast, map_natCast]
  exact e

end Gauge

/-- Two residue characteristics for which we have local triple obstructions.
The fraction field need not have the same characteristic as the residue. -/
structure Ground (V : ValuationSubring K) : Type _ where
  cases : CharZero (IsLocalRing.ResidueField V) ∨ CharP (IsLocalRing.ResidueField V) 3

instance : Coe (ℚ →+* V) (Ground V) where
  coe c := ⟨.inl (Gauge.residue_charZero c)⟩

theorem Ground.two (c : Ground V) : NeZero (2 : IsLocalRing.ResidueField V) := by
  rcases c.cases with h|h
  · exact ⟨by norm_num⟩
  have hc : (3 : IsLocalRing.ResidueField V) = 0 := by
    simpa using CharP.cast_eq_zero (IsLocalRing.ResidueField V) 3
  exact ⟨fun e => one_ne_zero (show (1 : IsLocalRing.ResidueField V) = 0 by
    linear_combination hc - e)⟩

theorem Ground.five (c : Ground V) : NeZero (5 : IsLocalRing.ResidueField V) := by
  rcases c.cases with h|h
  · exact ⟨by norm_num⟩
  have hc : (3 : IsLocalRing.ResidueField V) = 0 := by
    simpa using CharP.cast_eq_zero (IsLocalRing.ResidueField V) 3
  exact ⟨fun e => one_ne_zero (show (1 : IsLocalRing.ResidueField V) = 0 by
    linear_combination 2*hc - e)⟩

namespace Gauge
variable (A : Gauge R V)

/-- The exact hypotheses on the two moments used in
`Sic4.PoleMoments.dyad_moments`. They already hold before passing to
the active labels. -/
theorem reduced_moments (constants : Ground V) (ht : IsLocalRing.residue V A.scale = 0) :
    A.leading * A.leading = 0 ∧
      ∀ a b c d, ∑ i, (A.leading a i * A.leading i b) *
        (A.leading c i * A.leading i d) = 0 := by
  constructor
  · ext a b
    have h := congrArg (IsLocalRing.residue V) (A.scaled_square a b)
    simpa only [leading, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, map_sum,
      map_mul, ht, mul_zero, zero_mul] using h
  · intro a b c d
    have h := congrArg (IsLocalRing.residue V) (A.scaled_polarized a b c d)
    simp only [map_mul, map_sum, map_ofNat, map_pow, ht, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left constants.five.out

/-- The support is oriented. The assertion includes the diagonal. -/
theorem oriented (constants : Ground V) (ht : IsLocalRing.residue V A.scale = 0)
    {i j : Label} (hi : A.leading i j ≠ 0) : A.leading j i = 0 := by
  by_cases e : i = j
  · subst j
    have hd : A.entry i i = A.scale := by
      apply (show Function.Injective (incl V) from fun _ _ h => Subtype.ext h)
      rw [A.value, div_self (A.nz i), mul_one, Reciprocal.gram, R.unit, mul_one]
      rfl
    exact (congrArg (IsLocalRing.residue V) hd).trans ht
  have h := congrArg (IsLocalRing.residue V) (A.scaled_opposite i j e)
  rw [map_mul, map_ofNat, map_mul, map_pow, ht, zero_pow (by decide : 2 ≠ 0)] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left constants.five.out)).resolve_left hi

/-- Every minor of order greater than four vanishes after reduction.
Row and column lists can differ and may contain repetitions. -/
theorem leading_minor {α : Type*} [Fintype α] [DecidableEq α]
    (r c : α → Label) (hn : 4 < Fintype.card α) :
    (A.leading.submatrix r c).det = 0 := by
  let B : Matrix α α V := Matrix.of fun i j => A.entry (r i) (c j)
  let x : Matrix α (Fin 4) K :=
    Matrix.of fun i k => (A.scale : K) * A.weight (r i) * R.v (r i) k
  let y : Matrix (Fin 4) α K :=
    Matrix.of fun k j => R.u (c j) k / A.weight (c j)
  have hxy : B.map (incl V) = x * y := by
    ext i j
    change incl V (A.entry (r i) (c j)) = _
    rw [A.value]
    simp only [x, y, Matrix.mul_apply, Matrix.of_apply, Reciprocal.gram, dotProduct,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hdet : (B.map (incl V)).det = 0 := by
    rw [hxy]
    by_contra he
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he)
    have le := (Matrix.rank_mul_le_left x y).trans x.rank_le_card_width
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at le
    exact hn.not_ge le
  have hb : B.det = 0 := by
    apply (show Function.Injective (incl V) from fun _ _ h => Subtype.ext h)
    rw [RingHom.map_det, map_zero]
    exact hdet
  change ((IsLocalRing.residue V).mapMatrix B).det = 0
  rw [← RingHom.map_det, hb, map_zero]

/-- Inactive labels have zero contribution to every two-step product.
This transfers both identities to any set containing the active labels. -/
theorem restricted_moments (constants : Ground V) (ht : IsLocalRing.residue V A.scale = 0)
    (s : Finset Label) (inactive : ∀ i ∉ s, ∀ a b, A.leading a i * A.leading i b = 0) :
    let M := A.leading.submatrix (Subtype.val : s → Label) (Subtype.val : s → Label)
    M * M = 0 ∧ ∀ a b c d, ∑ i, (M a i * M i b) * (M c i * M i d) = 0 := by
  obtain ⟨hs, hp⟩ := A.reduced_moments constants ht
  have drop (F : Label → IsLocalRing.ResidueField V) (h : ∀ i ∉ s, F i = 0) :
      ∑ i : s, F i.val = ∑ i, F i :=
    (Finset.sum_attach s F).trans (Finset.sum_subset (Finset.subset_univ s) fun i _ => h i)
  constructor
  · ext a b
    rw [Matrix.mul_apply]
    exact (drop (fun i => A.leading a i * A.leading i b) (fun i hi => inactive i hi a b)).trans
      (congrArg (fun M => M a.val b.val) hs)
  · intro a b c d
    exact (drop (fun i => (A.leading a i * A.leading i b) * (A.leading c i * A.leading i d))
      (fun i hi => by dsimp only; rw [inactive i hi a b, zero_mul])).trans (hp a b c d)

private theorem pick_independent (F : Type*) [Field F] {E ι : Type*}
    [AddCommGroup E] [Module F E] [FiniteDimensional F E] [Fintype ι]
    (v : ι → E) (n : ℕ) (hn : n ≤ Module.finrank F (Submodule.span F (Set.range v))) :
    ∃ r : Fin n → ι, LinearIndependent F (v ∘ r) := by
  classical
  let h := linearIndepOn_empty F (@id E)
  let s := h.extend (Set.empty_subset (Set.range v))
  have hs : s ⊆ Set.range v := h.extend_subset _
  letI : Fintype s := ((Set.finite_range v).subset hs).fintype
  have hi : LinearIndependent F (Subtype.val : s → E) :=
    (h.linearIndepOn_extend _).linearIndependent
  have hrange : Set.range (Subtype.val : s → E) = s := by
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hc : Fintype.card s = Module.finrank F (Submodule.span F s) :=
    (linearIndependent_iff_card_eq_finrank_span.mp hi).trans
      (congrArg (fun t : Set E => Module.finrank F (Submodule.span F t)) hrange)
  have hle : Submodule.span F (Set.range v) ≤ Submodule.span F s :=
    Submodule.span_le.mpr (h.subset_span_extend _)
  have he : n ≤ Fintype.card s := by
    rw [hc]
    exact hn.trans (Submodule.finrank_mono hle)
  let e : Fin n ↪ s := (Fin.castLEEmb he).trans (Fintype.equivFin s).symm.toEmbedding
  have hmem (i : Fin n) : ∃ j, v j = (e i).val := hs (e i).property
  choose r hr using hmem
  refine ⟨r, ?_⟩
  rw [show v ∘ r = (Subtype.val : s → E) ∘ e from funext hr]
  exact hi.comp e e.injective

/-- In both rectangular and square matrices the vanishing-minor
formulation gives the usual rank bound. -/
theorem rank_le_of_minors {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    (M : Matrix ι κ F) (n : ℕ)
    (hm : ∀ {α : Type} [Fintype α] [DecidableEq α] (r : α → ι) (c : α → κ),
      n < Fintype.card α → (M.submatrix r c).det = 0) : M.rank ≤ n := by
  classical
  by_contra! h
  obtain ⟨r, hr⟩ := pick_independent F M.row M.rank M.rank_eq_finrank_span_row.le
  let B := M.submatrix r id
  have hr' : LinearIndependent F B.row := hr
  have he : B.rank = M.rank := hr'.rank_matrix.trans (Fintype.card_fin _)
  obtain ⟨c, hc⟩ := pick_independent F B.col M.rank (by
    rw [← B.rank_eq_finrank_span_cols, he])
  let D := M.submatrix r c
  have hl : LinearIndependent F D.col := hc
  have hi : Function.Injective D.mulVecLin := Matrix.mulVec_injective_iff.mpr hl
  obtain ⟨L, hL⟩ := D.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hprod : L.toMatrix' * D = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hL
  have hz : D.det = 0 := hm r c (by simpa only [Fintype.card_fin] using h)
  have hf := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at hf
  exact zero_ne_one hf

/-- The leading matrix has rank at most four, even when the vertex
weights themselves are outside the valuation ring. -/
theorem leading_rank_le : A.leading.rank ≤ 4 :=
  rank_le_of_minors A.leading 4 (fun r c hn => A.leading_minor r c hn)

/-- In particular the same bound holds on the active labels used in
`restricted_moments`, and on rectangular restrictions of the support. -/
theorem leading_submatrix_rank_le {α β : Type*} [Fintype α] [Fintype β]
    (r : α → Label) (c : β → Label) : (A.leading.submatrix r c).rank ≤ 4 :=
  rank_le_of_minors _ 4 (fun i j hn => A.leading_minor (r ∘ i) (c ∘ j) hn)

end Gauge
end Sic4.PoleReduction
