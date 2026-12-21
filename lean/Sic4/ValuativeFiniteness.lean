import Mathlib.Algebra.Algebra.Rat
import Sic4.ShapeFiniteness
import Mathlib.Order.Filter.Ultrafilter.Basic
import Sic4.ReciprocalRank
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
open Filter Polynomial

/-! A valuative reduction of global finiteness. The hypothesis at the
end is explicitly quantified over valued extensions. It is not asserted
here. The proof does not choose an algebraic curve or a smooth model. -/
noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

/-- A polynomial variable admitted by a field cannot be a unit in
every valuation ring of that field containing the coefficient field. -/
theorem valuation_at_variable {F : Type*} [Field F] {K : Type*} [Field K] (f : F[X] →+* K)
    (hi : Function.Injective f) :
    ∃ V : ValuationSubring K, (∀ z : F, f (C z) ∈ V) ∧ (f X)⁻¹ ∉ V := by
  obtain ⟨p,hp,hx⟩ := Ideal.exists_le_maximal (Ideal.span {(X : F[X])})
    (mt Ideal.span_singleton_eq_top.mp not_isUnit_X)
  have hxp : X ∈ p := hx (Ideal.subset_span (by simp))
  letI : p.IsMaximal := hp
  let L := Localization.AtPrime p
  have huv (s : p.primeCompl) : IsUnit (f s.val) := by
    refine isUnit_iff_ne_zero.mpr ?_
    intro h
    have e : s.val = 0 := hi (h.trans (map_zero f).symm)
    exact s.property (e ▸ p.zero_mem)
  let g : L →+* K := IsLocalization.lift huv
  have hg (x : F[X]) : g (algebraMap F[X] L x) = f x :=
    IsLocalization.lift_eq huv _
  obtain ⟨V,hV,hl⟩ := IsLocalRing.exists_factor_valuationRing g
  refine ⟨V, fun z => ?_, fun h => ?_⟩
  · rw [← hg]
    exact hV _
  · let γ := g.codRestrict V.toSubring hV
    have hne : f X ≠ 0 := fun h0 => X_ne_zero (hi (h0.trans (map_zero f).symm))
    have hu : IsUnit (γ (algebraMap F[X] L X)) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨(f X)⁻¹,h⟩,Subtype.ext ?_⟩
      change g (algebraMap F[X] L X) * (f X)⁻¹ = 1
      rw [hg, mul_inv_cancel₀ hne]
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff L p X).mp
      (IsUnit.of_map γ _ hu)) hxp

abbrev Kseq := Germ (hyperfilter ℕ : Filter ℕ) ℂ
def seqMap : (ℕ → ℂ) →+* Kseq := Germ.coeRingHom _
def coeffMap : ℂ →+* Kseq := seqMap.comp (Pi.constRingHom ℕ ℂ)

/-- A sequence taking each complex value at most once is transcendental
in the fixed nonprincipal ultrapower. -/
theorem polynomial_sequence {s : ℕ → ℂ} (hs : Function.Injective s) :
    Function.Injective (eval₂RingHom coeffMap (seqMap s)) := by
  let φ := eval₂RingHom coeffMap (seqMap s)
  have eval_seq (p : ℂ[X]) : φ p = seqMap (fun n => p.eval (s n)) := by
    have ev := Polynomial.hom_eval₂ p (Pi.constRingHom ℕ ℂ) seqMap s
    change p.eval₂ (seqMap.comp (Pi.constRingHom ℕ ℂ)) (seqMap s) = _
    rw [← ev]
    congr 1
    funext n
    exact Polynomial.hom_eval₂ p (Pi.constRingHom ℕ ℂ)
      (Pi.evalRingHom (fun _ : ℕ => ℂ) n) s
  apply (RingHom.injective_iff_ker_eq_bot φ).mpr
  apply le_bot_iff.mp
  intro p h
  change p = 0
  change φ p = 0 at h
  by_contra hp
  rw [eval_seq] at h
  have e : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), p.eval (s n) = 0 :=
    (Germ.coe_eq (l := (hyperfilter ℕ : Filter ℕ))
      (f := fun n => p.eval (s n)) (g := fun _ => 0)).mp h
  have hfin : (s ⁻¹' (↑p.roots.toFinset : Set ℂ)).Finite :=
    (Finset.finite_toSet _).preimage hs.injOn
  obtain ⟨n,hn,hr⟩ := (e.and (hyperfilter_le_cofinite hfin.compl_mem_cofinite)).exists
  apply hr
  change s n ∈ p.roots.toFinset
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hp]
  exact hn

/-- The outstanding no-pole statement. The rational field embeds in the
valuation ring. Neither discreteness nor a curve model is postulated. -/
def NoShapePole (a : Label) : Prop :=
  ∀ (K : Type) [Field K] (V : ValuationSubring K) (_ : ℚ →+* V)
    (R : Reciprocal K (1/5)), (∀ i, R.gram a i = 1) → ∀ i j, R.gram i j ∈ V

/-- A sequence of rank-four systems gives a rank-four system over the
ultrapower. The row at the chosen label is unchanged by normalization. -/
theorem lift_sequence {a : Label} (G : ℕ → Matrix Label Label ℂ)
    (h : ∀ n, G n ∈ shapeChart a) :
    ∃ R : Reciprocal Kseq (1/5), (∀ i, R.gram a i = 1) ∧
      ∀ i j, R.gram i j = seqMap (fun n => G n i j) := by
  have hex (n : ℕ) : ∃ T : Reciprocal ℂ (1/5), T.gramMatrix = G n :=
    Reciprocal.of_gram_rank_le _ (h n).1 (h n).2.1 (h n).2.2.1 (by norm_num)
  choose T hT using hex
  let u := fun i k => seqMap fun n => (T n).u i k
  let v := fun i k => seqMap fun n => (T n).v i k
  have hg (i j : Label) : v i ⬝ᵥ u j = seqMap (fun n => G n i j) := by
    have H : (fun n => G n i j) =
        ∑ k : Fin 4, (fun n => (T n).v i k) * (fun n => (T n).u j k) := by
      funext n
      simp only [← hT, Finset.sum_apply, Pi.mul_apply]
      rfl
    rw [H,map_sum]
    simp only [dotProduct,v,u,map_mul]
  have hu (i : Label) : v i ⬝ᵥ u i = 1 := by
    rw [hg]
    exact (congrArg seqMap (show (fun n => G n i i) = 1 from
      funext fun n => (h n).2.1 i)).trans (map_one seqMap)
  have he : coeffMap (1/5) = 1/5 := by rw [map_div₀,map_one,map_ofNat]
  have ha (i j : Label) (hne : i ≠ j) : (v i ⬝ᵥ u j)*(v j ⬝ᵥ u i) = 1/5 := by
    rw [hg,hg,← map_mul,← he]
    exact congrArg seqMap (funext fun n => (h n).2.2.1 i j hne)
  have hn : (1:Kseq)/5 ≠ 1 := by
    rw [← he, ← map_one coeffMap]
    exact coeffMap.injective.ne (by norm_num)
  refine ⟨⟨u,v,hu,ha,hn⟩, ?_, hg⟩
  intro i
  rw [Reciprocal.gram]
  change v a ⬝ᵥ u i = 1
  rw [hg]
  exact (congrArg seqMap (show (fun n => G n a i) = 1 from
    funext fun n => (h n).2.2.2 i)).trans (map_one seqMap)

/-- Infinitely many distinct values of one chart coordinate force a pole
of that coordinate, over a valued extension of the complex field. -/
theorem finite_coordinate_of_no_pole {a : Label} (h : NoShapePole a) (i j : Label) :
    ((fun G : Matrix Label Label ℂ => G i j) '' shapeChart a).Finite := by
  by_contra ht
  let f := Set.Infinite.natEmbedding _ ht
  have hg (n : ℕ) : ∃ G ∈ shapeChart a, G i j = (f n).val := (f n).property
  choose G hG hval using hg
  obtain ⟨R,ha,hr⟩ := lift_sequence G hG
  let s := fun n => (G n i j)⁻¹
  have hi : Function.Injective s := by
    intro m n e
    apply f.injective
    exact Subtype.ext ((hval m).symm.trans ((inv_injective e).trans (hval n)))
  let φ := eval₂RingHom coeffMap (seqMap s)
  obtain ⟨V,hV,hnot⟩ := valuation_at_variable φ (polynomial_sequence hi)
  let c : ℂ →+* V := (φ.comp C).codRestrict V.toSubring hV
  have hij := h Kseq V (c.comp (algebraMap ℚ ℂ)) R ha i j
  rw [hr] at hij
  have hn (n : ℕ) : G n i j ≠ 0 := by
    by_cases e : i = j
    · rw [e,(hG n).2.1]
      exact one_ne_zero
    · exact left_ne_zero_of_mul (show G n i j * G n j i ≠ 0 by
        rw [(hG n).2.2.1 i j e]
        norm_num)
  have muls : s * (fun n => G n i j) = 1 := funext fun n => inv_mul_cancel₀ (hn n)
  have e : (φ X)⁻¹ = seqMap (fun n => G n i j) := by
    apply inv_eq_of_mul_eq_one_right
    change (eval₂ coeffMap (seqMap s) X)*_ = _
    rw [eval₂_X,← map_mul,muls,map_one]
  exact hnot (e.symm ▸ hij)

/-- The same hypothesis detects transcendental coordinates over the
rational field, without a separate elimination algorithm. -/
theorem algebraic_of_no_pole {a : Label} (h : NoShapePole a)
    {G : Matrix Label Label ℂ} (hg : G ∈ shapeChart a) (i j : Label) :
    IsAlgebraic ℚ (G i j) := by
  obtain ⟨R,rfl⟩ := Reciprocal.of_gram_rank_le G hg.1 hg.2.1 hg.2.2.1 (by norm_num)
  change IsAlgebraic ℚ (R.gram i j)
  by_contra ht
  have ht' : Transcendental ℚ ((R.gram i j)⁻¹) :=
    fun hu => ht (IsAlgebraic.inv_iff.mp hu)
  let f := (Polynomial.aeval (R.gram i j)⁻¹ : ℚ[X] →ₐ[ℚ] ℂ).toRingHom
  have hf : Function.Injective f := transcendental_iff_injective.mp ht'
  obtain ⟨V,hV,hnot⟩ := valuation_at_variable f hf
  let c : ℚ →+* V := (f.comp C).codRestrict V.toSubring hV
  have hij := h ℂ V c R hg.2.2.2 i j
  have he : f X = (R.gram i j)⁻¹ := Polynomial.aeval_X _
  rw [he,inv_inv] at hnot
  exact hnot hij

/-- All oriented triple products at the mark then lie in the algebraic closure of ℚ. -/
theorem algebraic_triple_of_no_pole {a : Label} (h : NoShapePole a) (S : SIC)
    (i j : Label) : IsAlgebraic ℚ (S.triple a i j) := by
  rw [S.chart_triple a i j]
  refine (algebraic_of_no_pole h (S.chartGram_mem a) i j).mul ?_
  split
  · exact isAlgebraic_one
  · have he : (1/5 : ℂ) = algebraMap ℚ ℂ (1/5) := by
      rw [map_div₀,map_one,map_ofNat]
    rw [he]
    exact isAlgebraic_algebraMap _

/-- Global reduction to the no-pole lemma. -/
theorem finite_chart_of_no_pole {a : Label} (h : NoShapePole a) :
    (shapeChart a).Finite := by
  let t (i j : Label) := (fun G : Matrix Label Label ℂ => G i j) '' shapeChart a
  have ht (i j : Label) : (t i j).Finite := finite_coordinate_of_no_pole h i j
  have hf := Set.Finite.pi (fun i => Set.Finite.pi (ht i))
  refine hf.subset ?_
  intro G hG i _ j _
  exact ⟨G,hG,rfl⟩

/-- No-pole criterion for a finite set of representatives of physical SICs. -/
theorem finite_physical_of_no_pole {a : Label} (h : NoShapePole a) :
    ∃ B : Set SIC, B.Finite ∧ ∀ S : SIC, ∃ T ∈ B, S.EquivalentVia T 1 :=
  finite_physical_of_chart a (finite_chart_of_no_pole h)

/-- Infinitude would give a pole at three distinct labels. The residue
characteristic is zero since the valuation ring contains a copy of ℚ. -/
theorem triangle_pole_of_infinite {a : Label} (hi : (shapeChart a).Infinite) :
    ∃ (K : Type) (_ : Field K) (V : ValuationSubring K) (_ : ℚ →+* V)
      (R : Reciprocal K (1/5)) (i j : Label),
      (∀ k, R.gram a k = 1) ∧ a ≠ i ∧ i ≠ j ∧ j ≠ a ∧
        R.gram a i * R.gram i j * R.gram j a ∉ V := by
  have hn : ¬ NoShapePole a := fun h => hi (finite_chart_of_no_pole h)
  unfold NoShapePole at hn
  push_neg at hn
  obtain ⟨K,hK,V,c,R,ha,i,j,he⟩ := hn
  have hi' : a ≠ i := by
    intro e
    apply he
    rw [← e, ha]
    exact V.one_mem
  have hij : i ≠ j := by
    intro e
    apply he
    rw [e, Reciprocal.gram, R.unit]
    exact V.one_mem
  have hc : (1 / 5 : K) ∈ V := by
    let ψ : ℚ →+* K := V.toSubring.subtype.comp c
    have hu : ψ (1/5) = 1/5 := by rw [map_div₀,map_one,map_ofNat]
    exact hu ▸ (show ψ (1/5) ∈ V from (c (1/5)).property)
  have last (t : Label) (ht : t ≠ a) : R.gram t a = 1/5 := by
    have H : R.gram t a * R.gram a t = 1/5 := R.angle _ _ ht
    rwa [ha, mul_one] at H
  have hj' : j ≠ a := by
    intro e
    apply he
    rw [e,last _ hi'.symm]
    exact hc
  refine ⟨K,hK,V,c,R,i,j,ha,hi',hij,hj',?_⟩
  rw [ha, one_mul, last j hj']
  intro h
  have h5 : (5 : K) ∈ V := by
    let ψ : ℚ →+* K := V.toSubring.subtype.comp c
    have hu : ψ 5 = 5 := by rw [map_ofNat]
    exact hu ▸ (show ψ 5 ∈ V from (c 5).property)
  have ht := V.toSubring.mul_mem h h5
  have hr : (1 / 5 : K) * 5 = 1 := by rw [one_div, inv_mul_cancel₀ R.five_ne_zero]
  rw [mul_assoc, hr, mul_one] at ht
  exact he ht

end Sic4.SIC
