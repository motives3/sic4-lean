import Sic4.MixedDef
import Sic4.MixedFiber
import Sic4.MixedMoment
import Sic4.MixedScalar
import Sic4.QuartetSaturation

/-! A mixed-sign quartet would need ten regular measurements. The four
regular profiles occur at most twice each, so at most eight can occur. -/

noncomputable section
namespace Sic4.SIC
open Finset

theorem no_mixed (S : SIC) : ¬ S.MixedQuartet := by
  classical
  rintro ⟨b, hb, hg⟩
  let F : Finset Label := (univ.image b)ᶜ
  let t (k : Label) := S.mixedCode b k
  let c := 4 * mixedR ^ 2 / (1 + mixedR ^ 2)
  have hc : 0 < c := by
    have := mixedR_pos
    unfold c
    positivity
  have sq (i j : Fin 4) (hne : i ≠ j) :
      overlap (S.v (b i)) (S.v (b j)) ^ 2 = 1/5 := by
    have hq : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    rw [hg i j hne]
    split <;> simp only [div_pow, neg_sq, hq] <;> norm_num
  have alternatives (k : Label) (hk : k ∈ F) :
      Complex.normSq (1 + t k 1) = 0 ∨
      (∃ p : Bool × Bool, t k = mixedRegular p) ∧ Complex.normSq (1 + t k 1) = c := by
    have hne (i : Fin 4) : b i ≠ k :=
      fun h => (mem_compl.mp hk) (mem_image.mpr ⟨i, mem_univ _, h⟩)
    have h0 : t k 0 = 1 := div_self (S.overlap_nonzero _ _)
    have hu (i : Fin 4) : Complex.normSq (t k i) = 1 := by
      unfold t mixedCode
      rw [Complex.normSq_div, S.angle _ _ (hne i), S.angle _ _ (hne 0)]
      norm_num
    have hs : ∑ i, t k i ^ 2 = 0 := by
      simp only [t, mixedCode, div_pow, ← sum_div, S.quartet_saturation_sq b hb sq k hne,
        zero_div]
    rcases mixed_classification _ h0 hu hs (S.mixed_relation b hb hg k) with hn | hp
    · exact Or.inl hn.2
    · exact Or.inr hp
  let G (p : Bool × Bool) := F.filter fun k => t k = mixedRegular p
  have two (p : Bool × Bool) : (G p).card ≤ 2 := by
    have h0 : mixedRegular p 0 = 1 := by
      rcases p with ⟨_, _ | _⟩ <;> rfl
    apply S.fiber_le_two b hb _ h0
    intro k hk i
    have h : t k = mixedRegular p := (mem_filter.mp hk).2
    rw [← h]
    exact (div_mul_cancel₀ _ (S.overlap_nonzero _ _)).symm
  let m (k : Label) (p : Bool × Bool) := if t k = mixedRegular p then c else 0
  have nonneg (k : Label) (p : Bool × Bool) : 0 ≤ m k p := by
    unfold m
    split
    · exact hc.le
    · exact le_refl _
  have bound (k : Label) (hk : k ∈ F) :
      Complex.normSq (1 + t k 1) ≤ ∑ p, m k p := by
    rcases alternatives k hk with h | ⟨⟨p,hp⟩,h⟩
    · rw [h]
      exact sum_nonneg (fun p _ => nonneg k p)
    · rw [h]
      have hkp : c = m k p := (if_pos hp).symm
      exact hkp.le.trans (single_le_sum (fun p _ => nonneg k p) (mem_univ p))
  have mass (p : Bool × Bool) : ∑ k ∈ F, m k p ≤ 2 * c := by
    unfold m
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast two p) hc.le
  have h : 10 * c ≤ 8 * c := by
    calc
      _ = ∑ k ∈ F, Complex.normSq (1 + t k 1) := (S.mixed_sum b hb hg).symm
      _ ≤ ∑ k ∈ F, ∑ p, m k p := sum_le_sum bound
      _ = ∑ p, ∑ k ∈ F, m k p := sum_comm
      _ ≤ ∑ _p : Bool × Bool, 2 * c := sum_le_sum (fun p _ => mass p)
      _ = 8 * c := by simp; ring
  linarith

end Sic4.SIC
