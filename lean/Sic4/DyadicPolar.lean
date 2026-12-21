import Sic4.DyadicPairs

/-! A contradiction for three pair sums on a common eight-label block. -/
namespace Sic4.Dyadic
open Finset

variable {F ι : Type} [Field F] [CharP F 2] [LinearOrder ι]

/-- If the sum of three lists is constant, their three pair sums cannot
all equal one when the two successive differences are orthogonal. -/
theorem triangle_pairs (s : Finset ι) (card : s.card = 8) (a b c : ι → F) (z : F)
    (const : ∀ i ∈ s, a i + b i + c i = z) (sa : (∑ i ∈ s, a i) = 0)
    (sb : (∑ i ∈ s, b i) = 0) (sc : (∑ i ∈ s, c i) = 0)
    (pa : pairs s a = 1) (pb : pairs s b = 1) (pc : pairs s c = 1)
    (dot : (∑ i ∈ s, (a i - b i) * (b i - c i)) = 0) : False := by
  have sq : (∑ i ∈ s, (b i)^2) = 0 := by
    simpa [sb] using sum_sq_mod (RingHom.id F) s b
  have total : pairs s (fun i => a i + b i + c i) = 0 := by
    calc
      _ = pairs s (fun _ => (0 : F) + z) := by
        apply pairs_congr (RingHom.id F)
        intro i hi
        simp [const i hi]
      _ = pairs s (fun _ => (0 : F)) := pairs_shift s _ z card (by simp)
      _ = 0 := by simp [pairs]
  have cross : (∑ i ∈ s, a i * b i) + (∑ i ∈ s, (a i + b i) * c i) = 0 := by
    calc
      _ = (∑ i ∈ s, (a i - b i) * (b i - c i)) - ∑ i ∈ s, (b i)^2 := by
        rw [← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [CharTwo.sub_eq_add (a i), CharTwo.sub_eq_add (b i)]
        ring
      _ = 0 := by rw [dot, sq, sub_self]
  rw [pairs_add s (fun i => a i + b i) c, pairs_add, sum_add_distrib,
    sa, sb, sc, pa, pb, pc, CharTwo.add_self_eq_zero] at total
  have bad : (1 : F) = 0 := by linear_combination total - cross
  exact one_ne_zero bad

end Sic4.Dyadic
