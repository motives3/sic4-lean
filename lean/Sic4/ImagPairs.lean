import Sic4.Triple
import Mathlib.Algebra.Field.Subfield.Basic

/-! Products of imaginary parts, including disjoint edges in the graph
of nonreal marked triples. No connectedness assumption is needed. -/
namespace Sic4.SIC

variable (S : SIC) (F : Subfield ℝ)

private theorem imag_reverse (a i j : Label) :
    (S.triple a j i).im = -(S.triple a i j).im := by
  have rev (x y : Vec) : star (overlap x y) = overlap y x := by
    rw [overlap, overlap, ← Matrix.star_dotProduct]
  have e : S.triple a j i = star (S.triple a i j) := by
    rw [triple, triple, star_mul, star_mul, rev, rev, rev]
    ring
  rw [e, Complex.star_def, Complex.conj_im]

private theorem imag_cycle (i j k : Label) : S.triple i j k = S.triple j k i := by
  unfold triple
  ring

private theorem triple_re_ne (a i j : Label) (h : (S.triple a i j).im = 0) :
    (S.triple a i j).re ≠ 0 := by
  intro e
  have eq : S.triple a i j = 0 := Complex.ext e h
  exact mul_ne_zero (mul_ne_zero (S.overlap_nonzero a i) (S.overlap_nonzero i j))
    (S.overlap_nonzero j a) eq

/-- An edge joining the two marked pairs allows division by its squared
imaginary part. The reversed orientation accounts for the minus sign. -/
private theorem imag_bridge
    (shared : ∀ a i j k, (S.triple a i j).im * (S.triple a i k).im ∈ F)
    (a i j k l : Label) (hne : (S.triple a i k).im ≠ 0) :
    (S.triple a i j).im * (S.triple a k l).im ∈ F := by
  have h := shared a k l i
  rw [S.imag_reverse a i k, mul_neg] at h
  have m := F.div_mem (F.mul_mem (shared a i j k) (F.neg_mem h)) (shared a i k k)
  rw [neg_neg, mul_mul_mul_comm, mul_div_cancel_right₀ _ (mul_ne_zero hne hne)] at m
  exact m

/-- If two consecutive edges have real marked products, changing the
mark across them scales the third imaginary part by a real field element.
The factors with repeated labels also cover coincident endpoints. -/
private theorem real_bridge
    (hf : ∀ i j k, (S.triple i j k).re ∈ F)
    (a i j k : Label) (h1 : (S.triple a j k).im = 0) (h2 : (S.triple a k i).im = 0) :
    ∃ r ∈ F, (S.triple a i j).im = r * (S.triple i j k).im := by
  have prod : S.triple a i j * S.triple a j k * S.triple a k i =
      S.triple a i a * S.triple a j a * S.triple a k a * S.triple i j k := by
    unfold triple
    rw [S.unit]
    ring
  have diag (x : Label) : (S.triple a x a).im = 0 := by
    have e := S.imag_reverse a x a
    rw [S.imag_cycle a a x] at e
    linear_combination e/2
  have eq := congrArg Complex.im prod
  simp only [Complex.mul_im, Complex.mul_re, h1, h2, diag, zero_mul, mul_zero,
    sub_zero, add_zero, zero_add] at eq
  let d := (S.triple a j k).re * (S.triple a k i).re
  let n := (S.triple a i a).re * (S.triple a j a).re * (S.triple a k a).re
  have dn : d ≠ 0 := mul_ne_zero (S.triple_re_ne _ _ _ h1) (S.triple_re_ne _ _ _ h2)
  refine ⟨n/d, F.div_mem (F.mul_mem (F.mul_mem (hf a i a) (hf a j a)) (hf a k a))
    (F.mul_mem (hf a j k) (hf a k i)), ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff dn]
  unfold n d
  linear_combination eq

theorem marked_imag_pairs (hf : ∀ i j k, (S.triple i j k).re ∈ F)
    (shared : ∀ a i j k, (S.triple a i j).im * (S.triple a i k).im ∈ F)
    (a i j k l : Label) : (S.triple a i j).im * (S.triple a k l).im ∈ F := by
  by_cases jk : (S.triple a j k).im = 0
  · by_cases ki : (S.triple a k i).im = 0
    · by_cases lj : (S.triple a l j).im = 0
      · obtain ⟨r, hr, h⟩ := S.real_bridge F hf a i j k jk ki
        obtain ⟨s, hs, q⟩ := S.real_bridge F hf a k l j lj jk
        rw [h, q, S.imag_cycle i j k, ← S.imag_cycle j k l, mul_mul_mul_comm]
        exact F.mul_mem (F.mul_mem hr hs) (shared j k i l)
      · have m := S.imag_bridge F shared a l k j i lj
        rw [S.imag_reverse a k l, S.imag_reverse a i j, neg_mul_neg, mul_comm] at m
        exact m
    · rw [mul_comm]
      exact S.imag_bridge F shared a k l i j ki
  · have m := S.imag_bridge F shared a j i k l jk
    rw [S.imag_reverse a i j, neg_mul] at m
    simpa only [neg_neg] using F.neg_mem m

end Sic4.SIC
