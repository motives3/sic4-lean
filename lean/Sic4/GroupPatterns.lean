import Sic4.GroupAxes

/-! The six pairs of normalized seeds determine the remaining phases
up to signs and a swap of two coordinates. Here X is the square of the
large-to-small amplitude ratio, and a,b,c,d,e,f are unit complex phases. -/

namespace Sic4.Seed
open Complex

/-- Autocorrelation equations in the order heavy, heavy, light, light.
The first phase has been divided out of the three others. -/
structure Flat (X : ℝ) (t u v : ℂ) : Prop where
  first : X * t.re + (u * star v).re = 0
  second : u.re + (v * star t).re = 0
  third : v.re + (u * star t).re = 0

/-- The same equations, with arbitrary first phase. -/
def Pair (X : ℝ) (r s u v : ℂ) : Prop :=
  Flat X (star r * s) (star r * u) (star r * v)

variable {X : ℝ} {a b c d e f : ℂ}

theorem Pair.product {r s u v : ℂ} (h : Pair X r s u v) (hx : 1 < X)
    (hr : normSq r = 1) (hs : normSq s = 1) (hu : normSq u = 1) (hv : normSq v = 1) :
    r*s = -(u*v) := by
  have hn {z : ℂ} (hz : normSq z = 1) : normSq (star r * z) = 1 := by
    rw [map_mul, Complex.star_def, normSq_conj, hr, hz, one_mul]
  have q := ratio_product X hx _ _ _ (hn hs) (hn hu) (hn hv) h.first h.second h.third
  calc
    _ = r^2 * (star r * s) := by rw [sq, mul_assoc, ← mul_assoc r (star r),
      mul_comm r (star r), unit_star hr, one_mul]
    _ = -((star r * r)^2 * (u*v)) := by rw [q]; ring
    _ = _ := by rw [unit_star hr, one_pow, one_mul]

theorem quarter (h : c^2 = -(a^2)) : c = I*a ∨ c = -(I*a) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [mul_pow, I_sq, neg_one_mul, h]

private theorem ratio_eqn (hx : 1 < X)
    (h : X * (-(a*b)).re + (a * star b).re = 0) :
    a.im * b.im = (X-1)/(X+1) * a.re * b.re := by
  simp only [neg_re, mul_re, Complex.star_def, conj_re, conj_im] at h
  rw [mul_assoc, div_mul_eq_mul_div, eq_div_iff (show X+1 ≠ 0 by linarith)]
  linear_combination h

private theorem turn_left (h : c^2 = -(a^2)) (t : ℝ)
    (he : c.im * d.im = t * c.re * d.re) :
    a.re * d.im = -t * a.im * d.re := by
  rcases quarter h with rfl | rfl <;> simp [mul_re, mul_im] at he <;> linarith

private theorem turn_both (h : e^2 = -(b^2)) (k : f^2 = -(d^2)) (t : ℝ)
    (he : e.im * f.im = t * e.re * f.re) :
    b.re * d.re = t * b.im * d.im := by
  rcases quarter h with rfl | rfl <;> rcases quarter k with rfl | rfl <;>
    simp [mul_re, mul_im] at he <;> linarith

private theorem real_turned (h : c^2 = -(a^2)) (ha : RealAxis a) : ImagAxis c := by
  rcases ha with rfl | rfl <;> rcases quarter h with rfl | rfl <;> simp [ImagAxis]

private theorem imag_turned (h : c^2 = -(a^2)) (ha : ImagAxis a) : RealAxis c := by
  rcases ha with rfl | rfl <;> rcases quarter h with rfl | rfl <;> simp [RealAxis, I_mul_I]

def Patterns (a b c d e f : ℂ) : Prop :=
  (RealAxis a ∧ ImagAxis b ∧ ImagAxis c ∧ RealAxis d ∧ RealAxis e ∧ ImagAxis f) ∨
  (ImagAxis a ∧ RealAxis b ∧ RealAxis c ∧ ImagAxis d ∧ ImagAxis e ∧ RealAxis f)

theorem patterns (hx : 1 < X) (ha : normSq a = 1) (hb : normSq b = 1) (hd : normSq d = 1)
    (hc : c^2 = -(a^2)) (he : e^2 = -(b^2)) (hf : f^2 = -(d^2))
    (ab : X * (-(a*b)).re + (a * star b).re = 0)
    (cd : X * (-(c*d)).re + (c * star d).re = 0)
    (ef : X * (-(e*f)).re + (e * star f).re = 0) :
    Patterns a b c d e f := by
  have ht : 0 < (X-1)/(X+1) := div_pos (by linarith) (by linarith)
  rcases axes a b d ha hb hd _ ht (ratio_eqn hx ab)
    (turn_left hc _ (ratio_eqn hx cd)) (turn_both he hf _ (ratio_eqn hx ef))
      with ⟨r, s, t⟩ | ⟨r, s, t⟩
  · exact Or.inl ⟨r, s, real_turned hc r, t, imag_turned he s, real_turned hf t⟩
  · exact Or.inr ⟨r, s, imag_turned hc r, t, real_turned he s, imag_turned hf t⟩


/-- The three noninitial phase columns are (1,p,a,b), (1,c,q,d) and
(1,e,f,r). The equations for each column against the first are already
dephased. The three remaining pairs use ratios of unit phases. -/
theorem six_pairs (hx : 1 < X) {p q r : ℂ}
    (hp : normSq p = 1) (hq : normSq q = 1) (hr : normSq r = 1)
    (ha : normSq a = 1) (hb : normSq b = 1) (hc : normSq c = 1)
    (hd : normSq d = 1) (he : normSq e = 1) (hf : normSq f = 1)
    (h₁ : Flat X p a b) (h₂ : Flat X q c d) (h₃ : Flat X r e f)
    (h₁₂ : Pair X (star p*c) (star a*q) 1 (star b*d))
    (h₁₃ : Pair X (star p*e) (star b*r) 1 (star a*f))
    (h₂₃ : Pair X (star q*f) (star d*r) 1 (star c*e)) :
    p = -(a*b) ∧ q = -(c*d) ∧ r = -(e*f) ∧
    c^2 = -(a^2) ∧ e^2 = -(b^2) ∧ f^2 = -(d^2) ∧ Patterns a b c d e f := by
  have norm {u v : ℂ} (hu : normSq u = 1) (hv : normSq v = 1) :
      normSq (star u * v) = 1 := by
    rw [map_mul, Complex.star_def, normSq_conj, hu, hv, one_mul]
  have pc := h₁₂.product hx (norm hp hc) (norm ha hq) (map_one _) (norm hb hd)
  have pe := h₁₃.product hx (norm hp he) (norm hb hr) (map_one _) (norm ha hf)
  have qf := h₂₃.product hx (norm hq hf) (norm hd hr) (map_one _) (norm hc he)
  have eqp := ratio_product X hx _ _ _ hp ha hb h₁.first h₁.second h₁.third
  have eqq := ratio_product X hx _ _ _ hq hc hd h₂.first h₂.second h₂.third
  have eqr := ratio_product X hx _ _ _ hr he hf h₃.first h₃.second h₃.third
  subst p q r
  rw [one_mul] at pc
  rw [one_mul, mul_comm a b] at pe
  rw [one_mul, mul_comm c d, mul_comm e f] at qf
  have x := cross_square a b c d ha hb hd pc
  have y := cross_square b a e f hb ha hf pe
  have z := cross_square d c f e hd hc he qf
  exact ⟨rfl, rfl, rfl, x, y, z, patterns hx ha hb hd x y z h₁.first h₂.first h₃.first⟩

end Sic4.Seed
