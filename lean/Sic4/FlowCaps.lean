import Mathlib.Tactic.Linarith

/-! Numerical consequences of divisor and Laurent interpolation bounds.

Here n, m, l are the largest letter counts, in decreasing order, and R
is the sum over the remaining letters. The tail of a divisor product is
bounded below by one plus the tail sum. The geometric support bounds
and the Laurent independence assertions enter as explicit hypotheses. -/
namespace Sic4.Flow

private theorem box_three {n m R B a b : ℕ} (box : (n+1)*(m+1)*(R+1) ≤ B)
    (ha : a ≤ n) (hb : b ≤ m) : (a+1)*(b+1)*(R+1) ≤ B :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.succ_le_succ ha)
    (Nat.succ_le_succ hb))).trans box

private theorem box_four {n m l R B a b c : ℕ} (box : (n+1)*(m+1)*(l+1)*(R+1) ≤ B)
    (ha : a ≤ n) (hb : b ≤ m) (hc : c ≤ l) : (a+1)*(b+1)*(c+1)*(R+1) ≤ B :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.succ_le_succ ha) (Nat.succ_le_succ hb))
    (Nat.succ_le_succ hc))).trans box

private theorem pair_lower {n m r B a b : ℕ}
    (box : 2*(n+m-r)*(m-r)*(r+1) ≤ B) (ha : a ≤ n+m-r) (hb : b ≤ m-r) :
    2*a*b*(r+1) ≤ B :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hb)).trans box

/-- All three letters are needed on four positions. -/
theorem cap_four (n m l : ℕ) (mn : m ≤ n) (lm : l ≤ m) (pos : 1 ≤ l)
    (cap : n ≤ 560) (box : (n+1)*(m+1)*(l+1) ≤ 87360)
    (aux : ∀ r : ℕ, r ≤ l → r < m → 2*(n+m-r)*(m-r)*(r+1) ≤ 87360) :
    n+m+l ≤ 598 := by
  by_contra! h
  by_cases small : l = 1
  · have impossible := pair_lower (aux 1 (by omega) (by omega))
      (by omega : 597 ≤ n+m-1) (by omega : 37 ≤ m-1)
    omega
  · have two := aux 2 (by omega) (by omega)
    have first := pair_lower two (by omega : 398 ≤ n+m-2) (le_refl (m-2))
    have second := box_three box (by omega : 523 ≤ n) (by omega : 20 ≤ m)
    have impossible := pair_lower two (by omega : 591 ≤ n+m-2) (by omega : 31 ≤ m-2)
    omega

/-- At least 2b-560 singleton colors, each compatible with at most
234 other colors, give this bound on ordered oriented color pairs. -/
theorem five_pair_cap (b : ℕ) (cap : b ≤ 338) :
    4*(b*b - (2*b-560)*(b-234)) ≤ 408720 := by
  by_cases low : b ≤ 280
  · exact (Nat.mul_le_mul_left 4 ((Nat.sub_le _ _).trans (Nat.mul_le_mul low low))).trans
      (by decide)
  · change 4*(b*b - (2*b-560)*(b-234)) ≤ 4*102180
    apply Nat.mul_le_mul_left
    apply Nat.sub_le_iff_le_add.mpr
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 280 ≤ b)
    rw [show 2*(280+x)-560 = 2*x by omega, show 280+x-234 = 46+x by omega]
    have hx : x ≤ 58 := by omega
    have e := Nat.sub_add_cancel hx
    nlinarith [congrArg (fun z : ℕ => z*z) e, Nat.zero_le ((58-x)*(352+(58-x)))]

/-- On five positions the two main letters leave at most four others.
The auxiliary box uses at most three copies from these other letters. -/
theorem cap_five (n m R : ℕ) (mn : m ≤ n) (tail : R ≤ 4*m)
    (cap : n ≤ 338) (box : (n+1)*(m+1)*(R+1) ≤ 1048320)
    (aux : ∀ r : ℕ, r ≤ R → r < m → 2*(n+m-r)*(m-r)*(r+1) ≤ 1048320)
    (pair : 2*(n+m)*m ≤ 408720) : n+m+R ≤ 653 := by
  by_contra! h
  have b₁ := box_three box (by omega : 109 ≤ n) (by omega : 63 ≤ m)
  have b₂ := box_three box (by omega : 253 ≤ n) (by omega : 167 ≤ m)
  have b₃ := box_three box (by omega : 315 ≤ n) (by omega : 293 ≤ m)
  have small : R ≤ 2 := by
    by_contra! hR
    have impossible := pair_lower (aux 3 (by omega) (by omega))
      (by omega : 640 ≤ n+m-3) (by omega : 302 ≤ m-3)
    omega
  have impossible := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega : 652 ≤ n+m))
    (by omega : 314 ≤ m)).trans pair
  omega

/-- The three largest letters on five unmarked positions include an
overlapping pair. The two-letter bound for that pair applies to m, l. -/
theorem cap_six (n m l R : ℕ) (mn : m ≤ n) (lm : l ≤ m) (tail : R ≤ 7*l)
    (cap : n ≤ 280) (box : (n+1)*(m+1)*(l+1)*(R+1) ≤ 11531520)
    (pair : 2*(m+l)*l ≤ 43680) : n+m+l+R ≤ 631 := by
  by_contra! h
  by_cases big : 240 ≤ m
  · have hl : l ≤ 70 := by
      by_contra! ge
      have impossible := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega : 311 ≤ m+l))
        (by omega : 71 ≤ l)).trans pair
      omega
    have b₁ := box_four box (by omega : 240 ≤ n) big (by omega : 9 ≤ l)
    have b₂ := box_four box (by omega : 264 ≤ n) (by omega : 264 ≤ m) (by omega : 54 ≤ l)
    omega
  · have hl : l ≤ 104 := by
      by_contra! ge
      have impossible := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega : 210 ≤ m+l))
        (by omega : 105 ≤ l)).trans pair
      omega
    have b₁ := box_four box (by omega : 64 ≤ n) (by omega : 40 ≤ m) (by omega : 15 ≤ l)
    have b₂ := box_four box (by omega : 121 ≤ n) (by omega : 42 ≤ m) (by omega : 15 ≤ l)
    have b₃ := box_four box (by omega : 165 ≤ n) (by omega : 108 ≤ m) (by omega : 15 ≤ l)
    have b₄ := box_four box (by omega : 198 ≤ n) (by omega : 157 ≤ m) (by omega : 74 ≤ l)
    omega

end Sic4.Flow
