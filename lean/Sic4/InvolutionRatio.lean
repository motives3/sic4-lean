import Sic4.InvolutionCross

/-! Four pairs already force an orthogonal pair in the light plane.
Off-diagonal entries of either weighted Gram square cancel in pairs. -/

noncomputable section
namespace Sic4

private theorem skew_obstruction (x y z u v w : ℂ)
    (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (h1 : y*u = z*v) (h2 : x*u = -(z*w)) (h3 : x*v = y*w) :
    False := by
  have h : 2*y*z*w = 0 := by
    linear_combination -x*h1 + y*h2 - z*h3
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hy) hz) hw h

private theorem skew_ratio (A B : ℂ) (h : (A * star B).re = 0) :
    star (B/A) = -(B/A) := by
  by_cases ha : A = 0
  · simp [ha]
  have h1 : A * star B + star (A * star B) = 0 := by
    generalize A * star B = x at h ⊢
    rw [Complex.star_def, Complex.add_conj, h]
    simp
  rw [star_mul, star_star] at h1
  rw [star_div₀, ← neg_div, div_eq_div_iff (star_ne_zero.mpr ha) ha]
  linear_combination h1

private theorem off_cancel (F : Label → Label → ℂ) (p : ℂ) (t : Finset Label)
    (i j k l : Label) (ht : t = {i,j,k,l}) (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (diag : ∀ a ∈ t, F a a = p)
    (sum : ∀ a b, (∑ c ∈ t, F a c * F c b) = 2*p*F a b) :
    F i k * F k j = -(F i l * F l j) := by
  have h := sum i j
  have hi := diag i (by simp [ht])
  have hj := diag j (by simp [ht])
  rw [ht] at h
  simp [hij,hik,hil,hjk,hjl,hkl,hi,hj] at h
  linear_combination h

/-- Two Hermitian component Grams cannot have full off-diagonal support
if the real cross term vanishes on all six edges. -/
theorem quartet_zero (A B : Label → Label → ℂ) (p r : ℂ) (t : Finset Label)
    (ht : t.card = 4)
    (sa : ∀ i j, star (A i j) = A j i)
    (sb : ∀ i j, star (B i j) = B j i)
    (da : ∀ i ∈ t, A i i = p) (db : ∀ i ∈ t, B i i = r)
    (ma : ∀ i j, (∑ k ∈ t, A i k * A k j) = 2*p*A i j)
    (mb : ∀ i j, (∑ k ∈ t, B i k * B k j) = 2*r*B i j)
    (hc : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → (A i j * star (B i j)).re = 0)
    (ha : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → A i j ≠ 0) :
    ∃ i ∈ t, ∃ j ∈ t, i ≠ j ∧ B i j = 0 := by
  by_contra! h
  let R (i j : Label) := B i j / A i j
  have pure (i : Label) (hi : i ∈ t) (j : Label) (hj : j ∈ t) (hne : i ≠ j) :
      star (R i j) = -R i j := skew_ratio _ _ (hc i hi j hj hne)
  have rev (i : Label) (hi : i ∈ t) (j : Label) (hj : j ∈ t) (hne : i ≠ j) :
      R j i = -R i j := by
    rw [← pure i hi j hj hne]
    unfold R
    rw [star_div₀, sa, sb]
  have rel (i j k l : Label) (he : t = {i,j,k,l}) (hij : i ≠ j) (hik : i ≠ k)
      (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
      R i k * R k j = R i l * R l j := by
    unfold R
    rw [div_mul_div_comm, div_mul_div_comm, off_cancel A p t i j k l he hij hik hil hjk hjl hkl da ma,
      off_cancel B r t i j k l he hij hik hil hjk hjl hkl db mb, neg_div_neg_eq]
  obtain ⟨i,j,k,l,ij,ik,il,jk,jl,kl,he⟩ := Finset.card_eq_four.mp ht
  have hi : i ∈ t := by simp [he]
  have hj : j ∈ t := by simp [he]
  have hk : k ∈ t := by simp [he]
  have hl : l ∈ t := by simp [he]
  have h1 := rel i j k l he ij ik il jk jl kl
  have h2 := rel i k j l (by rw [he, Finset.insert_comm j k]) ik ij il jk.symm kl jl
  have h3 := rel i l j k (by ext x; simp [he]; tauto)
    il ij ik jl.symm kl.symm jk
  rw [rev j hj k hk jk, rev j hj l hl jl, mul_neg, mul_neg, neg_inj] at h1
  rw [rev k hk l hl kl, mul_neg] at h2
  exact skew_obstruction (R i j) (R i k) (R i l) (R j k) (R j l) (R k l)
    (div_ne_zero (h i hi k hk ik) (ha i hi k hk ik))
    (div_ne_zero (h i hi l hl il) (ha i hi l hl il))
    (div_ne_zero (h k hk l hl kl) (ha k hk l hl kl))
    h1 h2 h3

end Sic4
