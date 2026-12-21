import Sic4.TernaryCollision
import Sic4.TernaryPhysical

/-! A sufficient test for uniqueness of a lift of a marked reciprocal chart. -/
namespace Sic4.SIC
open IsLocalRing FourierTail Finset

/-- Weight of a two-step path relative to the direct entry. -/
def pathRatio {F : Type} [Field F] (A : Matrix Label Label F) (x z y : Label) : F :=
  A x z * A z y / A x y

/-- The linearized reciprocal and tightness equations leave only
infinitesimal diagonal similarities. -/
def PathRigid {F : Type} [Field F] (A : Matrix Label Label F) : Prop :=
  ∀ h : Label → Label → F, (∀ x y, h x y + h y x = 0) →
    (∀ x y, ∑ z, pathRatio A x z y * (h x z + h z y - h x y) = 0) →
      ∀ x z y, h x z + h z y = h x y

private theorem chart_square {a : Label} {G : Matrix Label Label ℂ}
    (hg : G ∈ shapeChart a) (i j : Label) :
    ∑ k, G i k * G k j = 4 * G i j := by
  obtain ⟨R,rfl⟩ := Reciprocal.of_gram_rank_le G hg.1 hg.2.1 hg.2.2.1 (by norm_num)
  exact R.gram_square R.forced_angle i j

theorem residue_square {V : ValuationSubring ℂ} {a : Label} {G : Matrix Label Label ℂ}
    (hg : G ∈ shapeChart a) {A : Matrix Label Label (ResidueField V)}
    (g : ∀ i j, Reduces V (G i j) (A i j)) (i j : Label) :
    ∑ k, A i k * A k j = 4 * A i j := by
  have s := reduces_sum fun k => (g i k).mul (g k j)
  rw [chart_square hg] at s
  have four : Reduces V 4 4 := by simpa using reduces_nat V 4
  exact s.unique (four.mul (g i j))

private theorem tangent_vanishes {F : Type} [Field F] {A d : Matrix Label Label F}
    (nz : ∀ i j, A i j ≠ 0) (rig : PathRigid A)
    (sq : ∀ i j, ∑ k, A i k * A k j = 4 * A i j)
    (skew : ∀ i j, d i j * A j i + A i j * d j i = 0)
    (tan : ∀ i j, ∑ k, (d i k * A k j + A i k * d k j) = 4 * d i j)
    {a : Label} (mark : ∀ j, d a j = 0) : d = 0 := by
  let h (x y : Label) := d x y / A x y
  have e (x y) : A x y * h x y = d x y := mul_div_cancel₀ _ (nz x y)
  have antisym (x y) : h x y + h y x = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (nz x y) (nz y x))
    rw [mul_zero, ← skew x y, ← e x y, ← e y x]
    ring
  have eq (x y) : ∑ z, pathRatio A x z y * (h x z + h z y - h x y) = 0 := by
    apply mul_left_cancel₀ (nz x y)
    rw [mul_zero, mul_sum]
    calc
      _ = ∑ z, ((d x z * A z y + A x z * d z y) - A x z * A z y * h x y) := by
        apply sum_congr rfl
        intro z _
        rw [pathRatio, ← mul_assoc, mul_div_cancel₀ _ (nz x y), ← e x z, ← e z y]
        ring
      _ = 0 := by rw [sum_sub_distrib, ← sum_mul, tan, sq, mul_assoc, e, sub_self]
  have zero (y) : h a y = 0 := by simp [h,mark]
  ext i j
  have hij := rig h antisym eq a i j
  rw [zero,zero,zero_add] at hij
  rw [← e i j,hij,mul_zero]
  rfl

/-- Any two integral marked charts with the same path-rigid reduction
agree. The lifts may lie over an arbitrarily ramified place. -/
theorem lift_unique {V : ValuationSubring ℂ} {a : Label} {G H : Matrix Label Label ℂ}
    {A : Matrix Label Label (ResidueField V)} (hg : G ∈ shapeChart a) (hh : H ∈ shapeChart a)
    (g : ∀ i j, Reduces V (G i j) (A i j)) (b : ∀ i j, Reduces V (H i j) (A i j))
    (nz : ∀ i j, A i j ≠ 0) (rig : PathRigid A) : G = H := by
  by_contra hne
  obtain ⟨t,nt,_,D,d,nd,hd,rd⟩ := first_difference hne g b
  have diff (x y) : H x y - G x y = t * D x y := congrArg (fun M => M x y) hd
  have term (x z y : Label) :
      t * (D x z * G z y + H x z * D z y) = H x z * H z y - G x z * G z y := by
    rw [mul_add, ← mul_assoc, ← diff, mul_left_comm t, ← diff]
    ring
  apply nd
  apply tangent_vanishes nz rig (residue_square hg g) (a := a)
  · intro i j
    have e : D i j * G j i + H i j * D j i = 0 := by
      apply mul_left_cancel₀ nt
      rw [term, mul_zero]
      by_cases ne : i = j
      · subst j
        rw [hg.2.1, hh.2.1, sub_self]
      rw [hh.2.2.1 i j ne, hg.2.2.1 i j ne, sub_self]
    have red := ((rd i j).mul (g j i)).add ((b i j).mul (rd j i))
    rw [e] at red
    exact red.unique ⟨0,rfl,map_zero _⟩
  · intro i j
    have e : ∑ k, (D i k * G k j + H i k * D k j) = 4 * D i j := by
      apply mul_left_cancel₀ nt
      rw [mul_sum]
      simp only [term, sum_sub_distrib, chart_square hg, chart_square hh]
      rw [← mul_sub, diff, mul_left_comm]
    have red := reduces_sum fun k => ((rd i k).mul (g k j)).add ((b i k).mul (rd k j))
    rw [e] at red
    have four : Reduces V 4 4 := by simpa using reduces_nat V 4
    exact red.unique (four.mul (rd i j))
  · intro j
    have e : D a j = 0 := by
      apply mul_left_cancel₀ nt
      rw [← diff, hg.2.2.2, hh.2.2.2, sub_self, mul_zero]
    have red := rd a j
    rw [e] at red
    exact red.unique ⟨0,rfl,map_zero _⟩

end Sic4.SIC
