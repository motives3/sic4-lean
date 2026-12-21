import Sic4.FourierFinite

/-! Five bounded tails in residue characteristic three. -/

namespace Sic4.Ternary
open Matrix
open scoped Matrix

variable {F ι : Type} [Field F]

/-- The seven residue characters with their additive degrees. -/
inductive Tag (X Y Z : ι → F) : (ι → F) → F → Prop where
  | one : Tag X Y Z 1 0
  | x : Tag X Y Z X 1
  | y : Tag X Y Z Y 1
  | z : Tag X Y Z Z 1
  | ix : Tag X Y Z X⁻¹ (-1)
  | iy : Tag X Y Z Y⁻¹ (-1)
  | iz : Tag X Y Z Z⁻¹ (-1)

variable [Fintype ι] {X Y Z : ι → F} {q : F}

private structure Profile (X Y Z : ι → F) (q : F) : Prop where
  small : Fintype.card ι ≤ 5
  nz : q ≠ 0
  dot : ∀ {A B : ι → F} {a b : F}, Tag X Y Z A a → Tag X Y Z B b →
    A ⬝ᵥ B = -1 + q * (a+b)

/-- Every difference between two characters of the same degree is in
the radical. Its minors with any other such difference vanish. -/
private theorem minor (h : Profile X Y Z q) {A B C D : ι → F} {a b : F}
    (ha : Tag X Y Z A a) (hb : Tag X Y Z B a)
    (hc : Tag X Y Z C b) (hd : Tag X Y Z D b) (i j : ι) :
    (A i - B i) * (C j - D j) = (A j - B j) * (C i - D i) := by
  have hg : ((1 : ι → F) ⬝ᵥ 1) * (X ⬝ᵥ X) ≠
      ((1 : ι → F) ⬝ᵥ X) * (X ⬝ᵥ 1) := by
    rw [h.dot .one .one, h.dot .x .x, h.dot .one .x, h.dot .x .one]
    apply sub_ne_zero.mp
    convert neg_ne_zero.mpr (pow_ne_zero 2 h.nz) using 1
    ring
  have ortho {P Q L : ι → F} {p l : F}
      (hp : Tag X Y Z P p) (hq : Tag X Y Z Q p) (hl : Tag X Y Z L l) :
      (P - Q) ⬝ᵥ L = 0 := by
    rw [sub_dotProduct, h.dot hp hl, h.dot hq hl, sub_self]
  have both {P Q L M : ι → F} {p l : F}
      (hp : Tag X Y Z P p) (hq : Tag X Y Z Q p)
      (hl : Tag X Y Z L l) (hm : Tag X Y Z M l) :
      (P - Q) ⬝ᵥ (L - M) = 0 := by
    rw [dotProduct_sub, ortho hp hq hl, ortho hp hq hm, sub_self]
  exact FourierFinite.radical_minor h.small hg (ortho ha hb .one) (ortho ha hb .x)
    (ortho hc hd .one) (ortho hc hd .x) (both ha hb ha hb) (both ha hb hc hd)
    (both hc hd ha hb) (both hc hd hc hd) i j

/-- The first and second moments rule out a character taking only
the values 1 and d, even when one of the values is absent. -/
private theorem no_two_values (h : Profile X Y Z q) {C : ι → F} (hc : Tag X Y Z C 1)
    (d : F) (values : ∀ j, C j = 1 ∨ C j = d) : False := by
  have e : C ⬝ᵥ (C - 1) = d * ((1 : ι → F) ⬝ᵥ (C - 1)) := by
    simp only [dotProduct, Pi.sub_apply, Pi.one_apply, one_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rcases values j with hj|hj
    · rw [hj, sub_self, mul_zero, mul_zero]
    · rw [hj]
  rw [dotProduct_sub, dotProduct_sub, h.dot hc hc, h.dot hc .one,
    h.dot .one hc, h.dot .one .one] at e
  have hd : d = 1 := by
    apply mul_right_cancel₀ h.nz
    linear_combination -e
  have same : C = 1 := funext fun j => (values j).elim id (fun eq => eq.trans hd)
  rw [same] at hc
  have eq := (h.dot hc .one).symm.trans (h.dot .one .one)
  exact h.nz (by linear_combination eq)

variable [CharP F 3]

private theorem cube_one {c : F} (e : c * c * c = 1) : c = 1 := by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  by_contra ne
  apply pow_ne_zero 3 (sub_ne_zero.mpr ne)
  linear_combination e + (c - c^2) * h3

/-- On the support of a nonzero difference A - B, the reciprocal
difference fixes C. Off that support all three entries equal one. -/
private theorem pair_equal (h : Profile X Y Z q) {A B C : ι → F}
    (ha : Tag X Y Z A 1) (hb : Tag X Y Z B 1) (hc : Tag X Y Z C 1)
    (ia : Tag X Y Z A⁻¹ (-1)) (ib : Tag X Y Z B⁻¹ (-1))
    (hp : ∀ i, A i * B i * C i = 1) : A = B := by
  funext i
  by_contra hi
  apply no_two_values h hc (C i)
  intro j
  by_cases hj : A j = B j
  · left
    have eq := minor h ha hb ha hc i j
    rw [sub_eq_zero.mpr hj, zero_mul] at eq
    have ac := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hi))
    have p := hp j
    rw [← hj, ac] at p
    exact cube_one p
  · right
    have inv (k : ι) : A⁻¹ k - B⁻¹ k = -(A k - B k) * C k := by
      have ax : (A k)⁻¹ = B k * C k :=
        inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, hp k])
      have bx : (B k)⁻¹ = A k * C k :=
        inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, mul_comm (B k), hp k])
      rw [Pi.inv_apply, Pi.inv_apply, ax, bx]
      ring
    have eq := minor h ha hb ia ib i j
    rw [inv, inv] at eq
    apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hi) (sub_ne_zero.mpr hj))
    linear_combination -eq

/-- Five unit tails cannot satisfy the ternary endpoint moments. -/
theorem no_finite {F ι : Type} [Field F] [CharP F 3] [Fintype ι] {X Y Z : ι → F} {q : F}
    (n : Fintype.card ι = 5) (hq : q^2 = -1)
    (prod : ∀ i, X i * Y i * Z i = 1)
    (m : ∀ {A B : ι → F} {a b : F}, Tag X Y Z A a → Tag X Y Z B b →
      A ⬝ᵥ B = -1 + q * (a+b)) : False := by
  have nz : q ≠ 0 := by
    intro e
    rw [e, sq, zero_mul] at hq
    exact neg_ne_zero.mpr one_ne_zero hq.symm
  have h : Profile X Y Z q := ⟨n.le, nz, m⟩
  have xy := pair_equal h .x .y .z .ix .iy prod
  have yz := pair_equal h .y .z .x .iy .iz
    (fun i => by rw [mul_comm _ (X i), ← mul_assoc, prod])
  apply no_two_values h .x 1
  intro i
  left
  have p := prod i
  rw [← yz, ← xy] at p
  exact cube_one p

end Sic4.Ternary
