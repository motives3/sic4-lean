import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Five or fewer finite tails at a Fourier triple.
All scalar products are bilinear. The arguments work over any field
of characteristic zero and do not require a choice of complex conjugation. -/

namespace Sic4.FourierFinite
open Matrix
open scoped Matrix

variable {K ι : Type*} [Field K]

/-- The first coordinate is evaluation on the actual tails. The second
is evaluation at the marked Fourier point. All seven characters have
value one at the other marked point. -/
inductive Character (X Y Z : ι → K) (e : K) : (ι → K) → K → Prop where
  | one : Character X Y Z e 1 1
  | x : Character X Y Z e X e
  | y : Character X Y Z e Y e
  | z : Character X Y Z e Z e
  | ix : Character X Y Z e X⁻¹ e⁻¹
  | iy : Character X Y Z e Y⁻¹ e⁻¹
  | iz : Character X Y Z e Z⁻¹ e⁻¹

variable [Fintype ι]

/-- The two-point formula restricted to products of the seven characters. -/
def Moments (X Y Z : ι → K) (e c d : K) : Prop :=
  ∀ {U V : ι → K} {u v : K}, Character X Y Z e U u → Character X Y Z e V v →
    U ⬝ᵥ V = c + d * u * v

omit [Fintype ι] in
private theorem independent_pair {U V : ι → K} {i j : ι} (h : U i * V j ≠ U j * V i)
    {x y : K} (he : x • U + y • V = 0) : x = 0 ∧ y = 0 := by
  have eq (k : ι) : x * U k + y * V k = 0 := congrFun he k
  have det := sub_ne_zero.mpr h
  constructor
  · apply (mul_eq_zero.mp (show x * (U i * V j - U j * V i) = 0 by
      linear_combination V j * eq i - V i * eq j)).resolve_right det
  · apply (mul_eq_zero.mp (show y * (U i * V j - U j * V i) = 0 by
      linear_combination U i * eq j - U j * eq i)).resolve_right det

/-- Two independent vectors in the radical, in addition to a
nondegenerate pair, would give a rank-four matrix annihilating the
transpose of a rank-two matrix. This requires at least six coordinates. -/
theorem radical_minor (hn : Fintype.card ι ≤ 5) {A B U V : ι → K}
    (hg : (A ⬝ᵥ A) * (B ⬝ᵥ B) ≠ (A ⬝ᵥ B) * (B ⬝ᵥ A))
    (hua : U ⬝ᵥ A = 0) (hub : U ⬝ᵥ B = 0)
    (hva : V ⬝ᵥ A = 0) (hvb : V ⬝ᵥ B = 0)
    (huu : U ⬝ᵥ U = 0) (huv : U ⬝ᵥ V = 0)
    (hvu : V ⬝ᵥ U = 0) (hvv : V ⬝ᵥ V = 0) (i j : ι) :
    U i * V j = U j * V i := by
  by_contra h
  let M : Matrix (Fin 4) ι K := Matrix.of ![A, B, U, V]
  let N : Matrix (Fin 2) ι K := Matrix.of ![U, V]
  have hi : LinearIndependent K N.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw k
    rw [Fin.sum_univ_two] at hw
    have he : w 0 • U + w 1 • V = 0 := hw
    obtain ⟨h0,h1⟩ := independent_pair h he
    fin_cases k
    · exact h0
    · exact h1
  have hm : LinearIndependent K M.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw k
    rw [Fin.sum_univ_four] at hw
    have he : w 0 • A + w 1 • B + w 2 • U + w 3 • V = 0 := hw
    have ha := congrArg (fun W => W ⬝ᵥ A) he
    have hb := congrArg (fun W => W ⬝ᵥ B) he
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct,
      hua, hva, mul_zero, add_zero] at ha
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct,
      hub, hvb, mul_zero, add_zero] at hb
    have h0 : w 0 = 0 := by
      apply (mul_eq_zero.mp (show w 0 * ((A ⬝ᵥ A) * (B ⬝ᵥ B) -
        (A ⬝ᵥ B) * (B ⬝ᵥ A)) = 0 by
          linear_combination (B ⬝ᵥ B) * ha - (B ⬝ᵥ A) * hb)).resolve_right (sub_ne_zero.mpr hg)
    have h1 : w 1 = 0 := by
      apply (mul_eq_zero.mp (show w 1 * ((A ⬝ᵥ A) * (B ⬝ᵥ B) -
        (A ⬝ᵥ B) * (B ⬝ᵥ A)) = 0 by
          linear_combination (A ⬝ᵥ A) * hb - (A ⬝ᵥ B) * ha)).resolve_right (sub_ne_zero.mpr hg)
    rw [h0, h1, zero_smul, zero_smul, zero_add, zero_add] at he
    obtain ⟨h2,h3⟩ := independent_pair h he
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hzero : N * Mᵀ = 0 := by
    ext x y
    change (N x) ⬝ᵥ (M y) = 0
    fin_cases x <;> fin_cases y <;>
      first | exact hua | exact hub | exact huu | exact huv |
        exact hva | exact hvb | exact hvu | exact hvv
  have hdim := Matrix.rank_add_rank_le_card_of_mul_eq_zero hzero
  rw [Matrix.rank_transpose, hi.rank_matrix, hm.rank_matrix, Fintype.card_fin,
    Fintype.card_fin] at hdim
  omega

variable {X Y Z : ι → K} {e c d : K}

private structure Profile (X Y Z : ι → K) (e c d : K) : Prop where
  small : Fintype.card ι ≤ 5
  distinct : e ≠ 1
  left : c ≠ 0
  right : d ≠ 0
  moments : Moments X Y Z e c d

omit [Fintype ι] in
private def Forward (X Y Z : ι → K) (e : K) (A : ι → K) : Prop :=
  Character X Y Z e A e ∧ Character X Y Z e A⁻¹ e⁻¹

private theorem orthogonal (h : Profile X Y Z e c d)
    {A B C : ι → K} {a b : K}
    (ha : Character X Y Z e A a) (hb : Character X Y Z e B a)
    (hc : Character X Y Z e C b) : (A - B) ⬝ᵥ C = 0 := by
  rw [sub_dotProduct, h.moments ha hc, h.moments hb hc, sub_self]

/-- Differences of characters with equal marked values span at most a line. -/
private theorem difference_minor (h : Profile X Y Z e c d)
    {A B C D : ι → K} {a b : K}
    (ha : Character X Y Z e A a) (hb : Character X Y Z e B a)
    (hc : Character X Y Z e C b) (hd : Character X Y Z e D b) (i j : ι) :
    (A i - B i) * (C j - D j) = (A j - B j) * (C i - D i) := by
  have hg : ((1 : ι → K) ⬝ᵥ 1) * (X ⬝ᵥ X) ≠
      ((1 : ι → K) ⬝ᵥ X) * (X ⬝ᵥ 1) := by
    rw [h.moments .one .one, h.moments .x .x, h.moments .one .x, h.moments .x .one]
    apply sub_ne_zero.mp
    convert mul_ne_zero (mul_ne_zero h.left h.right)
      (pow_ne_zero 2 (sub_ne_zero.mpr h.distinct)) using 1
    ring
  have hs {P Q L M : ι → K} {x y : K}
      (p : Character X Y Z e P x) (q : Character X Y Z e Q x)
      (l : Character X Y Z e L y) (m : Character X Y Z e M y) :
      (P - Q) ⬝ᵥ (L - M) = 0 := by
    rw [dotProduct_sub, orthogonal h p q l, orthogonal h p q m, sub_self]
  exact radical_minor h.small hg (orthogonal h ha hb .one) (orthogonal h ha hb .x)
    (orthogonal h hc hd .one) (orthogonal h hc hd .x) (hs ha hb ha hb) (hs ha hb hc hd)
    (hs hc hd ha hb) (hs hc hd hc hd) i j

/-- A nonzero difference and its reciprocal difference determine the
third coordinate throughout their common support. -/
private theorem third_constant (h : Profile X Y Z e c d)
    {A B C : ι → K} (ha : Forward X Y Z e A) (hb : Forward X Y Z e B)
    (hp : ∀ i, A i * B i * C i = 1) {i j : ι}
    (hi : A i ≠ B i) (hj : A j ≠ B j) : C i = C j := by
  have inv (k : ι) : A⁻¹ k - B⁻¹ k = -(A k - B k) * C k := by
    have ax : (A k)⁻¹ = B k * C k :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, hp k])
    have bx : (B k)⁻¹ = A k * C k :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, mul_comm (B k), hp k])
    rw [Pi.inv_apply, Pi.inv_apply, ax, bx]
    ring
  have g := difference_minor h ha.1 hb.1 ha.2 hb.2 i j
  rw [inv, inv] at g
  apply mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hi) (sub_ne_zero.mpr hj))
  linear_combination g

/-- If A differs from B and C at the chosen point, it differs from
both at every point of the support. All three coordinates are then fixed. -/
private theorem fixed_on_support (h : Profile X Y Z e c d)
    {A B C : ι → K} (ha : Forward X Y Z e A) (hb : Forward X Y Z e B)
    (hc : Forward X Y Z e C) (hp : ∀ i, A i * B i * C i = 1)
    {i j : ι} (hi : A i ≠ B i) (hj : A j ≠ B j) (hi' : A i ≠ C i) :
    A i - B i = A j - B j := by
  have hj' : A j ≠ C j := by
    have g := difference_minor h ha.1 hb.1 ha.1 hc.1 i j
    intro he
    rw [sub_eq_zero.mpr he, mul_zero] at g
    exact mul_ne_zero (sub_ne_zero.mpr hj) (sub_ne_zero.mpr hi') g.symm
  have ec := third_constant h ha hb hp hi hj
  have eb := third_constant h ha hc (C := B) (fun k => by rw [mul_right_comm, hp]) hi' hj'
  have ea : A i = A j := by
    have nz : B i * C i ≠ 0 := right_ne_zero_of_mul (show A i * (B i * C i) ≠ 0 by
      rw [← mul_assoc, hp, ne_eq]
      exact one_ne_zero)
    apply mul_right_cancel₀ nz
    rw [← mul_assoc, hp, eb, ec, ← mul_assoc, hp]
  rw [ea, eb]

variable [CharZero K]

private theorem pair_equal (h : Profile X Y Z e c d)
    {A B C : ι → K} (ha : Forward X Y Z e A) (hb : Forward X Y Z e B)
    (hc : Forward X Y Z e C) (hp : ∀ i, A i * B i * C i = 1) : A = B := by
  classical
  funext i
  by_contra hi
  have const_diff (j : ι) (hj : A j ≠ B j) : A i - B i = A j - B j := by
    by_cases hne : A i = C i
    · have hbc : B i ≠ C i := fun e => hi (hne.trans e.symm)
      have hswap (k : ι) : B k * A k * C k = 1 := by rw [mul_comm (B k), hp]
      have eq := fixed_on_support h hb ha hc hswap (Ne.symm hi) (Ne.symm hj) hbc
      linear_combination -eq
    · exact fixed_on_support h ha hb hc hp hi hj hne
  let s := Finset.univ.filter fun k => A k ≠ B k
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hsum : ∑ j ∈ s, (A i - B i) = 0 := by
    calc
      _ = ∑ j ∈ s, (A j - B j) :=
        Finset.sum_congr rfl fun j hj => const_diff j (Finset.mem_filter.mp hj).2
      _ = ∑ j, (A j - B j) := by
        apply Finset.sum_subset (Finset.subset_univ s)
        intro j hj hj'
        exact sub_eq_zero.mpr (by_contra fun hne => hj' (Finset.mem_filter.mpr ⟨hj,hne⟩))
      _ = 0 := by simpa only [dotProduct, Pi.sub_apply, Pi.one_apply, mul_one]
                    using orthogonal h ha.1 hb.1 .one
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne')
    (sub_ne_zero.mpr hi) hsum

/-- In the range of at most five finite tails, the three cyclic ratios
agree at every label. -/
theorem equal_coordinates (hn : Fintype.card ι ≤ 5) (he : e^2 + e + 1 = 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hp : ∀ i, X i * Y i * Z i = 1)
    (hm : Moments X Y Z e c d) : X = Y ∧ Y = Z := by
  have hne : e ≠ 1 := by
    intro h1
    rw [h1] at he
    norm_num at he
  have h : Profile X Y Z e c d := ⟨hn, hne, hc, hd, hm⟩
  have hx : Forward X Y Z e X := ⟨.x, .ix⟩
  have hy : Forward X Y Z e Y := ⟨.y, .iy⟩
  have hz : Forward X Y Z e Z := ⟨.z, .iz⟩
  exact ⟨pair_equal h hx hy hz hp,
    pair_equal h hy hz hx (fun i => by rw [mul_comm _ (X i), ← mul_assoc, hp])⟩

/-- The polynomial `1 + t + t²` separates the first Fourier point from
the other two cube roots. Its sum reads off the weight as a count. -/
theorem weight_count (hn : Fintype.card ι ≤ 5) (he : e^2 + e + 1 = 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hp : ∀ i, X i * Y i * Z i = 1)
    (hm : Moments X Y Z e c d) : ∃ n : ℕ, n ≤ Fintype.card ι ∧ c = (n : K) := by
  classical
  obtain ⟨hxy,hyz⟩ := equal_coordinates hn he hc hd hp hm
  have hval (i : ι) :
      1 + X i + X i * X i = if X i = 1 then 3 else 0 := by
    split
    · rename_i h1
      rw [h1]
      ring
    · rename_i h1
      have hf := hp i
      rw [← hyz, ← hxy] at hf
      exact (mul_eq_zero.mp (show (X i - 1) * (1 + X i + X i * X i) = 0 by
        linear_combination hf)).resolve_left (sub_ne_zero.mpr h1)
  have ht := hm .one .one
  have hx := hm .one .x
  have hxx := hm .x .x
  simp only [dotProduct, Pi.one_apply, mul_one, one_mul] at ht hx hxx
  have hs : ∑ i, (1 + X i + X i * X i) = 3 * c := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ht, hx, hxx]
    linear_combination d * he
  let s := Finset.univ.filter fun i => X i = 1
  refine ⟨s.card, Finset.card_le_univ _, ?_⟩
  have eq : (s.card : K) * 3 = 3 * c := by
    simp only [hval] at hs
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hs
    exact hs
  apply mul_left_cancel₀ (by norm_num : (3 : K) ≠ 0)
  exact eq.symm.trans (mul_comm _ _)

end Sic4.FourierFinite
