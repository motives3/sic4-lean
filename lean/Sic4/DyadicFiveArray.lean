import Sic4.DyadicFiveMinor
import Sic4.DyadicFiveData
import Mathlib.Tactic.LinearCombination

/-! Recovering the marked quotient with its opposite entries. -/
namespace Sic4.Dyadic
open Matrix
variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K] [CharZero K]

def markedArray (T : Matrix (Fin 16) (Fin 16) K) (q : K) (i : Fin 16) :
    Matrix (Fin 16) (Fin 16) K :=
  Matrix.of fun k x => if k=i ∨ x=i then 0 else edge T q k i x - 1

omit [CharZero K] in
theorem marked_diag (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q^2=5)
    (diag : ∀ i, T i i = q) (opp : ∀ i j, i ≠ j → T i j*T j i=1)
    (i x : Fin 16) (xi : x ≠ i) : markedArray T q i x x = 4 := by
  simp only [markedArray,of_apply,xi,or_self,if_false,edge,diag]
  linear_combination q^2 * opp x i xi + sq

omit [CharZero K] in
theorem marked_opposite (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q^2=5)
    (opp : ∀ i j, i ≠ j → T i j*T j i=1)
    (i k x : Fin 16) (ki : k ≠ i) (xi : x ≠ i) (kx : k ≠ x) :
    let H := markedArray T q i
    H k x + H x k + H k x * H x k = 4 := by
  simp only [markedArray,of_apply,ki,xi,or_self,if_false,edge]
  linear_combination q^2 * T x k * T k x * T i k * T k i * opp i x xi.symm
    + q^2 * T i k * T k i * opp k x kx + q^2 * opp i k ki.symm + sq

omit [IsDomain R] [NeZero (2:R)] [CharZero K] [CharP F 2] in
theorem marked_columns (φ : R →+* F) (f : R →+* K)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (i k : Fin 16) (ki : k ≠ i)
    (a b : Fin 16 → R)
    (ha : ∀ x, f (a x) = edge T q k i x) (hb : ∀ x, f (b x) = edge T q i k x)
    (ai : φ (a i) = 1) (bi : φ (b i) = 1) :
    ∀ x, ∃ d e : R, markedArray T q i k x = f d ∧ markedArray T q i x k = f e ∧
      φ d = φ (a x) - 1 ∧ φ e = φ (b x) - 1 := by
  intro x
  by_cases xi : x=i
  · subst x
    exact ⟨0,0,by simp [markedArray],by simp [markedArray],
      by rw [map_zero,ai,sub_self],by rw [map_zero,bi,sub_self]⟩
  refine ⟨a x - 1,b x - 1,?_,?_,by rw [map_sub,map_one],by rw [map_sub,map_one]⟩
  · simp [markedArray,ki,xi,ha]
  · simp only [markedArray,of_apply,xi,ki,or_self,if_false,map_sub,hb,map_one,edge]
    ring

omit [CharP F 2] [CharZero K] in
theorem marked_internal (φ : R →+* F) (ker : ∀ x, φ x = 0 → (2:R) ∣ x)
    (f : R →+* K) (inj : Function.Injective f)
    (T : Matrix (Fin 16) (Fin 16) K) (q : K) (sq : q^2=5)
    (diag : ∀ i, T i i = q) (opp : ∀ i j, i ≠ j → T i j*T j i=1)
    (i : Fin 16) (l : Fin 5 → Fin 16) (el : Function.Injective l)
    (li : ∀ k, l k ≠ i) (lift : ∀ k x, ∃ d, markedArray T q i (l k) (l x) = f d ∧ φ d = 0) :
    ∃ G : Fin 5 → Fin 5 → R, (∀ a b, markedArray T q i (l a) (l b) = f (2*G a b)) ∧
      (∀ a, G a a = 2) ∧ (∀ a b, a ≠ b → G a b + G b a + 2*G a b*G b a = 2) := by
  have lg (k x : Fin 5) : ∃ t : R, markedArray T q i (l k) (l x) = f (2*t) := by
    obtain ⟨d,hd,od⟩ := lift k x
    obtain ⟨t,ht⟩ := ker _ od
    exact ⟨t,hd.trans (congrArg f ht)⟩
  choose G hg using lg
  refine ⟨G,hg,?_,?_⟩
  · intro a
    apply mul_left_cancel₀ (NeZero.ne (2:R))
    apply inj
    rw [← hg,marked_diag T q sq diag opp i _ (li a),map_mul,map_ofNat]
    ring
  · intro a b ab
    apply mul_left_cancel₀ (NeZero.ne (2:R))
    apply inj
    have e := marked_opposite T q sq opp i _ _ (li a) (li b) (el.ne ab)
    dsimp only at e
    rw [hg,hg] at e
    simp only [map_mul,map_add,map_ofNat] at e ⊢
    linear_combination e

end Sic4.Dyadic
