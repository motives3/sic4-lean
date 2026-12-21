import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-! A marked quartet and three directed pole contacts. -/
namespace Sic4.Dyadic
open Matrix

/-- After dephasing at a, the other three labels of its quartet see
b,c,d with residue one. The forward contacts b to c, c to d and b to d
have respective denominators α,β,γ. The excess αβ/γ is divisible by four. -/
structure SevenData {R F K : Type} [CommRing R] [Field F] [Field K]
    (φ : R →+* F) (f : R →+* K) (T : Matrix (Fin 16) (Fin 16) K) (q : R) where
  a : Fin 16
  e : Fin 3 → Fin 16
  z : Fin 3 → Fin 16
  ie : Function.Injective e
  iz : Function.Injective z
  apart : ∀ i j, e i ≠ z j
  me : ∀ i, T a (e i) = 1 ∧ T (e i) a = 1
  mz : ∀ i, T a (z i) = 1 ∧ T (z i) a = 1
  sq : q ^ 2 = 5
  unity : φ q = 1
  diag : ∀ i, T i i = f q
  opp : ∀ i j, i ≠ j → T i j * T j i = 1
  contact : ∀ i j, ∃ t, f t = T (e i) (z j) ∧ φ t = 1
  α : R
  β : R
  γ : R
  δ : R
  vanish : φ α = 0 ∧ φ β = 0 ∧ φ γ = 0
  nz : f α ≠ 0 ∧ f β ≠ 0 ∧ f γ ≠ 0
  link : α * β = δ * γ
  deep : (4 : R) ∣ δ
  bc : ∃ t, f t = f α * T (z 0) (z 1) ∧ φ t ≠ 0
  cd : ∃ t, f t = f β * T (z 1) (z 2) ∧ φ t ≠ 0
  bd : ∃ t, f t = f γ * T (z 0) (z 2) ∧ φ t ≠ 0

/-- A rank-four obstruction with neither moment nor internal residue
hypotheses on the unmarked portion of the quartet. -/
def SevenExcluded : Prop :=
  ∀ {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)] [Field F]
    [CharP F 2] [Field K] (φ : R →+* F) (f : R →+* K),
    (∀ x, φ x = 0 → (2:R) ∣ x) → (∀ x, φ x ≠ 0 → IsUnit x) →
    Function.Injective f →
    ∀ (T : Matrix (Fin 16) (Fin 16) K) (q : R), T.rank ≤ 4 → SevenData φ f T q → False

variable {R F K : Type} [CommRing R] [IsDomain R] [NeZero (2:R)]
  [Field F] [CharP F 2] [Field K]
  {φ : R →+* F} {f : R →+* K} {T : Matrix (Fin 16) (Fin 16) K} {q : R}

omit [IsDomain R] [NeZero (2:R)] [CharP F 2] in
private theorem reverse_contact (φ : R →+* F) (f : R →+* K)
    (units : ∀ x, φ x ≠ 0 → IsUnit x)
    (a t : R) (u v : K) (nz : φ t ≠ 0) (front : f t = f a * u) (pr : u * v = 1) :
    ∃ b, f b = v ∧ φ t * φ b = φ a := by
  obtain ⟨z,hz⟩ := units t nz
  have inv : t * ↑(z⁻¹) = (1:R) := by rw [← hz]; simp
  refine ⟨a * ↑(z⁻¹), ?_, ?_⟩
  · have nt : f t ≠ 0 := left_ne_zero_of_mul_eq_one (show f t * f (↑(z⁻¹) : R) = 1 by rw [← map_mul,inv,map_one])
    apply mul_left_cancel₀ nt
    rw [← map_mul,mul_left_comm,inv,mul_one,front,mul_assoc,pr,mul_one]
  · rw [← map_mul,mul_left_comm,inv,mul_one]

omit [IsDomain R] [NeZero (2:R)] in
/-- Removing the mark preserves the pole numerators and gives unit
reverse entries. The residue of the reverse third contact is one. -/
theorem seven_contacts (h : SevenData φ f T q) (units : ∀ x, φ x ≠ 0 → IsUnit x)
    (i j : Fin 3) (ij : i ≠ j) (a : R) (van : φ a = 0)
    (input : ∃ t, f t = f a * T (h.z i) (h.z j) ∧ φ t ≠ 0) :
    (∃ x, f x = f a * (f q * T (h.z i) (h.z j) - 1) ∧ φ x ≠ 0) ∧
    (∃ y, f y = f q * T (h.z j) (h.z i) - 1 ∧ φ y = 1) := by
  obtain ⟨t,ht,tn⟩ := input
  obtain ⟨b,hb,hb'⟩ := reverse_contact φ f units a t _ _ tn ht
    (h.opp _ _ (fun e => ij (h.iz e)))
  have zero := (mul_eq_zero.mp (hb'.trans van)).resolve_left tn
  refine ⟨⟨q*t-a, ?_, ?_⟩, ⟨q*b-1, ?_, ?_⟩⟩
  · rw [map_sub,map_mul,ht]; ring
  · rwa [map_sub,map_mul,h.unity,van,one_mul,sub_zero]
  · rw [map_sub,map_mul,hb,map_one]
  · rw [map_sub,map_mul,zero,mul_zero,map_one,zero_sub]
    exact neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)

/-- The two divided contacts exist and agree modulo two. -/
theorem seven_first (h : SevenData φ f T q) (ker : ∀ x, φ x = 0 → (2:R) ∣ x)
    (units : ∀ x, φ x ≠ 0 → IsUnit x) (i j : Fin 3) :
    ∃ x y, f (2*x) = f q * T (h.e i) (h.z j) - 1 ∧
      f (2*y) = f q * T (h.z j) (h.e i) - 1 ∧ φ x = φ y := by
  obtain ⟨t,ht,ht'⟩ := h.contact i j
  obtain ⟨z,hz⟩ := units t (by rw [ht']; exact one_ne_zero)
  let b : R := ↑(z⁻¹)
  have inv : t * b = (1:R) := by rw [← hz]; simp [b]
  have hb : φ b = 1 := by
    have e := congrArg φ inv
    rwa [map_mul,ht',one_mul,map_one] at e
  have rev : f b = T (h.z j) (h.e i) := by
    have op := h.opp _ _ (h.apart i j)
    rw [← ht] at op
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one op)
    rw [← map_mul,inv,map_one,op]
  obtain ⟨x,hx⟩ := ker (q * t - 1) (by rw [map_sub,map_mul,h.unity,ht',map_one,one_mul,sub_self])
  obtain ⟨y,hy⟩ := ker (q * b - 1) (by rw [map_sub,map_mul,h.unity,hb,map_one,one_mul,sub_self])
  refine ⟨x,y, ?_, ?_, ?_⟩
  · rw [← hx,map_sub,map_mul,ht,map_one]
  · rw [← hy,map_sub,map_mul,rev,map_one]
  · have e : x + y + 2*x*y = 2 := by
      apply mul_left_cancel₀ (show (2 : R) ≠ 0 from two_ne_zero)
      linear_combination -(q*b) * hx - (2*x+1) * hy + q^2 * inv + h.sq
    have two : φ 2 = 0 := by
      rw [show (2:R)=1+1 by ring,map_add,map_one,CharTwo.add_self_eq_zero]
    have w := congrArg φ e
    simp only [map_add,map_mul,two,zero_mul,add_zero] at w
    linear_combination w - CharTwo.add_self_eq_zero (φ y)

end Sic4.Dyadic
