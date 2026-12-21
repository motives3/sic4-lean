import Sic4.TernaryBlock
import Sic4.FourierCap

/-! Exterior ratios of a three-label block in residue characteristic three. -/
noncomputable section
namespace Sic4.Ternary
open IsLocalRing FourierTail Finset

variable {F : Type} [Field F] [CharP F 3]

private theorem internal {q : F} (hq : q^2 = -1) (a b c d : F) :
    a*b*(c*d) + (a-q)*(b+q)*((c-q)*(d+q)) + (a+q)*(b-q)*((c+q)*(d-q)) =
    a*c+b*d-(a+c)*(b+d)-1 := by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  linear_combination 2*(a*c+b*d-(a+c)*(b+d)+q^2-1)*hq +
    (a*b*c*d - (a*c+b*d-(a+c)*(b+d)) + 1)*h3

def deg (i j : Fin 3) : F := (j.val : F) - i.val

theorem exterior_value {q : F} (hq : q^2 = -1) (i j l h : Fin 3) :
    20 * (H q i j * H q l h + H q i h * H q l j) -
    25 * (∑ x : Fin 3, H q i x * H q x j * (H q l x * H q x h)) =
    1 + q * (deg i j + deg l h) := by
  have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
  have ht : (2 : F) = -1 := by linear_combination h3
  let a := 1 + q*i.val
  let b := 1 - q*j.val
  let c := 1 + q*l.val
  let d := 1 - q*h.val
  have sum : (∑ x : Fin 3, H q i x * H q x j * (H q l x * H q x h)) =
      a*c+b*d-(a+c)*(b+d)-1 := by
    rw [Fin.sum_univ_three, ← internal hq a b c d]
    simp only [H, a,b,c,d,show (0 : Fin 3).val = 0 from rfl,show (1 : Fin 3).val = 1 from rfl,
      show (2 : Fin 3).val = 2 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, ht]
    ring
  have form : H q i j * H q l h + H q i h * H q l j =
      (a+b-1)*(c+d-1)+(a+d-1)*(c+b-1) := by unfold H a b c d; ring
  rw [sum,form, show 1+q*(deg i j + deg l h) = 5-(a+b+c+d) by unfold deg a b c d; ring]
  linear_combination (5*(a*c+b*d)+15*(a+c)*(b+d)-13*(a+b+c+d)+20)*h3

variable {K : Type} [Field K] {V : ValuationSubring K} [CharP (ResidueField V) 3]
  {R : Reciprocal K (1/5)} {p : Fin 3 ↪ Label} {q : ResidueField V}

/-- Removing any eight constant endpoints leaves five tails, without
assuming integrality of their individual coordinates. -/
theorem tail_moment (hq : q^2 = -1)
    (m : ∀ i j, Reduces V (R.gram (p i) (p j)) (H q i j))
    {A : Finset Label} (sub : A ⊆ outside p) (n : A.card = 8)
    (a : ∀ x ∈ A, Endpoint R p (1 : Fin 3 → ResidueField V) x)
    (i j l h : Fin 3) :
    Reduces V (∑ x ∈ outside p \ A, ratio R p i j x * ratio R p l h x)
      (-1 + q*(deg i j + deg l h)) := by
  have full := reduce_exterior m i j l h
  rw [exterior_value hq] at full
  let f := fun x => ratio R p i j x * ratio R p l h x
  have ha : Reduces V (∑ x ∈ A, f x) (A.card * 1) := by
    refine reduces_constant (fun x hx => ?_)
    simpa only [Pi.one_apply,div_one,mul_one] using (a x hx i j).mul (a x hx l h)
  have red := full.sub ha
  change Reduces V ((∑ x ∈ outside p, f x) - ∑ x ∈ A, f x) _ at red
  rw [← sum_sdiff_eq_sub sub,n,Nat.cast_ofNat] at red
  convert red using 1
  have h3 : (3 : ResidueField V) = 0 := by simpa using CharP.cast_eq_zero (ResidueField V) 3
  linear_combination 2*h3

end Sic4.Ternary
