import Sic4.FourierAdjacent

/-! Local data of one complete critical class, in a common diagonal gauge. -/
noncomputable section
namespace Sic4.PoleClass
open IsLocalRing FourierTail
variable {K I J : Type} [Field K] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} {δ : K}

structure Part (R : Reciprocal K (1/5)) (V : ValuationSubring K) (δ : K) (I : Type)
    [Fintype I] where
  label : I ↪ Label
  r : I → ResidueField V
  v : I → ResidueField V
  rn : ∀ i, r i ≠ 0
  vn : ∀ i, v i ≠ 0
  small : ∀ i j, Reduces V (δ * R.gram (label i) (label j)) 0
  size : 3 ≤ Fintype.card I
  first : ∑ i, r i * v i = 0
  second : ∑ i, (r i * v i)^2 = 0

variable [Fintype I] [Fintype J]

structure Connect (A : Part R V δ I) (B : Part R V δ J) : Prop where
  dis : ∀ i j, A.label i ≠ B.label j
  red : ∀ i j, Reduces V (δ * R.gram (A.label i) (B.label j)) (A.r i * B.v j)

def Good (A : Part R V δ I) : Prop :=
  Fintype.card I = 3 ∧ ∃ H : I → I → ResidueField V,
    (∀ i j, Reduces V (R.gram (A.label i) (A.label j)) (H i j)) ∧
    (∀ i, H i i = 1) ∧ (∀ i j, i ≠ j → H i j * H j i = 1/5) ∧
    ∀ i i' j j', H i j*A.r i'*A.v j' - H i j'*A.r i'*A.v j -
      H i' j*A.r i*A.v j' + H i' j'*A.r i*A.v j = 0

end Sic4.PoleClass
