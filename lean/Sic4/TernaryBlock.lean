import Sic4.FourierPair

/-! Normalized three-label blocks in residue characteristic three. -/

namespace Sic4.Ternary

open FourierPair Matrix

variable {F : Type} [Field F]

def H (q : F) (i j : Fin 3) : F :=
  1 + q * ((i.val : F) - (j.val : F))

def pair (q : Bool → F) (h : F) : Matrix Idx Idx F :=
  Matrix.of fun i j =>
    if i.1 = j.1 then H (q i.1) i.2 j.2 else FourierPair.cross h i.1

end Sic4.Ternary
