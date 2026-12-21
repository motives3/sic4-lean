import Sic4.Example

/-! Walsh coordinates over a field. In the first factor the sign of
the imaginary unit is reversed, with the amplitude unchanged. -/
noncomputable section
namespace Sic4.Walsh
open Matrix
open scoped Matrix

variable {F : Type} [Field F]

def modelSeed (t i : F) (u : Fin 4) : Fin 4 → F :=
  ![![t, 1, 1, 1], ![i, t, 1, -i],
    ![i, i, t, -1], ![i, 1, -i, t]] u

def modelSign (F : Type) [Field F] (p : Fin 2) : F := if p = 0 then 1 else -1

def modelRay (t i : F) (u : Label) : Fin 4 → F :=
  let v := modelSeed t i (decode u).1
  let a := modelSign F (decode u).2.1
  let b := modelSign F (decode u).2.2
  ![v 0, a * v 1, b * v 2, (a * b) * v 3]

def modelGram (t i : F) : Matrix Label Label F := Matrix.of fun u v =>
  (modelRay t (-i) u ⬝ᵥ modelRay t i v) / (t^2 + 3)

def modelChart (t i : F) (a : Label) : Matrix Label Label F := Matrix.of fun u v =>
  modelGram t i a u * modelGram t i u v / modelGram t i a v

end Sic4.Walsh
