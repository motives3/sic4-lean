import Sic4.ExampleWeyl

/-! Fourier coordinates for the translation action on the standard orbit. -/
namespace Sic4.Walsh

abbrev Site := Fin 4 × Fin 4

def phaseChar {F : Type} [Field F] (i : F) (k u : Site) :=
  i ^ (k.1.val * u.1.val + k.2.val * u.2.val)

end Sic4.Walsh
