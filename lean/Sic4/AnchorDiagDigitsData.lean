import Sic4.AnchorDiagDigitsDataA
import Sic4.AnchorDiagDigitsDataB

/-! # Fixed-point matrices for the diagonal separation estimate -/

namespace Sic4.Anchor.DiagDigits

def lane (x : ℕ) (k : Fin 539) : ℤ :=
  (((x >>> (96 * k.val)) % 2^96 : ℕ) : ℤ) - 2^40

def A : Matrix (Fin 637) (Fin 539) ℤ :=
  Matrix.of fun i k => lane (aRow i) k

def B : Matrix (Fin 539) (Fin 637) ℤ :=
  Matrix.of fun k i => lane (bCol i) k

end Sic4.Anchor.DiagDigits
