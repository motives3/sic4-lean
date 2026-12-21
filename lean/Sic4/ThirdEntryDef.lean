import Sic4.ThirdOrbit
import Sic4.ThirdPartition

/-! Entries of the sixteen ray projectors in a unitary eigenbasis of an
order-three symmetry. The first basis vector represents the fixed line. -/
noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

def entryRay (S : SIC) (B : Mat) (i : Label) : Mat := Bᴴ * S.P i * B

def eigen3 (w : ℂ) : Fin 4 → ℂ := ![1,1,w,w^2]

structure ThirdEntries (S : SIC) (W : Mat) (σ : Equiv.Perm Label) (a : Label)
    (B : Mat) (w : ℂ) : Prop where
  hermitian : ∀ x : Label, (S.entryRay B x)ᴴ = S.entryRay B x
  minor : ∀ (x : Label) (i j k l : Fin 4), S.entryRay B x i j * S.entryRay B x k l =
    S.entryRay B x i l * S.entryRay B x k j
  fixed : S.entryRay B a = Matrix.single 0 0 1
  first : ∀ x ∈ thirdReps σ, S.entryRay B x 0 0 = 1/5
  tr : ∀ x : Label, (S.entryRay B x).trace = 1
  pair : ∀ x y : Label, x ≠ y → (S.entryRay B x * S.entryRay B y).trace = 1/5
  moment : ∀ i j k l : Fin 4, eigen3 w i * eigen3 w k = eigen3 w j * eigen3 w l →
    3 * (∑ x ∈ thirdReps σ, S.entryRay B x i j * S.entryRay B x k l) +
    S.entryRay B a i j * S.entryRay B a k l = (4/5:ℂ) *
      ((if i=j then 1 else 0)*(if k=l then 1 else 0) +
       (if i=l then 1 else 0)*(if k=j then 1 else 0))
  phase : ∀ i : Label, S.phase W i =
    (Real.sqrt 5 : ℂ) * ∑ k, eigen3 w k * S.entryRay B i k k
  orbit : ∀ (i : Label) (j k : Fin 4), S.entryRay B (σ i) j k =
    eigen3 w j * star (eigen3 w k) * S.entryRay B i j k

end Sic4.SIC
