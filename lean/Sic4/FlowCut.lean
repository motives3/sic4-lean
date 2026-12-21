import Sic4.FlowRange
import Sic4.FlowCaps
import Sic4.FlowDiamond
import Sic4.FlowPairing

/-! The interface between the geometric counts and the shortened moment test. -/
noncomputable section
namespace Sic4.Flow
open Finset Sic4.SIC
open scoped Classical

/-- Constraints on a shortest distinguishing monomial according to the
size of the first ordered configuration with asymmetric multiplicities. -/
inductive Profile : ℕ → Prop
  | four (n m l : ℕ) (mn : m ≤ n) (lm : l ≤ m) (pos : 1 ≤ l)
      (cap : n ≤ 560) (box : (n+1)*(m+1)*(l+1) ≤ 87360)
      (aux : ∀ r : ℕ, r ≤ l → r < m → 2*(n+m-r)*(m-r)*(r+1) ≤ 87360) :
      Profile (n+m+l)
  | five (n m R : ℕ) (mn : m ≤ n) (tail : R ≤ 4*m)
      (cap : n ≤ 338) (box : (n+1)*(m+1)*(R+1) ≤ 1048320)
      (aux : ∀ r : ℕ, r ≤ R → r < m → 2*(n+m-r)*(m-r)*(r+1) ≤ 1048320)
      (pair : 2*(n+m)*m ≤ 408720) : Profile (n+m+R)
  | six (n m l R : ℕ) (mn : m ≤ n) (lm : l ≤ m) (tail : R ≤ 7*l)
      (cap : n ≤ 280) (box : (n+1)*(m+1)*(l+1)*(R+1) ≤ 11531520)
      (pair : 2*(m+l)*l ≤ 43680) : Profile (n+m+l+R)

theorem profile_length {d : ℕ} (h : Profile d) : d ≤ 653 := by
  cases h with
  | four n m l mn lm pos cap box aux =>
    exact (cap_four n m l mn lm pos cap box aux).trans (by decide)
  | five n m R mn tail cap box aux pair =>
    exact cap_five n m R mn tail cap box aux pair
  | six n m l R mn lm tail cap box pair =>
    exact (cap_six n m l R mn lm tail cap box pair).trans (by decide)

/-- The construction of this witness from an asymmetric ordered deck is
a separate geometric and interpolation argument. -/
def profiles (S : SIC) : Prop :=
  ¬ realTest S → ∃ B : Finset Label, B.card = 6 ∧ ∃ a ∈ B, ∃ w,
    small B a w ∧ Profile w.length ∧ moment S B a w ≠ star (moment S B a w)

def middle (S : SIC) : Prop :=
  ∀ B : Finset Label, B.card = 6 → ∀ a ∈ B, ∀ w, small B a w →
    7 ≤ w.length → w.length ≤ 653 → moment S B a w = star (moment S B a w)

theorem cut_iff (S : SIC) (fs : S.FullSpark4) (base : low S) (shape : profiles S) :
    middle S ↔ S.IsStandard := by
  refine ⟨fun h => (real_iff_standard S fs).mp ?_,fun h B sz a ha w sw _ _ =>
    (real_iff_standard S fs).mpr h B sz a ha w sw⟩
  by_contra asym
  obtain ⟨B,sz,a,ha,w,sw,p,ne⟩ := shape asym
  have large := Nat.lt_of_not_ge (fun le => ne (base B sz a ha w sw le))
  exact ne (h B sz a ha w sw large (profile_length p))

end Sic4.Flow
