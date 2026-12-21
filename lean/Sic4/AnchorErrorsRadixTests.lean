import Sic4.AnchorErrorsCached

/-! Small regression checks for signed coefficients and carries. -/
namespace Sic4.Anchor.Elim.Radix.Tests
open Round

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Two unequal sparse terms can have the same packed code. The
absolute-mass comparison rejects exactly this unsafe test. -/
theorem carry_rejected :
    code 8 [(0,256),(1,-1)] = 0 ∧
    zeroTest 8 (quick 8 [(0,256),(1,-1)]) = false := by decide +kernel

theorem wide_positive :
    zeroTest 512 (quick 512 [(0,2^300),(11,1234),(0,-2^300),(11,-1234)]) = true := by
  decide +kernel

theorem wide_negative :
    zeroTest 1024 (quick 1024 [(5,2^900),(0,-23),(5,-2^900),(0,23)]) = true := by
  decide +kernel

def initial : Bool → Sparse ℕ
  | false => [(12395,1),(3,-5)]
  | true => [(31,1),(3,-10)]

def oneStep : Tape ℕ Bool 1 where
  rows := fun _ => [(12395,2),(31,-1)]
  steps := fun _ => ⟨1,[(.inl false,-2),(.inl true,1)]⟩

def cache (j : Bool ⊕ Fin 1) := quick 256 (oneStep.allRows initial j)

theorem cached (j : Bool ⊕ Fin 1) : cache j = pack 256 (oneStep.allRows initial j) :=
  quick_eq _ _

theorem elimination : oneStep.valid initial :=
  valid_sound 256 oneStep initial cache cached (by decide +kernel)

def indices : List (Fin 1 × ℕ) := [(0,3)]

def target (z : ℤ) : Row (Fin 1) := ⟨5,2,fun _ => z⟩

def relation : Recipe (Bool ⊕ Fin 1) := ⟨1,[(.inr 0,-1),(.inl true,-1)]⟩

theorem cached_query :
    checkEntry (oneStep.allRows initial) indices [(12395,1)] (target 10) relation = true :=
  checkQuery_sound 256 cached indices _ _ _ (by decide +kernel)

theorem wrong_numerator :
    checkQuery 256 cache indices [(12395,1)] (target 11) relation = false := by
  decide +kernel

theorem zero_factor :
    test 256 cache (quick 256 [(12395,1)]) ⟨0,[]⟩ = false := by
  decide +kernel

end Sic4.Anchor.Elim.Radix.Tests
