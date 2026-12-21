import Sic4.AnchorErrors

/-!
# Reading the two integer comparisons

The certificate stores a numerator for each rounded entry. Only the
entries inside the blocks are needed. Both triangles are counted.
-/

noncomputable section
namespace Sic4.Anchor.Round
open Finset

variable {β : Type*} {J : β → Type*} {κ : Type*}
  [Fintype β] [∀ b, Fintype (J b)]

def decode (M : ∀ b, J b → J b → κ → ℤ) (b : β) (i j : J b) (a : κ) : ℝ :=
  (M b i j a : ℝ) / 2^24

def intTrace (M : ∀ b, J b → J b → κ → ℤ) (a : κ) : ℤ :=
  ∑ b, ∑ i, M b i i a

def intGram (M : ∀ b, J b → J b → κ → ℤ) (a c : κ) : ℤ :=
  ∑ b, ∑ i, ∑ j, M b i j a * M b i j c

def traceNumerator [Fintype κ] (M : ∀ b, J b → J b → κ → ℤ) : ℤ :=
  ∑ a, intTrace M a ^ 2

def gramNumerator [Fintype κ] [DecidableEq κ] (M : ∀ b, J b → J b → κ → ℤ) : ℤ :=
  ∑ a, ∑ c, (intGram M a c - if a = c then 2^48 else 0)^2

variable [DecidableEq β]

theorem trace_decode (M : ∀ b, J b → J b → κ → ℤ) (a : κ) :
    traceVector (diag (decode M)) a = (intTrace M a : ℝ) / 2^24 := by
  simp [intTrace,traceVector,Fintype.sum_sigma,diag,decode,sum_div]

theorem gram_decode (M : ∀ b, J b → J b → κ → ℤ) (a c : κ) :
    (∑ p, ∑ q, diag (decode M) p q a * diag (decode M) p q c) =
      (intGram M a c : ℝ) / 2^48 := by
  simp only [intGram,Int.cast_sum,Int.cast_mul,sum_div,Fintype.sum_sigma]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  rw [sum_eq_single b]
  · refine sum_congr rfl fun j _ => ?_
    simp [diag,decode]
    ring
  · intro d _ e
    simp [diag,Ne.symm e]
  · simp

theorem error_decode [DecidableEq κ] (M : ∀ b, J b → J b → κ → ℤ) (a c : κ) :
    gramError (diag (decode M)) a c =
      ((intGram M a c - if a = c then 2^48 else 0 : ℤ) : ℝ) / 2^48 := by
  rw [gramError,gram_decode]
  by_cases e : a = c
  · rw [if_pos e,if_pos e]
    push_cast
    ring
  · simp [e]

variable [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem trace_num_eq (M : ∀ b, J b → J b → κ → ℤ) :
    sqNorm (traceVector (diag (decode M))) = (traceNumerator M : ℝ) / 2^48 := by
  simp only [sqNorm,trace_decode,traceNumerator,Int.cast_sum,Int.cast_pow,sum_div]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem gram_num_eq (M : ∀ b, J b → J b → κ → ℤ) :
    frobeniusSq (gramError (diag (decode M))) = (gramNumerator M : ℝ) / 2^96 := by
  simp only [frobeniusSq,error_decode,gramNumerator,Int.cast_sum,Int.cast_pow,sum_div]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

/-- Two integer tests supply the real squared-norm bounds. -/
theorem intChecks (M : ∀ b, J b → J b → κ → ℤ)
    (hg : 16 * gramNumerator M ≤ 2^96) (ht : 16 * traceNumerator M ≤ 2^48) :
    frobeniusSq (gramError (diag (decode M))) ≤ 1 / 16 ∧
    sqNorm (traceVector (diag (decode M))) ≤ 1 / 16 := by
  rw [trace_num_eq,gram_num_eq]
  have h₁ : 16 * (gramNumerator M : ℝ) ≤ 2^96 := by exact_mod_cast hg
  have h₂ : 16 * (traceNumerator M : ℝ) ≤ 2^48 := by exact_mod_cast ht
  constructor
  · linarith only [h₁]
  · linarith only [h₂]

/-- The numerators reported for the twelve-block witness suffice. -/
theorem intChecks_report (M : ∀ b, J b → J b → κ → ℤ)
    (hg : gramNumerator M = 28432635974516965757)
    (ht : traceNumerator M = 279085851) :
    frobeniusSq (gramError (diag (decode M))) ≤ 1 / 16 ∧
    sqNorm (traceVector (diag (decode M))) ≤ 1 / 16 :=
  intChecks M (by rw [hg]; norm_num) (by rw [ht]; norm_num)

end Sic4.Anchor.Round
