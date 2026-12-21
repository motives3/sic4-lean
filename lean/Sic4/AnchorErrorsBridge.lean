import Sic4.AnchorErrorsTrunc

/-!
# From a rounded integer witness to the Gram equalities

The input linear map gives the coefficients of the uncompressed
differences. This file connects the change of parameters and both
diagonal scalings to the integer dot products and the PSD test.
-/

noncomputable section
namespace Sic4.Anchor.Round
open Finset

variable {β : Type*} {I J : β → Type*} {A κ : Type*} [DecidableEq κ]

/-- Coefficients in the new coordinates, before kernel compression. -/
def scaledEntry (d : ∀ b, I b → ℝ)
    (M : (κ → ℝ) →ₗ[ℝ] (∀ b, I b → I b → ℝ)) (T : Module.End ℝ (κ → ℝ))
    (b : β) (i j : I b) (a : κ) : ℝ :=
  d b i * M (T (Pi.single a 1)) b i j * d b j

variable [Fintype κ]

theorem entry_expand (M : (κ → ℝ) →ₗ[ℝ] (∀ b, I b → I b → ℝ))
    (T : Module.End ℝ (κ → ℝ)) (v : κ → ℝ) (b : β) (i j : I b) :
    M (T v) b i j = ∑ a, M (T (Pi.single a 1)) b i j * v a := by
  have eq : v = ∑ a, v a • (Pi.single a 1 : κ → ℝ) := by
    funext a
    simp [sum_apply,Pi.single_apply]
  conv_lhs => rw [eq]
  simp only [map_sum,map_smul,sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable [∀ b, Fintype (I b)]

theorem scaled_entry_expand (d : ∀ b, I b → ℝ) (K : ∀ b, I b → J b → ℝ)
    (M : (κ → ℝ) →ₗ[ℝ] (∀ b, I b → I b → ℝ)) (T : Module.End ℝ (κ → ℝ))
    (v : κ → ℝ) (b : β) (u w : J b) :
    compressBlock (fun i j => d b i * K b i j) (M (T v) b) u w =
    ∑ a, compressBlock (K b) (fun i j => scaledEntry d M T b i j a) u w * v a := by
  simp only [compressBlock,entry_expand M T v,scaledEntry,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

variable [DecidableEq β]

def defect (d : ∀ b, I b → ℝ) (K : ∀ b, I b → J b → ℝ)
    (M : (κ → ℝ) →ₗ[ℝ] (∀ b, I b → I b → ℝ)) (T : Module.End ℝ (κ → ℝ))
    (R : (Σ b, J b) → (Σ b, J b) → κ → ℝ) (p q : Σ b, J b) (a : κ) : ℝ :=
  compressBlocks K (fun b i j => scaledEntry d M T b i j a) p q - R p q a

theorem scaled_relation (d : ∀ b, I b → ℝ) (K : ∀ b, I b → J b → ℝ)
    (M : (κ → ℝ) →ₗ[ℝ] (∀ b, I b → I b → ℝ)) (T : Module.End ℝ (κ → ℝ))
    (R : (Σ b, J b) → (Σ b, J b) → κ → ℝ) (v : κ → ℝ) :
    compressBlocks (fun b i j => d b i * K b i j) (M (T v)) =
    compressed R (defect d K M T R) v := by
  funext p q
  simp only [compressed,evaluate,defect,sub_mul,sum_sub_distrib,add_sub_cancel]
  rcases p with ⟨b,i⟩
  rcases q with ⟨c,j⟩
  by_cases e : b = c
  · subst c
    simpa [compressBlocks] using scaled_entry_expand d K M T v b i j
  · simp [compressBlocks,e]

variable [Fintype β] [∀ b, Fintype (J b)] [Fintype A]

/-- Recover all uncompressed Gram equalities from the corrected reference
kernels, integer witness and scaled entry enclosures. -/
theorem gram_eq_of_integer (F F₀ : ∀ b, Matrix (I b) A ℂ)
    (d : ∀ b, I b → ℝ) (K : ∀ b, I b → J b → ℝ)
    (Y : ∀ b, I b → J b → ℤ) (H : ∀ b, I b → I b → κ → ℤ)
    (M : (κ → ℝ) →ₗ[ℝ] (∀ b, I b → I b → ℝ)) (T : Module.End ℝ (κ → ℝ))
    (kill : ∀ b j p, ∑ i, ((d b i * K b i j : ℝ) : ℂ) * F₀ b i p = 0)
    (span : ∃ w, ∀ b, realGram (F b) - realGram (F₀ b) = M w b)
    (hb : Fintype.card β ≤ 12) (ha : Fintype.card κ ≤ 539)
    (hi : ∀ b, Fintype.card (I b) ≤ 242) (hj : ∀ b, Fintype.card (J b) ≤ 242)
    (hs : Fintype.card (Σ b, J b) ≤ 676)
    (hy : ∀ b, kernelGram (Y b) ≤ (40 * 2^40)^2)
    (hk : ∀ b, rect (K b - mat40 (Y b)) ≤ 1 / 2^50)
    (he : ∀ b, estimate (H b) ≤ (512 * 2^12)^2)
    (ht : ∀ b i j a, |scaledEntry d M T b i j a - val40 (H b i j a)| ≤ 1/2^40)
    (hg : 16 * gramNumerator (fun b => rounded (Y b) (H b)) ≤ 2^96)
    (hr : 16 * traceNumerator (fun b => rounded (Y b) (H b)) ≤ 2^48) :
    ∀ b, realGram (F b) = realGram (F₀ b) := by
  let R := diag (decode (fun b => rounded (Y b) (H b)))
  have cmp := intChecks (fun b => rounded (Y b) (H b)) hg hr
  have err : coeffSq (defect d K M T R) ≤ 1 / 10000 := by
    refine perturbation_le (K := K) (Y := fun b => mat40 (Y b))
      (B := scaledEntry d M T) (H := fun b => arr40 (H b))
      (C := fun b => arr40 (product (Y b) (H b)))
      (R := decode (fun b => rounded (Y b) (H b))) hb ha ?_
    intro b
    exact limb_bounds (K b) (Y b) (scaledEntry d M T b) (H b) (hi b) (hj b)
      (hy b) ((hk b).trans_eq (by norm_num)) (he b) (ht b)
  exact gram_eq_of_compression F F₀ (fun b i j => d b i * K b i j) kill M
    (map_zero M) span R (defect d K M T R) hs cmp.1 cmp.2 err T (scaled_relation d K M T R)

end Sic4.Anchor.Round
