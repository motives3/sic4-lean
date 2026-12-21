import Sic4.AnchorScaleReal
import Sic4.AnchorAllNorms
import Sic4.AnchorLedger

/-! A diagonal separation criterion for the exact compressed arrays.
The reference kernels are corrected inside the proof. Only diagonal
entries of the compressed matrices are used to recover the parameter. -/
noncomputable section
namespace Sic4.Anchor.Data

open Round Finset

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option Elab.async false

abbrev DiagK := ∀ b : Fin 12, Fin (size b) → Fin (Pivots.extra b) → ℝ

def DiagCondition : Prop :=
  ∀ K : DiagK, (∀ b, rect (K b - mat40 (Pivots.Y b)) ≤ 1 / 2^50) →
  ∀ x : Fin 539 → ℝ, (∀ b i, 0 ≤ ∑ a, compress (K b) (exactRows b) i i a * x a) → x = 0

theorem exact_tensor_bound (b : Fin 12) : tensor (exactRows b) ≤ (specificBound b : ℝ)^2 :=
  exact_norm b values_le

private theorem diag_entry {I J A : Type*} [Fintype I] (K : I → J → ℝ)
    (F : I → I → A → ℝ) (i : J) (a : A) :
    compress K F i i a = compressBlock K (fun u v => F u v a) i i := by
  simp only [compress,applyT,Round.flip,mul_sum,compressBlock]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Transposing the coefficient array leaves its compressed diagonal
unchanged. No symmetry of the supplied rows is needed here. -/
theorem diag_expansion (K : DiagK) (x : Fin 539 → ℝ) (b : Fin 12)
    (j : Fin (Pivots.extra b)) :
    (∑ a, compress (K b) (exactRows b) j j a * x a) =
      compressBlock (fun i l => (diagonalScale Pivots.shift b i : ℝ) * K b i l)
        (rowMap rationalRows (change parameter x) b) j j := by
  rw [scaled_entry_expand (fun c i => (diagonalScale Pivots.shift c i : ℝ)) K]
  simp only [diag_entry,exactRows_entry]

/-- A direction in the kernel of the parameter change has zero
compressed diagonal, so the diagonal test also implies surjectivity. -/
theorem diag_surjective (test : DiagCondition) (K : DiagK)
    (close : ∀ b, rect (K b - mat40 (Pivots.Y b)) ≤ 1 / 2^50) :
    Function.Surjective (change parameter) := by
  apply LinearMap.injective_iff_surjective.mp
  intro x y he
  apply sub_eq_zero.mp
  apply test K close
  intro b i
  rw [diag_expansion,map_sub,he,sub_self,map_zero]
  simp only [compressBlock,Pi.zero_apply,mul_zero,zero_mul,sum_const_zero,le_refl]

theorem gram_of_diagonal (kernels : Kernels) (S : SIC)
    (span : ∃ w, ∀ b, realGram (tables S b) - realGram (tables standard b) =
      rowMap rationalRows w b)
    (test : DiagCondition) :
    ∀ b, realGram (tables S b) = realGram (tables standard b) := by
  have corr := fun b => (kernels b).exact (Pivots.kernel_size b)
  choose K kill close using corr
  obtain ⟨w, hw⟩ := span
  obtain ⟨x, rfl⟩ := diag_surjective test K close w
  have zero : x = 0 := by
    apply test K close
    intro b i
    rw [diag_expansion,← hw b,compress_delta _ _ _ (kill b)]
    exact realGram_diag_nonneg _ _
  intro b
  apply sub_eq_zero.mp
  rw [hw b,zero,map_zero,map_zero]
  rfl

end Sic4.Anchor.Data
