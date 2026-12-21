import Sic4.AnchorCompress
import Mathlib.Data.Fintype.BigOperators

/-!
# Error propagation in dyadic compression

The two multiplications in the verifier use the transpose of the first
product as the second input. We keep this orientation throughout. All
bounds concern the whole tensor, with both matrix triangles included.
-/

noncomputable section
namespace Sic4.Anchor.Round
open Finset

variable {ι ν μ κ : Type*} [Fintype ι] [Fintype ν] [Fintype μ] [Fintype κ]

/-- Squared Frobenius norm for a rectangular real matrix. -/
def rect (Y : ι → ν → ℝ) : ℝ := ∑ i, ∑ j, (Y i j)^2

/-- Squared norm of a rectangular array of vectors. -/
def tensor (A : ι → ν → κ → ℝ) : ℝ := ∑ i, ∑ j, sqNorm (A i j)

def flip (A : ι → ν → κ → ℝ) (i : ν) (j : ι) := A j i

/-- Left multiplication by the transpose of a fixed matrix. -/
def applyT (Y : ι → ν → ℝ) (A : ι → μ → κ → ℝ) (i : ν) (j : μ) (a : κ) :=
  ∑ l, Y l i * A l j a

def compress (Y : ι → ν → ℝ) (A : ι → ι → κ → ℝ) : ν → ν → κ → ℝ :=
  applyT Y (flip (applyT Y A))

theorem rect_nonneg (Y : ι → ν → ℝ) : 0 ≤ rect Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem tensor_nonneg (A : ι → ν → κ → ℝ) : 0 ≤ tensor A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem tensor_flip (A : ι → ν → κ → ℝ) : tensor (flip A) = tensor A := by
  unfold tensor flip
  exact sum_comm

omit [Fintype ι] [Fintype ν] [Fintype κ] in
theorem flip_sub (A B : ι → ν → κ → ℝ) : flip (A - B) = flip A - flip B := rfl

omit [Fintype ν] [Fintype μ] [Fintype κ] in
theorem applyT_sub (Y : ι → ν → ℝ) (A B : ι → μ → κ → ℝ) :
    applyT Y (A - B) = applyT Y A - applyT Y B := by
  funext i j a
  simp only [applyT, Pi.sub_apply, mul_sub, sum_sub_distrib]

omit [Fintype ν] [Fintype μ] [Fintype κ] in
theorem sub_applyT (K Y : ι → ν → ℝ) (A : ι → μ → κ → ℝ) :
    applyT (K - Y) A = applyT K A - applyT Y A := by
  funext i j a
  simp only [applyT, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem applyT_sq (Y : ι → ν → ℝ) (A : ι → μ → κ → ℝ) :
    tensor (applyT Y A) ≤ rect Y * tensor A := by
  have h : rect Y = ∑ i, ∑ l, (Y l i)^2 := sum_comm
  rw [h, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have ha : tensor A = ∑ j, ∑ a, ∑ l, (A l j a)^2 := by
    unfold tensor sqNorm
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [ha, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun a _ => sum_mul_sq_le_sq_mul_sq univ (fun l => Y l i) (fun l => A l j a)

theorem product_le {Y : ι → ν → ℝ} {A : ι → μ → κ → ℝ} {p q : ℝ}
    (hy : rect Y ≤ p) (ha : tensor A ≤ q) :
    tensor (applyT Y A) ≤ p * q :=
  (applyT_sq _ _).trans (mul_le_mul hy ha (tensor_nonneg _) ((rect_nonneg _).trans hy))

theorem compress_sq {Y : ι → ν → ℝ} {A : ι → ι → κ → ℝ} {p q : ℝ}
    (hy : rect Y ≤ p) (ha : tensor A ≤ q) :
    tensor (compress Y A) ≤ p * (p * q) :=
  product_le hy ((tensor_flip _).trans_le (product_le hy ha))

theorem tensor_via (X Y Z : ι → ν → κ → ℝ) :
    tensor (X-Z) ≤ 2 * tensor (X-Y) + 2 * tensor (Y-Z) := by
  simp only [tensor,sqNorm,Pi.sub_apply,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun a _ => ?_
  nlinarith only [sq_nonneg (X i j a - 2*Y i j a + Z i j a)]

theorem move_kernel {K Y : ι → ν → ℝ} {A : ι → ι → κ → ℝ} {p q r e : ℝ}
    (hk : rect K ≤ p) (hy : rect Y ≤ q) (ha : tensor A ≤ r) (he : rect (K-Y) ≤ e) :
    tensor (compress K A - compress Y A) ≤ 2 * (p * (e * r)) + 2 * (e * (q * r)) := by
  refine (tensor_via _ (applyT K (flip (applyT Y A))) _).trans ?_
  unfold compress
  rw [← applyT_sub, ← flip_sub, ← sub_applyT, ← sub_applyT]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (product_le hk ((tensor_flip _).trans_le
      (product_le he ha))) (by norm_num))
    (mul_le_mul_of_nonneg_left (product_le he ((tensor_flip _).trans_le
      (product_le hy ha))) (by norm_num))

theorem entries_le (A : ι → ν → κ → ℝ)
    (hi : Fintype.card ι ≤ 242) (hj : Fintype.card ν ≤ 242) (ha : Fintype.card κ ≤ 539)
    {t : ℝ} (h : ∀ i j a, |A i j a| ≤ t) : tensor A ≤ 6000^2 * t^2 := by
  have hc : (Fintype.card ι : ℝ) * Fintype.card ν * Fintype.card κ ≤ 6000^2 := by
    exact_mod_cast (Nat.mul_le_mul (Nat.mul_le_mul hi hj) ha).trans
      (by decide : 242*242*539 ≤ 6000^2)
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ν, ∑ _a : κ, t^2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun a _ => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i j a) 2
    _ = (Fintype.card ι : ℝ) * Fintype.card ν * Fintype.card κ * t^2 := by
      simp only [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)

omit [Fintype ν] [Fintype κ] in
theorem compress_entry (K : ι → ν → ℝ) (B : ι → ι → κ → ℝ) (u v : ν) (a : κ) :
    compress K (flip B) u v a = compressBlock K (fun i j => B i j a) u v := by
  simp only [compress, applyT, flip, compressBlock, mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

/-- Per-block tests. The first multiplication uses the transpose of the
truncated input. For symmetric inputs this is the same matrix. The last
error budget includes both limb truncation and rounding to 24 bits. -/
structure Bounds (K Y : ι → ν → ℝ) (B H : ι → ι → κ → ℝ)
    (C : ν → ι → κ → ℝ) (R : ν → ν → κ → ℝ) : Prop where
  rows : Fintype.card ι ≤ 242
  cols : Fintype.card ν ≤ 242
  small : rect Y ≤ 40^2
  close : rect (K-Y) ≤ (1/2^25)^2
  scale : tensor H ≤ 512^2
  trunc : ∀ i j a, |B i j a - H i j a| ≤ 1/2^40
  first : ∀ i j a, |applyT Y (flip H) i j a - C i j a| ≤ 3/2^40
  last : ∀ i j a, |applyT Y (flip C) i j a - R i j a| ≤ 3/2^40 + 1/2^25

theorem kernel_size {K Y : ι → ν → ℝ}
    (hy : rect Y ≤ 40^2) (he : rect (K-Y) ≤ (1/2^25)^2) :
    rect K ≤ 1620 := by
  have h : rect K ≤ (101/100) * rect Y + 101 * rect (K-Y) := by
    simp only [rect, Pi.sub_apply, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    nlinarith only [sq_nonneg (100*K i j - 101*Y i j)]
  linarith only [h,hy,he]

private theorem split_le {X Y Z : ι → ν → κ → ℝ} {a b : ℝ}
    (xy : tensor (X-Y) ≤ a) (yz : tensor (Y-Z) ≤ b) :
    tensor (X-Z) ≤ 2 * a + 2 * b :=
  (tensor_via X Y Z).trans (add_le_add (mul_le_mul_of_nonneg_left xy (by norm_num))
      (mul_le_mul_of_nonneg_left yz (by norm_num)))

/-- Bound the error of one block using squared estimates throughout. -/
theorem block_le {K Y : ι → ν → ℝ} {B H : ι → ι → κ → ℝ}
    {C : ν → ι → κ → ℝ} {R : ν → ν → κ → ℝ}
    (ha : Fintype.card κ ≤ 539) (h : Bounds K Y B H C R) :
    tensor (compress K (flip B) - R) ≤ 1 / 120000 := by
  have hk := kernel_size h.small h.close
  have ht := entries_le (B-H) h.rows h.rows ha h.trunc
  have h₁ : tensor (compress K (flip B) - compress K (flip H)) ≤
      1620 * (1620 * (6000^2 * (1/2^40)^2)) := by
    unfold compress
    rw [← applyT_sub, ← flip_sub, ← applyT_sub, ← flip_sub]
    exact compress_sq hk ((tensor_flip _).trans_le ht)
  have h₂ := move_kernel hk h.small ((tensor_flip H).trans_le h.scale) h.close
  have hu := entries_le (applyT Y (flip H) - C) h.cols h.rows ha h.first
  have h₃ : tensor (compress Y (flip H) - applyT Y (flip C)) ≤
      40^2 * (6000^2 * (3/2^40)^2) := by
    unfold compress
    rw [← applyT_sub, ← flip_sub]
    exact product_le h.small ((tensor_flip _).trans_le hu)
  have h₄ := entries_le (applyT Y (flip C) - R) h.cols h.cols ha h.last
  exact (split_le (split_le h₁ h₂) (split_le h₃ h₄)).trans (by norm_num)

section Family

variable {β : Type*} {I J : β → Type*} [DecidableEq β]

def diag (R : ∀ b, J b → J b → κ → ℝ) (p q : Σ b, J b) (a : κ) : ℝ :=
  if h : p.1 = q.1 then R q.1 (cast (congrArg J h) p.2) q.2 a else 0

variable [Fintype β] [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]

theorem diag_sq (R : ∀ b, J b → J b → κ → ℝ) :
    coeffSq (diag R) = ∑ b, tensor (R b) := by
  simp only [coeffSq,tensor,Fintype.sum_sigma]
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  rw [sum_eq_single b]
  · simp [sqNorm,diag]
  · intro c _ e
    simp [sqNorm,diag,Ne.symm e]
  · simp

/-- All twelve blocks, zero off the diagonal. -/
theorem perturbation_le {K Y : ∀ b, I b → J b → ℝ}
    {B H : ∀ b, I b → I b → κ → ℝ} {C : ∀ b, J b → I b → κ → ℝ}
    {R : ∀ b, J b → J b → κ → ℝ}
    (hb : Fintype.card β ≤ 12) (ha : Fintype.card κ ≤ 539)
    (h : ∀ b, Bounds (K b) (Y b) (B b) (H b) (C b) (R b)) :
    coeffSq (fun p q a => compressBlocks K (fun b i j => B b i j a) p q - diag R p q a)
      ≤ 1 / 10000 := by
  let E := fun b => compress (K b) (flip (B b)) - R b
  have he : (fun p q a => compressBlocks K (fun b i j => B b i j a) p q -
      diag R p q a) = diag E := by
    funext ⟨b,i⟩ ⟨c,j⟩ a
    by_cases hbc : b = c
    · subst c
      simp [diag,compressBlocks,E,compress_entry]
    · simp [diag,compressBlocks,hbc]
  rw [he,diag_sq]
  have hc : (Fintype.card β : ℝ) ≤ 12 := by exact_mod_cast hb
  calc
    _ ≤ ∑ _b : β, (1/120000 : ℝ) := sum_le_sum fun b _ => block_le ha (h b)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      linarith only [hc]

end Family
end Sic4.Anchor.Round
