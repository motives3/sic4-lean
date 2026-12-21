import Sic4.AnchorGram
import Sic4.AnchorRange

/-! A real compression annihilating the reference columns turns the
Gram differences into real Gram matrices. This gives the two-by-two
inequalities for the whole block diagonal, including pairs of rows in
different blocks. -/
noncomputable section
namespace Sic4.Anchor
open Finset

section Block

variable {I J A : Type*} [Fintype I] [Fintype A]

def compressBlock (K : I → J → ℝ) (M : I → I → ℝ) (u v : J) : ℝ :=
  ∑ i, ∑ j, K i u * M i j * K j v

def projectSamples (K : I → J → ℝ) (F : Matrix I A ℂ) : Matrix J A ℂ :=
  Matrix.of fun u p => ∑ i, (K i u : ℂ) * F i p

theorem compress_realGram (K : I → J → ℝ) (F : Matrix I A ℂ) :
    compressBlock K (realGram F) = realGram (projectSamples K F) := by
  funext u v
  calc
    _ = ∑ p, ∑ i, ∑ j, K i u * (F i p * star (F j p)).re * K j v := by
      simp only [compressBlock, realGram, mul_sum, sum_mul]
      symm
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      simp only [realGram, projectSamples, Matrix.of_apply, star_sum, sum_mul,
        mul_sum, Complex.re_sum]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring

theorem compress_delta (K : I → J → ℝ) (F F₀ : Matrix I A ℂ)
    (kill : ∀ u p, ∑ i, (K i u : ℂ) * F₀ i p = 0) :
    compressBlock K (realGram F - realGram F₀) = realGram (projectSamples K F) := by
  have sub : compressBlock K (realGram F - realGram F₀) =
      compressBlock K (realGram F) - compressBlock K (realGram F₀) := by
    funext u v
    simp only [compressBlock, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]
  rw [sub, compress_realGram, compress_realGram]
  have zero : projectSamples K F₀ = 0 := Matrix.ext fun u p => kill u p
  rw [zero]
  funext u v
  simp [realGram]

private def splitRow (F : Matrix I A ℂ) (i : I) : A ⊕ A → ℝ :=
  Sum.elim (fun p => (F i p).re) (fun p => (F i p).im)

omit [Fintype I] in
private theorem realGram_split (F : Matrix I A ℂ) (i j : I) :
    realGram F i j = ∑ x, splitRow F i x * splitRow F j x := by
  rw [Fintype.sum_sum_type]
  simp only [realGram, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, mul_neg, sub_neg_eq_add, sum_add_distrib, splitRow,
    Sum.elim_inl, Sum.elim_inr]

omit [Fintype I] in
theorem realGram_diag_nonneg (F : Matrix I A ℂ) (i : I) : 0 ≤ realGram F i i := by
  rw [realGram_split]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

omit [Fintype I] in
theorem realGram_minor (F : Matrix I A ℂ) (i j : I) :
    realGram F i j ^ 2 ≤ realGram F i i * realGram F j j := by
  simp only [realGram_split]
  simpa only [pow_two] using sum_mul_sq_le_sq_mul_sq univ (splitRow F i) (splitRow F j)

end Block

section Family

variable {β : Type*} {I J : β → Type*} {A κ : Type*}
  [DecidableEq β] [∀ b, Fintype (I b)] [Fintype A]

def compressBlocks (K : ∀ b, I b → J b → ℝ) (M : ∀ b, I b → I b → ℝ)
    (p q : Σ b, J b) : ℝ :=
  if h : p.1 = q.1 then compressBlock (K q.1) (M q.1) (cast (congrArg J h) p.2) q.2
  else 0

theorem compressBlocks_minor (F F₀ : ∀ b, Matrix (I b) A ℂ)
    (K : ∀ b, I b → J b → ℝ)
    (kill : ∀ b j p, ∑ i, (K b i j : ℂ) * F₀ b i p = 0)
    (M : ∀ b, I b → I b → ℝ)
    (span : ∀ b, realGram (F b) - realGram (F₀ b) = M b) :
    ∀ p q, compressBlocks K M p q ^ 2 ≤
      compressBlocks K M p p * compressBlocks K M q q := by
  have eq (b : β) : compressBlock (K b) (M b) =
      realGram (projectSamples (K b) (F b)) := by
    rw [← span b, compress_delta (K b) (F b) (F₀ b) (kill b)]
  rintro ⟨b,i⟩ ⟨c,j⟩
  by_cases e : b = c
  · subst c
    simpa [compressBlocks, eq] using realGram_minor (projectSamples (K b) (F b)) i j
  · simpa [compressBlocks, eq, e] using mul_nonneg
      (realGram_diag_nonneg (projectSamples (K b) (F b)) i)
      (realGram_diag_nonneg (projectSamples (K c) (F c)) j)

variable [Fintype β] [∀ b, Fintype (J b)] [Fintype κ] [DecidableEq κ]

/-- Simultaneous equality of the original Gram matrices from the spanning
identities, the kernels on the reference, and the three coefficient bounds. -/
theorem gram_eq_of_compression (F F₀ : ∀ b, Matrix (I b) A ℂ)
    (K : ∀ b, I b → J b → ℝ)
    (kill : ∀ b j p, ∑ i, (K b i j : ℂ) * F₀ b i p = 0)
    (M : (κ → ℝ) → ∀ b, I b → I b → ℝ) (M0 : M 0 = 0)
    (span : ∃ w, ∀ b, realGram (F b) - realGram (F₀ b) = M w b)
    (R E : (Σ b, J b) → (Σ b, J b) → κ → ℝ)
    (hsize : Fintype.card (Σ b, J b) ≤ 676)
    (hG : frobeniusSq (gramError R) ≤ 1 / 16)
    (ht : sqNorm (traceVector R) ≤ 1 / 16)
    (he : coeffSq E ≤ 1 / 10000)
    (T : Module.End ℝ (κ → ℝ))
    (relation : ∀ v, compressBlocks K (M (T v)) = compressed R E v) :
    ∀ b, realGram (F b) = realGram (F₀ b) := by
  obtain ⟨w, hw⟩ := span
  have wz := parameter_zero R E hsize hG ht he T (fun x => compressBlocks K (M x))
    relation w (compressBlocks_minor F F₀ K kill (M w) hw)
  intro b
  apply sub_eq_zero.mp
  rw [hw b, wz, M0]
  rfl

end Family
end Sic4.Anchor
