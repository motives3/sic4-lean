import Sic4.AnchorCorrectionInt
import Sic4.AnchorErrorsBridge

/-! All blocks use one linear parametrization and one change of coordinates.
The proposed kernels are integer arrays. Their exact real corrections are
constructed inside the proof. -/
noncomputable section
namespace Sic4.Anchor
open Round

variable {β : Type*} {I : β → Type*} {A κ : Type*} [Fintype β] [Fintype κ]
    [DecidableEq κ] [∀ b, Fintype (I b)]

/-- Identity for a scaled coefficient accompanied by an integer cut. -/
def ScaledCut (x : ℝ) (v : ℤ) : Prop :=
  ∃ (p : ℕ) (m : ℤ) (d f : ℕ), 0 < d ∧ 0 < f ∧
    x = Real.sqrt p * m / (d*f : ℝ) / 2^40 ∧ v = cutScaled p m d f

theorem ScaledCut.bound {x : ℝ} {v : ℤ} (h : ScaledCut x v) :
    |x - val40 v| ≤ 1/2^40 := by
  obtain ⟨p,m,d,f,hd,hf,rfl,rfl⟩ := h
  exact cutScaled_bound p m d f hd hf

/-- Finite reference data, change of coordinates, and integer checks for
a simultaneous comparison. The actual input is absent from these fields. -/
structure Bounded (F₀ : ∀ b, Matrix (I b) A ℂ)
    (M : (κ → ℝ) →ₗ[ℝ] (∀ b, I b → I b → ℝ)) where
  n : β → ℕ
  r : β → ℕ
  V : ∀ b, Matrix (I b) (Fin 70) ℂ
  d : ∀ b, I b → ℤ
  Y : ∀ b, I b → Fin (n b) → ℤ
  H : ∀ b, I b → I b → κ → ℤ
  T : Module.End ℝ (κ → ℝ)
  kernels : ∀ b, Correction.KernelCheck (Fin (r b)) (V b) (F₀ b) (d b) (Y b)
  blocks : Fintype.card β ≤ 12
  params : Fintype.card κ ≤ 539
  rows : ∀ b, Fintype.card (I b) ≤ 242
  cols : ∀ b, n b ≤ 242
  size : Fintype.card (Σ b, Fin (n b)) ≤ 676
  small : ∀ b, kernelGram (Y b) ≤ (40 * 2^40)^2
  scale : ∀ b, estimate (H b) ≤ (512 * 2^12)^2
  entries : ∀ b i j a,
    ScaledCut (scaledEntry (fun b i => (d b i : ℝ)) M T b i j a) (H b i j a)
  gram : 16 * gramNumerator (fun b => rounded (Y b) (H b)) ≤ 2^96
  trace : 16 * traceNumerator (fun b => rounded (Y b) (H b)) ≤ 2^48

/-- One reference certificate gives equality for every input whose
tuple of Gram differences is in the image of the supplied map. -/
theorem Bounded.gram_eq [Fintype A] {F₀ : ∀ b, Matrix (I b) A ℂ}
    {M : (κ → ℝ) →ₗ[ℝ] (∀ b, I b → I b → ℝ)} (e : Bounded F₀ M)
    (F : ∀ b, Matrix (I b) A ℂ)
    (span : ∃ w, ∀ b, realGram (F b) - realGram (F₀ b) = M w b) :
    ∀ b, realGram (F b) = realGram (F₀ b) := by
  classical
  have corrected := fun b => (e.kernels b).exact (e.small b)
  choose K kill close using corrected
  exact gram_eq_of_integer F F₀ (fun b i => (e.d b i : ℝ)) K e.Y e.H M e.T
    kill span e.blocks e.params e.rows (fun b => by simpa using e.cols b)
    e.size e.small close e.scale (fun b i j a => (e.entries b i j a).bound) e.gram e.trace

end Sic4.Anchor
