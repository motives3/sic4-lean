import Sic4.FourierKernel
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp

/-! Four independent modes of two adjacent Fourier triples. -/

noncomputable section
namespace Sic4.FourierPair

open Matrix Finset FourierKernel
open scoped Matrix
variable {F : Type*} [Field F]

abbrev Idx := Bool × Fin 3

def pair (e k : Bool → F) (h : F) : Matrix Idx Idx F :=
  Matrix.of fun i j =>
    if i.1 = j.1 then FourierKernel.H (e i.1) (k i.1) i.2 j.2
    else if i.1 then h else 1/(5*h)

def cross (h : F) (r : Bool) : F := if r then h else 1/(5*h)

def blockSum (a : Idx → F) (r : Bool) : F := ∑ i : Fin 3, a (r,i)

def colCoeff (e k : Bool → F) (a : Idx → F) (r : Bool) : F :=
  (1-k r) * ∑ i : Fin 3, a (r,i) / mode (e r) i

def rowCoeff (e k : Bool → F) (b : Idx → F) (r : Bool) : F :=
  (1-k r) * ∑ i : Fin 3, b (r,i) * mode (e r) i

theorem pair_mulVec (e k : Bool → F) (h : F) (a : Idx → F) (r : Bool) (i : Fin 3) :
    (pair e k h *ᵥ a) (r,i) =
      (k r * blockSum a r + cross h r * blockSum a (!r)) +
        colCoeff e k a r * mode (e r) i := by
  change (∑ j : Bool × Fin 3, pair e k h (r,i) j * a j) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases r <;> simp [pair, H, blockSum, cross, colCoeff, Fin.sum_univ_succ, div_eq_mul_inv] <;> ring

theorem vecMul_pair (e k : Bool → F) (h : F) (b : Idx → F) (r : Bool) (i : Fin 3) :
    (b ᵥ* pair e k h) (r,i) =
      (k r * blockSum b r + cross h (!r) * blockSum b (!r)) +
        rowCoeff e k b r / mode (e r) i := by
  change (∑ j : Bool × Fin 3, b j * pair e k h j (r,i)) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases r <;> simp [pair, H, blockSum, cross, rowCoeff, Fin.sum_univ_succ, div_eq_mul_inv] <;> ring

private def modes (e : Bool → F) : Matrix Idx (Bool × Bool) F :=
  Matrix.of fun i j =>
    if i.1 = j.1 then (if j.2 then mode (e i.1) i.2 else 1) else 0

private theorem modes_apply (e : Bool → F) (x : Bool × Bool → F) (r : Bool) (i : Fin 3) :
    (modes e *ᵥ x) (r,i) = x (r,false) + x (r,true) * mode (e r) i := by
  change (∑ j : Bool × Bool, modes e (r,i) j * x j) = _
  rw [Fintype.sum_prod_type]
  cases r <;> simp [modes, mul_comm, add_comm]

variable {e k : Bool → F} {h : F}

private theorem modes_moments (he : ∀ r, e r ^ 2 + e r + 1 = 0)
    (x : Bool × Bool → F) (r : Bool) :
    blockSum (modes e *ᵥ x) r = 3*x (r,false) ∧
    colCoeff e k (modes e *ᵥ x) r = (1-k r)*(3*x (r,true)) := by
  have ht : (∑ i, mode (e r) i) = 0 := by
    simp [Fin.sum_univ_succ, mode]
    linear_combination he r
  have hi : (∑ i, (mode (e r) i)⁻¹) = 0 := by
    simp_rw [mode_inv (he r)]
    simp [Fin.sum_univ_succ, mode]
    linear_combination he r + e r * FourierScalars.cube_eq_one (he r)
  constructor
  · simp_rw [blockSum, modes_apply]
    rw [sum_add_distrib, ← mul_sum, ht]
    simp
  · unfold colCoeff
    congr 1
    have hg (i : Fin 3) : (modes e *ᵥ x) (r,i) / mode (e r) i =
        x (r,false)*(mode (e r) i)⁻¹ + x (r,true) := by
      rw [modes_apply, add_div, mul_div_cancel_right₀ _ (mode_ne (he r) i), div_eq_mul_inv]
    simp_rw [hg]
    rw [sum_add_distrib, ← mul_sum, hi]
    simp

variable [CharZero F]

/-- The constant modes at the two ends are coupled by a nonsingular
two-by-two matrix, independently of the choices of roots. -/
theorem cross_det (hk : ∀ r, 15*k r*(1-k r) = 4) (hh : h ≠ 0) :
    k false * k true - cross h false * cross h true ≠ 0 := by
  intro hz
  have hp : 5*k false*k true = 1 := by
    have hcross : cross h false * cross h true = 1/5 := by
      simp only [cross, Bool.false_eq_true, ↓reduceIte]
      field_simp
    rw [hcross] at hz
    linear_combination 5*hz
  have h₁ : 15 - 15*k false = 20*k true := by
    linear_combination 5*k true*hk false - 15*(1-k false)*hp
  have h₂ : 15 - 15*k true = 20*k false := by
    linear_combination 5*k false*hk true - 15*(1-k true)*hp
  have h₃ : 7*k false = 3 := by linear_combination (3/5)*h₁ - (4/5)*h₂
  have bad : (16 : F) = 0 := by
    linear_combination (60 - 105*k false)*h₃ - 49*hk false
  exact (by norm_num : (16:F) ≠ 0) bad

theorem cross_kernel (hk : ∀ r, 15*k r*(1-k r) = 4) (hh : h ≠ 0) {s : Bool → F}
    (hs : ∀ r : Bool, k r * s r + cross h r * s (!r) = 0) (r : Bool) : s r = 0 := by
  apply (mul_eq_zero.mp (show (k false*k true - cross h false*cross h true)*s r = 0 from ?_)).resolve_left
    (cross_det hk hh)
  have f : k false*s false + cross h false*s true = 0 := hs false
  have t : k true*s true + cross h true*s false = 0 := hs true
  cases r
  · linear_combination k true*f - cross h false*t
  · linear_combination k false*t - cross h true*f

theorem mode_independent {u A B : F} (hu : u^2+u+1 = 0)
    (hz : ∀ i, A + B * mode u i = 0) : A = 0 ∧ B = 0 := by
  have h₀ : A+B*1 = 0 := hz 0
  have h₂ : A+B*u = 0 := hz 2
  have hn : u-1 ≠ 0 := by
    intro ht
    rw [sub_eq_zero.mp ht] at hu
    norm_num at hu
  have hB : B = 0 := (mul_eq_zero.mp (show B*(u-1) = 0 by
    linear_combination h₂-h₀)).resolve_right hn
  exact ⟨by simpa [hB] using h₀,hB⟩

private theorem injective_modes (he : ∀ r, e r ^ 2 + e r + 1 = 0)
    (hk : ∀ r, 15*k r*(1-k r) = 4) (hh : h ≠ 0) :
    Function.Injective (pair e k h * modes e).mulVecLin := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  rw [Matrix.mulVecLin_apply, ← mulVec_mulVec] at hx
  have hz (r : Bool) := mode_independent (he r)
    (A := k r * blockSum (modes e *ᵥ x) r + cross h r * blockSum (modes e *ᵥ x) (!r))
    (B := colCoeff e k (modes e *ᵥ x) r) (fun i => by
      rw [← pair_mulVec, hx]; rfl)
  funext p
  rcases p with ⟨r,t⟩
  obtain ⟨hs,hc⟩ := modes_moments (k := k) he x r
  have h3 : (3:F) ≠ 0 := by norm_num
  cases t
  · have hs0 := cross_kernel hk hh (s := blockSum (modes e *ᵥ x)) (fun q => (hz q).1) r
    rw [hs] at hs0
    exact (mul_eq_zero.mp hs0).resolve_left h3
  · have hnc : 1-k r ≠ 0 := by
      intro hz'
      have hkr := hk r
      rw [hz'] at hkr
      norm_num at hkr
    have hc0 := (hz r).2
    rw [hc] at hc0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hc0).resolve_left hnc)).resolve_left h3

theorem pair_rank (he : ∀ r, e r ^ 2 + e r + 1 = 0)
    (hk : ∀ r, 15*k r*(1-k r) = 4) (hh : h ≠ 0) :
    4 ≤ (pair e k h).rank := by
  apply le_trans _ (Matrix.rank_mul_le_left (pair e k h) (modes e))
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (injective_modes he hk hh), Module.finrank_pi]
  simp

omit [CharZero F] in
theorem pair_rank_le (e k : Bool → F) (h : F) : (pair e k h).rank ≤ 4 := by
  have incl : LinearMap.range (pair e k h).mulVecLin ≤ LinearMap.range (modes e).mulVecLin := by
    rintro _ ⟨x,rfl⟩
    refine ⟨fun p => if p.2 then colCoeff e k x p.1 else
        k p.1 * blockSum x p.1 + cross h p.1 * blockSum x (!p.1), ?_⟩
    funext p
    rcases p with ⟨r,i⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, modes_apply, pair_mulVec]
    rfl
  have le : (pair e k h).rank ≤ (modes e).rank := Submodule.finrank_mono incl
  exact le.trans ((modes e).rank_le_card_width.trans (by simp))

theorem pair_rank_eq (he : ∀ r, e r ^ 2 + e r + 1 = 0)
    (hk : ∀ r, 15*k r*(1-k r) = 4) (hh : h ≠ 0) :
    (pair e k h).rank = 4 :=
  le_antisymm (pair_rank_le e k h) (pair_rank he hk hh)

end Sic4.FourierPair
