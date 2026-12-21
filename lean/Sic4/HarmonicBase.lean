import Sic4.ProjectedOrthogonal

/-! A six-slot Gram kernel on the projected frame. A linear functional
on functions of six labels represents a finite tensor. Testing its
conjugate against the same functional gives a sum of squares. -/

noncomputable section
namespace Sic4.SIC
open Matrix Finset

theorem Z_contract (S : SIC) (a i j : Label) :
    ∑ k, S.Z a i k * S.Z a k j = 5 * S.Z a i j := by
  have h := congrArg (fun M => M i j) (S.Z_square a)
  simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using h

theorem Z_trace_sum (S : SIC) (a : Label) : ∑ i, S.Z a i i = 15 := by
  have hc : (univ.erase a).card = 15 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [← sum_erase_add _ _ (mem_univ a), S.Z_first, add_zero,
    sum_congr rfl (fun i hi => (S.Z_diag a i).trans (if_neg (mem_erase.mp hi).1)),
    sum_const, hc]
  norm_num

theorem Z_diag_left (S : SIC) (a i j : Label) :
    S.Z a i i * S.Z a i j = S.Z a i j := by
  rw [S.Z_diag]
  split
  · subst i
    rw [S.Z_first, mul_zero]
  · rw [one_mul]

namespace Harmonic

abbrev Six := Label × Label × Label × Label × Label × Label
abbrev Kernel := Label → Label → ℂ
abbrev Measure := (Six → ℂ) →ₗ[ℂ] ℂ

def kernel (Z Y : Kernel) : Six → Six → ℂ
  | (i,j,k,l,m,n), (u,v,w,x,y,z) => Z i u * Z j v * Z k w * Z l x * Y m y * Z z n

theorem reproduce (Z Y : Kernel)
    (hz : ∀ i j, star (Z i j) = Z j i)
    (hy : ∀ i j, star (Y i j) = Y j i)
    (pz : ∀ i j, (∑ k, Z i k * Z k j) = 5 * Z i j)
    (py : ∀ i j, (∑ k, Y i k * Y k j) = 5 * Y i j)
    (r s : Six) :
    (∑ t, kernel Z Y r t * star (kernel Z Y s t)) = 5^6 * kernel Z Y r s := by
  rcases r with ⟨i,j,k,l,m,n⟩
  rcases s with ⟨u,v,w,x,y,z⟩
  have h (a b c d e f : Label) :
      kernel Z Y (i,j,k,l,m,n) (a,b,c,d,e,f) *
        star (kernel Z Y (u,v,w,x,y,z) (a,b,c,d,e,f)) =
        Z i a * Z a u * (Z j b * Z b v * (Z k c * Z c w * (Z l d * Z d x *
          (Y m e * Y e y * (Z z f * Z f n))))) := by
    simp only [kernel, StarMul.star_mul, hz, hy]
    ring
  simp only [Fintype.sum_prod_type, h, ← mul_sum, ← sum_mul, pz, py]
  unfold kernel
  ring

theorem positive {α : Type} [Fintype α] (K : α → α → ℂ)
    (rep : ∀ r s, (∑ t, K r t * star (K s t)) = 5^6 * K r s)
    (F : (α → ℂ) →ₗ[ℂ] ℂ) (hs : ∀ f : α → ℂ, F (fun s => star (f s)) = star (F f)) :
    0 ≤ (F (fun r => F (K r))).re := by
  have comm (f : α → α → ℂ) :
      F (fun s => ∑ t, f t s) = ∑ t, F (f t) := by
    rw [← map_sum]
    apply congrArg F
    funext s
    exact (sum_apply s univ f).symm
  have scale (c : ℂ) (f : α → ℂ) :
      F (fun s => c * f s) = c * F f := F.map_smul c f
  have at_r (r : α) :
      5^6 * F (K r) = ∑ t, K r t * star (F (fun s => K s t)) := by
    rw [← scale]
    simp_rw [← rep]
    rw [comm (fun t s => K r t * star (K s t))]
    simp_rw [scale, hs]
  have total : 5^6 * F (fun r => F (K r)) =
      ∑ t, ((Complex.normSq (F (fun s => K s t))) : ℂ) := by
    rw [← scale]
    simp_rw [at_r]
    rw [comm (fun t r => K r t * star (F (fun s => K s t)))]
    apply sum_congr rfl
    intro t _
    simp_rw [mul_comm (K _ t), scale]
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have hn := congrArg Complex.re total
  rw [← Complex.coe_reAddGroupHom, map_sum, Complex.coe_reAddGroupHom] at hn
  norm_num [Complex.mul_re] at hn
  have hp : 0 ≤ ∑ t, Complex.normSq (F (fun s => K s t)) :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  linarith

def point (r : Six) : Measure := LinearMap.proj r

theorem point_apply (r : Six) (f : Six → ℂ) : point r f = f r := rfl

end Harmonic
end Sic4.SIC
