import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
A five-by-five cut in a directed three-block configuration. The entries
in the reverse rectangle are arbitrary. No scalar is divided out.
-/

namespace Sic4.PoleCut

open Matrix

variable {ι κ F : Type*}

section Identity
variable [CommRing F]

/-- Negative of the determinant obtained by adjoining the incoming row
and the outgoing column to a two-by-two submatrix with a zero corner. -/
def border (D : ι → ι → F) (r v : ι → F) (i i' j j' : ι) : F :=
  D i j * r i' * v j' - D i j' * r i' * v j -
    D i' j * r i * v j' + D i' j' * r i * v j

/-- Rows are ordered i, i', k, k', c and columns j, j', l, l', c. -/
def block (D : ι → ι → F) (r v : ι → F) (i i' j j' : ι)
    (E : κ → κ → F) (u s : κ → F) (k k' l l' : κ) (w x y z : F) :
    Matrix (Fin 5) (Fin 5) F :=
  !![D i j, D i j', r i * s l, r i * s l', 0;
     D i' j, D i' j', r i' * s l, r i' * s l', 0;
     w, x, E k l, E k l', u k;
     y, z, E k' l, E k' l', u k';
     v j, v j', 0, 0, 0]

private theorem det4last (M : Matrix (Fin 4) (Fin 4) F)
    (h₀ : M 0 3 = 0) (h₁ : M 1 3 = 0) :
    M.det = (-1:F) ^ (2 + 3 : ℕ) * M 2 3 *
      (M 0 0 * M 1 1 * M 3 2 - M 0 0 * M 1 2 * M 3 1 - M 0 1 * M 1 0 * M 3 2 +
       M 0 1 * M 1 2 * M 3 0 + M 0 2 * M 1 0 * M 3 1 - M 0 2 * M 1 1 * M 3 0) +
      (-1:F) ^ (3 + 3 : ℕ) * M 3 3 *
      (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
       M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0) := by
  rw [Matrix.det_succ_column _ 3]
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, add_zero, Fin.succ_zero_eq_one,
    h₀, h₁, mul_zero, zero_mul, zero_add, Matrix.det_fin_three]
  rfl

private theorem det5last (M : Matrix (Fin 5) (Fin 5) F)
    (h₂ : M 4 2 = 0) (h₃ : M 4 3 = 0) (h₄ : M 4 4 = 0) :
    M.det = M 4 0 * (M.submatrix (4 : Fin 5).succAbove (0 : Fin 5).succAbove).det -
      M 4 1 * (M.submatrix (4 : Fin 5).succAbove (1 : Fin 5).succAbove).det := by
  rw [Matrix.det_succ_row _ 4]
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, add_zero]
  change (-1:F) ^ (4 + 0 : ℕ) * M 4 0 * _ + ((-1:F) ^ (4 + 1 : ℕ) * M 4 1 * _ +
    ((-1:F) ^ (4 + 2 : ℕ) * M 4 2 * _ + ((-1:F) ^ (4 + 3 : ℕ) * M 4 3 * _ +
    (-1:F) ^ (4 + 4 : ℕ) * M 4 4 * _))) = _
  rw [h₂, h₃, h₄]
  simp only [mul_zero, zero_mul, add_zero]
  change (-1:F) ^ (4 + 0 : ℕ) * M 4 0 * (M.submatrix (4 : Fin 5).succAbove (0 : Fin 5).succAbove).det +
    (-1:F) ^ (4 + 1 : ℕ) * M 4 1 * (M.submatrix (4 : Fin 5).succAbove (1 : Fin 5).succAbove).det = _
  ring

private theorem detFour (a b p q e f g h u t s r x y : F) :
    (!![a,p*s,p*r,0; b,q*s,q*r,0; x,e,f,u; y,g,h,t] : Matrix (Fin 4) (Fin 4) F).det =
      (b*p-a*q)*(e*t*r - f*t*s - g*u*r + h*u*s) := by
  rw [det4last _ rfl rfl]
  change (-1:F) ^ (2 + 3 : ℕ) * u *
    (a * (q*s) * h - a * (q*r) * g - p*s*b*h + p*s*(q*r)*y +
      p*r*b*g - p*r*(q*s)*y) +
    (-1:F) ^ (3 + 3 : ℕ) * t *
    (a * (q*s) * f - a * (q*r) * e - p*s*b*f + p*s*(q*r)*x +
      p*r*b*e - p*r*(q*s)*x) = _
  ring

/-- Successive Laplace expansions along the last row and the last column
factor the determinant into two independent bordered minors. -/
theorem det_block (D : ι → ι → F) (r v : ι → F) (i i' j j' : ι)
    (E : κ → κ → F) (u s : κ → F) (k k' l l' : κ) (w x y z : F) :
    (block D r v i i' j j' E u s k k' l l' w x y z).det =
      border D r v i i' j j' * border E u s k k' l l' := by
  let M := block D r v i i' j j' E u s k k' l l' w x y z
  have h₀ : M.submatrix (4 : Fin 5).succAbove (0 : Fin 5).succAbove =
      !![D i j',r i*s l,r i*s l',0; D i' j',r i'*s l,r i'*s l',0;
        x,E k l,E k l',u k; z,E k' l,E k' l',u k'] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have h₁ : M.submatrix (4 : Fin 5).succAbove (1 : Fin 5).succAbove =
      !![D i j,r i*s l,r i*s l',0; D i' j,r i'*s l,r i'*s l',0;
        w,E k l,E k l',u k; y,E k' l,E k' l',u k'] := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have m₀ : M 4 0 = v j := rfl
  have m₁ : M 4 1 = v j' := rfl
  rw [det5last M rfl rfl rfl, m₀, m₁, h₀, h₁, detFour, detFour]
  unfold border
  ring

end Identity


/-- In rank at most four, at least one of the two opposite bordered
minors vanishes, regardless of the reverse rectangle. -/
theorem cut [Field F] (D : ι → ι → F) (r v : ι → F) (i i' j j' : ι)
    (E : κ → κ → F) (u s : κ → F) (k k' l l' : κ) (w x y z : F)
    (hr : (block D r v i i' j j' E u s k k' l l' w x y z).rank ≤ 4) :
    border D r v i i' j j' * border E u s k k' l l' = 0 := by
  rw [← det_block D r v i i' j j' E u s k k' l l' w x y z]
  by_contra he
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he)
  rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at hr
  exact (by decide : ¬ 5 ≤ 4) hr

/-- If the cut identity holds on every pair of submatrices, the whole
first or the whole second family of borders vanishes. -/
theorem all_or_all [Field F] (D : ι → ι → F) (r v : ι → F)
    (E : κ → κ → F) (u s : κ → F)
    (h : ∀ i i' j j' k k' l l', border D r v i i' j j' * border E u s k k' l l' = 0) :
    (∀ i i' j j', border D r v i i' j j' = 0) ∨
    (∀ k k' l l', border E u s k k' l l' = 0) := by
  by_cases hd : ∀ i i' j j', border D r v i i' j j' = 0
  · exact Or.inl hd
  push_neg at hd
  obtain ⟨i,i',j,j',he⟩ := hd
  exact Or.inr fun k k' l l' => (mul_eq_zero.mp (h i i' j j' k k' l l')).resolve_left he

end Sic4.PoleCut
