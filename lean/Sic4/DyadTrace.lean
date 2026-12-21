import Sic4.DyadFrame

/-! A triangle chart for the leading matrix, and its bilinear identities
when at most one triangle edge has an alternative two-step path. -/
noncomputable section
namespace Sic4.DyadSplit
open Matrix Module PolePartition
open scoped Classical
variable {ι F : Type} [Field F] {N : Matrix ι ι F}

theorem frame_exists [Fintype ι] (h : Restrictions N) (tri : PoleCycles.Triangle N) :
    Nonempty (Frame N) := by
  obtain ⟨a,b,c,ab,bc,ca⟩ := tri
  let t : Fin 3 → ι := ![a,b,c]
  have arc (i : Fin 3) : N (t i) (t (i+1)) ≠ 0 := by
    fin_cases i
    · exact ab
    · exact bc
    · exact ca
  obtain ⟨R,e,d⟩ := triangle_residual h.oriented h.rank.le t arc
  have fac : ∃ l r : ι → F, ∀ x y, R x y = l x * r y := by
    by_cases hz : ∀ i j, R i j = 0
    · exact ⟨fun _ => 0,fun _ => 0,fun i j => by rw [hz,zero_mul]⟩
    push_neg at hz
    obtain ⟨u,v,ne⟩ := hz
    refine ⟨fun x => R x v,fun y => R u y / R u v,fun x y => ?_⟩
    rw [← mul_div_assoc,eq_div_iff ne]
    exact d x y u v
  obtain ⟨l,r,fac'⟩ := fac
  exact ⟨⟨t,fun x i => N x (t (i+1)) / N (t i) (t (i+1)), fun x i => N (t i) x,
    l,r,arc,fun _ _ => rfl,fun _ _ => rfl,fun x y => (e x y).trans
      (congrArg (_ + ·) (fac' x y)),h.oriented⟩⟩

namespace Frame
variable (f : Frame N) {k : Fin 3}

def Sparse (k : Fin 3) : Prop := ∀ j, j ≠ k → ∀ x, f.A x j * f.B x j = 0

def left (x : ι) (i : Fin 3) := f.l x * f.B x i
def right (x : ι) (i : Fin 3) := f.r x * f.A x i
def center (x : ι) := f.l x * f.r x
def corner (x : ι) (i : Fin 3) := f.A x i * f.B x (i+1+1)

theorem sparse_diag (h : f.Sparse k) (x : ι) :
    f.A x k * f.B x k = -f.center x := by
  have e := f.expansion x x
  rw [f.diag, Finset.sum_eq_single k (fun j _ ne => h j ne x)
    (fun p => (p (Finset.mem_univ _)).elim)] at e
  exact eq_neg_of_add_eq_zero_left e.symm

/-- All off-diagonal terms in the product of the two triangular
pairings vanish by the forbidden reverse positions. -/
private theorem swap_zero (x y : ι) (i j : Fin 3) (hne : j ≠ i) :
    f.A x i * f.B y i * (f.A y j * f.B x j) = 0 := by
  rcases (show ∀ i j : Fin 3, j ≠ i → j = i+1 ∨ i = j+1 by decide) i j hne with e|e
  · rw [e]
    linear_combination f.B y i * f.A y (i+1) * f.reverse x i
  · rw [e]
    linear_combination f.A x (j+1) * f.B x j * f.reverse y j

theorem upper_pair (h : f.Sparse k) (x y : ι) :
    (∑ i, f.A x i * f.B y i) * (∑ j, f.A y j * f.B x j) = f.center x * f.center y := by
  have at_i (i : Fin 3) :
      f.A x i * f.B y i * (∑ j, f.A y j * f.B x j) =
        f.A x i * f.B x i * (f.A y i * f.B y i) := by
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ ne => f.swap_zero x y i j ne)
      (fun p => (p (Finset.mem_univ _)).elim)]
    ring
  rw [Finset.sum_mul]
  simp_rw [at_i]
  rw [Finset.sum_eq_single k, f.sparse_diag h, f.sparse_diag h,neg_mul_neg]
  · intro j _ hj
    rw [h j hj,zero_mul]
  · exact fun p => (p (Finset.mem_univ _)).elim

theorem isotropic (h : f.Sparse k) (x y : ι) :
    (∑ i, f.left x i * f.right y i) + (∑ i, f.right x i * f.left y i) +
      2 * f.center x * f.center y = 0 := by
  have other (a b : ι) : (∑ i, f.left a i * f.right b i) =
      (∑ i, f.A b i * f.B a i) * (f.l a * f.r b) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by unfold left right; ring
  have n : N x y * N y x = 0 := by
    by_cases e : N x y = 0
    · rw [e, zero_mul]
    rw [f.oriented e,mul_zero]
  have link := f.upper_pair h x y
  rw [f.expansion, f.expansion] at n
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (f.right x i) (f.left y i)),other,other]
  unfold center at link ⊢
  linear_combination n - link

end Frame
end Sic4.DyadSplit
