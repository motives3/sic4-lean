import Sic4.DyadFrame
import Sic4.DyadInterface

/-! Normalized triangle coordinates and proportional dyads on a bypass set. -/

noncomputable section
namespace Sic4.DyadSplit.Frame
open Matrix
open scoped Classical

variable {ι F : Type} [Field F] {N : Matrix ι ι F} (f : Frame N)

private theorem turn : ∀ i : Fin 3, i+1+1+1 = i := by decide

private theorem cyclic_sum (i : Fin 3) (g : Fin 3 → F) :
    (∑ j, g j) = g i + g (i+1) + g (i+1+1) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change g 0 + g 1 + g 2 = g 1 + g 2 + g 0
    ac_rfl
  · change g 0 + g 1 + g 2 = g 2 + g 0 + g 1
    ac_rfl

private def u (x : ι) (i : Fin 3) := f.A x i / f.l x
private def v (x : ι) (i : Fin 3) := f.B x i / f.r x

private theorem normalized_zero (i : Fin 3) {x y : ι}
    (lx : f.l x ≠ 0) (ry : f.r y ≠ 0) (h : N x y = 0) :
    f.u x i * f.v y i + f.u x (i+1) * f.v y (i+1) +
      f.u x (i+1+1) * f.v y (i+1+1) + 1 = 0 := by
  have e := congrArg (fun z => z / (f.l x * f.r y)) h
  dsimp only at e
  rw [f.expansion, cyclic_sum i, add_div, div_self (mul_ne_zero lx ry), zero_div] at e
  simpa only [u,v,div_mul_div_comm,add_div] using e

/-- In the order i, i+1, i+2 the normalized vectors are (t,o,0)
and (-1/t,0,s), with o and s never simultaneously nonzero. -/
private structure Profile (i : Fin 3) (x : ι) : Prop where
  ln : f.l x ≠ 0
  rn : f.r x ≠ 0
  un : f.u x i ≠ 0
  vn : f.v x i ≠ 0
  zu : f.u x (i+1+1) = 0
  zv : f.v x (i+1) = 0
  diag : f.u x i * f.v x i + 1 = 0
  excl : f.v x (i+1+1) * f.u x (i+1) = 0

variable {i : Fin 3} {x y : ι}

private theorem profile (hx : x ∈ f.bypass i) : f.Profile i x := by
  have zb := (mul_eq_zero.mp (f.reverse x i)).resolve_left hx.1
  have h := f.reverse x (i+1+1)
  rw [turn] at h
  have za := (mul_eq_zero.mp h).resolve_right hx.2
  have diag := f.diag x
  rw [f.expansion, cyclic_sum i, zb, za, mul_zero, zero_mul, add_zero, add_zero] at diag
  have nz : f.l x * f.r x ≠ 0 := by
    intro z
    rw [z,add_zero] at diag
    exact mul_ne_zero hx.1 hx.2 diag
  have ln := left_ne_zero_of_mul nz
  have rn := right_ne_zero_of_mul nz
  have zu : f.u x (i+1+1) = 0 := by rw [u,za,zero_div]
  have zv : f.v x (i+1) = 0 := by rw [v,zb,zero_div]
  refine ⟨ln,rn,div_ne_zero hx.1 ln,div_ne_zero hx.2 rn,zu,zv,?_,?_⟩
  · have e := f.normalized_zero i ln rn (f.diag x)
    rwa [zu,zv,mul_zero,zero_mul,add_zero,add_zero] at e
  · rw [mul_comm,u,v,div_mul_div_comm,f.reverse,zero_div]

private theorem Profile.neg_inv (p : f.Profile i x) : f.v x i = -1 / f.u x i := by
  rw [eq_div_iff p.un, mul_comm]
  exact eq_neg_of_add_eq_zero_left p.diag

/-- Either vanishing orientation on a pair fixes the same main coordinate. -/
private theorem main_eq (hx : x ∈ f.bypass i) (hy : y ∈ f.bypass i) :
    f.u x i = f.u y i := by
  have one_way {a b : ι} (ha : a ∈ f.bypass i) (hb : b ∈ f.bypass i)
      (z : N a b = 0) : f.u a i = f.u b i := by
    have p := f.profile ha
    have q := f.profile hb
    have h := f.normalized_zero i p.ln q.rn z
    rw [p.zu,q.zv,mul_zero,zero_mul,add_zero,add_zero] at h
    apply mul_right_cancel₀ q.vn
    linear_combination h - q.diag
  by_cases z : N x y = 0
  · exact one_way hx hy z
  exact (one_way hy hx (f.oriented z)).symm

private theorem cross_zero (hx : x ∈ f.bypass i) (hy : y ∈ f.bypass (i+1)) :
    (1 + f.u x i * f.v y i - f.u x (i+1) / f.u y (i+1)) *
      (1 + f.u y (i+1+1) * f.v x (i+1+1)) = 0 := by
  have p := f.profile hx
  have q := f.profile hy
  by_cases z : N x y = 0
  · have h := f.normalized_zero i p.ln q.rn z
    rw [p.zu,zero_mul,add_zero,q.neg_inv] at h
    apply mul_eq_zero_of_left
    linear_combination h
  · have h := f.normalized_zero i q.ln p.rn (f.oriented z)
    have zy := q.zu
    rw [turn] at zy
    rw [zy,p.zv,zero_mul,mul_zero,zero_add,zero_add] at h
    rw [add_comm _ 1] at h
    rw [h,mul_zero]

private theorem same_atom (hx : x ∈ f.bypass i) (hy : y ∈ f.bypass i)
    (eq : f.v x (i+1+1) = f.v y (i+1+1) ∧ f.u x (i+1) = f.u y (i+1)) :
    ∃ d : F, atom N x = d • atom N y := by
  have p := f.profile hx
  have q := f.profile hy
  have main := f.main_eq hx hy
  have pos : ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+1+1 := by decide
  have hu : f.u x = f.u y := by
    funext j
    rcases pos i j with rfl|rfl|rfl
    · exact main
    · exact eq.2
    · exact p.zu.trans q.zu.symm
  have hv : f.v x = f.v y := by
    funext j
    rcases pos i j with rfl|rfl|rfl
    · rw [p.neg_inv,q.neg_inv,main]
    · exact p.zv.trans q.zv.symm
    · exact eq.1
  have row (x j : ι) (h : f.l x ≠ 0) :
      N x j / f.l x = (∑ k, f.u x k * f.B j k) + f.r j := by
    rw [f.expansion,add_div,mul_div_cancel_left₀ _ h,Finset.sum_div]
    simp only [u,div_mul_eq_mul_div]
  have col (x j : ι) (h : f.r x ≠ 0) :
      N j x / f.r x = (∑ k, f.A j k * f.v x k) + f.l j := by
    rw [f.expansion,add_div,mul_div_cancel_right₀ _ h,Finset.sum_div]
    simp only [v,mul_div_assoc]
  refine ⟨(f.r x * f.l x) / (f.r y * f.l y), ?_⟩
  ext a b
  change N a x * N x b = (f.r x * f.l x) / (f.r y * f.l y) * (N a y * N y b)
  have h : N a x / f.r x * (N x b / f.l x) = N a y / f.r y * (N y b / f.l y) := by
    rw [row x b p.ln,row y b q.ln,col x a p.rn,col y a q.rn,hu,hv]
  rw [div_mul_div_comm,div_mul_div_comm] at h
  rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero q.rn q.ln),mul_comm (f.r x * f.l x)]
  exact (div_eq_div_iff (mul_ne_zero p.rn p.ln) (mul_ne_zero q.rn q.ln)).mp h

/-- On at least one of two successive nonempty bypass sets, every dyad
is a scalar multiple of any other dyad in that set. -/
theorem uniform_pair (i : Fin 3) (a : (f.bypass i).Nonempty)
    (b : (f.bypass (i+1)).Nonempty) :
    (∀ x ∈ f.bypass i, ∀ y ∈ f.bypass i, ∃ d : F, atom N x = d • atom N y) ∨
    (∀ x ∈ f.bypass (i+1), ∀ y ∈ f.bypass (i+1), ∃ d : F, atom N x = d • atom N y) := by
  have other {y : ι} (hy : y ∈ f.bypass (i+1)) : y ∉ f.bypass i :=
    fun hx => mul_ne_zero hx.1 hy.2 (f.reverse y i)
  let I (x : ι) := if x ∈ f.bypass i then f.v x (i+1+1) else f.v x i
  let O (x : ι) := if x ∈ f.bypass i then f.u x (i+1) else f.u x (i+1+1)
  have ex (x : ι) (hx : x ∈ f.bypass i) : I x * O x = 0 := by
    simpa only [I,O,if_pos hx] using (f.profile hx).excl
  have ey (y : ι) (hy : y ∈ f.bypass (i+1)) : I y * O y = 0 := by
    simpa only [I,O,if_neg (other hy),turn] using (f.profile hy).excl
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := b
  have edge (x) (hx : x ∈ f.bypass i) (y) (hy : y ∈ f.bypass (i+1)) :
      (1 + f.u s i * I y - O x / f.u t (i+1)) * (1 + O y * I x) = 0 := by
    simp only [I,O,if_pos hx,if_neg (other hy),f.main_eq hs hx,f.main_eq ht hy]
    exact f.cross_zero hx hy
  rcases uniform_interface ⟨s,hs⟩ ⟨t,ht⟩ _ _ (f.profile hs).un (f.profile ht).un
      I O ex ey edge with h|h
  · left
    intro x hx y hy
    apply f.same_atom hx hy
    simpa only [I,O,if_pos hx,if_pos hy] using h x hx y hy
  · right
    intro x hx y hy
    apply f.same_atom hx hy
    simpa only [I,O,if_neg (other hx),if_neg (other hy),turn] using h x hx y hy

end Sic4.DyadSplit.Frame
