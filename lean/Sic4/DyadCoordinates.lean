import Sic4.DyadTrace
import Sic4.DyadSeven

/-! A seven-coordinate isotropic system and three additional coordinates
recover the dyads when bypasses are confined to one triangle edge. -/
noncomputable section
namespace Sic4.DyadSplit.Frame
open Matrix Module
open scoped Classical
variable {ι F : Type} [Field F] {N : Matrix ι ι F} (f : Frame N) {k : Fin 3}

def seven : Matrix ι (Fin 7) F :=
  Matrix.of fun x => ![f.left x 0, f.left x 1, f.left x 2,
    f.right x 0, f.right x 1, f.right x 2, f.center x]

def coords : Matrix ι (Fin 7 ⊕ Fin 3) F :=
  Matrix.fromCols f.seven (Matrix.of f.corner)

theorem coords_low [Fintype ι] [NeZero (2 : F)] (h : f.Sparse k) : f.coords.rank ≤ 6 := by
  apply append_three
  apply seven_rank
  intro i j
  have hh := f.isotropic h i j
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at hh
  simp [seven]
  linear_combination hh

private theorem fixed_right (x a : ι) (j : Fin 3) :
    (∑ i, f.A a i * f.B x i) * f.A x j =
      f.A a j * (f.A x j * f.B x j) + f.A a (j+1+1) * f.corner x j := by
  have shift : (∑ i, f.A a i * f.B x i) =
      ∑ i, f.A a (i+j) * f.B x (i+j) :=
    (Equiv.sum_comp (Equiv.addRight j) (fun i => f.A a i * f.B x i)).symm
  rw [shift,Fin.sum_univ_three,zero_add,add_comm 1 j,add_comm 2 j]
  have two : j+2=j+1+1 := by rw [add_assoc]; rfl
  rw [two]
  unfold corner
  linear_combination f.A a (j+1) * f.reverse x j

private theorem top_product (h : f.Sparse k) (x a b : ι) :
    (∑ i, f.A a i * f.B x i) * (∑ j, f.A x j * f.B b j) =
      (∑ j, f.A a (j+1+1) * f.corner x j * f.B b j) -
        f.A a k * f.center x * f.B b k := by
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, f.fixed_right x a, add_mul]
  rw [Finset.sum_add_distrib]
  have only : (∑ j, f.A a j * (f.A x j * f.B x j) * f.B b j) =
      -(f.A a k * f.center x * f.B b k) := by
    rw [Finset.sum_eq_single k,f.sparse_diag h]
    · ring
    · intro j _ hj
      rw [h j hj,mul_zero,zero_mul]
    · exact fun p => (p (Finset.mem_univ _)).elim
  rw [only]
  ring

/-- Linear reconstruction of the ambient outer product. -/
def decode (k : Fin 3) : ((Fin 7 ⊕ Fin 3) → F) →ₗ[F] Matrix ι ι F where
  toFun w := Matrix.of fun a b =>
    (∑ j : Fin 3, f.A a (j+1+1) * w (.inr j) * f.B b j) -
      f.A a k * w (.inl 6) * f.B b k +
    (∑ j : Fin 3, f.A a j * w (.inl (![0,1,2] j)) * f.r b) +
    (∑ j : Fin 3, f.l a * w (.inl (![3,4,5] j)) * f.B b j) +
    f.l a * w (.inl 6) * f.r b
  map_add' u v := by
    ext a b
    simp only [Matrix.of_apply,Pi.add_apply,Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
    ring
  map_smul' t v := by
    ext a b
    simp only [Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,
      Fin.sum_univ_three]
    ring

theorem recover (h : f.Sparse k) (x : ι) :
    f.decode k (f.coords.row x) = atom N x := by
  have l (j : Fin 3) : f.coords.row x (.inl (![0,1,2] j)) = f.left x j := by
    fin_cases j <;> rfl
  have r (j : Fin 3) : f.coords.row x (.inl (![3,4,5] j)) = f.right x j := by
    fin_cases j <;> rfl
  have d : f.coords.row x (.inl 6) = f.center x := rfl
  have e (j) : f.coords.row x (.inr j) = f.corner x j := rfl
  ext a b
  change _ = N a x * N x b
  simp only [decode,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,l,r,d,e]
  rw [← f.top_product h, f.expansion a x, f.expansion x b]
  simp only [Fin.sum_univ_three,left,right,center]
  ring

theorem span_low [Fintype ι] [NeZero (2 : F)] (h : f.Sparse k) :
    finrank F (space N Set.univ) ≤ 6 := by
  have le : space N Set.univ ≤
      (Submodule.span F (Set.range f.coords.row)).map (f.decode k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact ⟨_,Submodule.subset_span (Set.mem_range_self i),f.recover h i⟩
  apply (Submodule.finrank_mono le).trans
  apply (Submodule.finrank_map_le _ _).trans
  rw [← Matrix.rank_eq_finrank_span_row]
  exact f.coords_low h

end Sic4.DyadSplit.Frame
