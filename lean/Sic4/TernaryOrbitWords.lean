import Sic4.TernaryWord
import Sic4.TernaryPointed

/-! Orbit sums of labelled monomials separate the pointed charts
in characteristic zero. The group order need not be a residue unit. -/
noncomputable section
namespace Sic4.SIC
open Finset
open scoped Classical

abbrev RootPerm (a : Label) := {e : Equiv.Perm Label // e a = a}

def renameWord (e : Equiv.Perm Label) (w : List Letter) : List Letter :=
  w.map fun l => (e l.1, e l.2)

variable {a : Label}

def chartCopy (X : PointedChart a) (e : RootPerm a) : shapeChart a := by
  let G := X.out.val
  have g : G ∈ shapeChart a := X.out.property
  refine ⟨G.submatrix e.val e.val,⟨(Matrix.rank_submatrix_le _ _ _).trans g.1,
    fun i => g.2.1 _,fun i j ne => g.2.2.1 _ _ (e.val.injective.ne ne),?_⟩⟩
  intro i
  rw [Matrix.submatrix_apply,e.property,g.2.2.2]

theorem copy_point (X : PointedChart a) (e : RootPerm a) :
    Quotient.mk (keepMark a) (chartCopy X e) = X := by
  refine Eq.trans ?_ (Quotient.out_eq X)
  exact Quotient.sound ⟨e.val,e.property,rfl⟩

private def rightPerm (p : RootPerm a) : Equiv.Perm (RootPerm a) :=
  have inv : p.val⁻¹ a = a := by rw [Equiv.Perm.inv_eq_iff_eq,p.property]
  { toFun := fun e => ⟨e.val * p.val,by rw [Equiv.Perm.mul_apply,p.property,e.property]⟩
    invFun := fun e => ⟨e.val * p.val⁻¹,by rw [Equiv.Perm.mul_apply,inv,e.property]⟩
    left_inv := fun _ => Subtype.ext (mul_inv_cancel_right _ _)
    right_inv := fun _ => Subtype.ext (inv_mul_cancel_right _ _) }

variable {I : Type} [Fintype I] (P : I → PointedChart a)

def orbitWords : (I → ℂ) →ₗ[ℂ] (List Letter → ℂ) where
  toFun c w := ∑ d : I × RootPerm a, c d.1 * wordVal (chartCopy (P d.1) d.2).val w
  map_add' c d := by
    funext w
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' c d := by
    funext w
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_assoc]

theorem orbit_invariant (c : I → ℂ) (e : RootPerm a) (w : List Letter) :
    orbitWords P c (renameWord e.val w) = orbitWords P c w := by
  refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl I) (rightPerm e)) _ _ ?_
  rintro ⟨i,p⟩
  simp only [wordVal,renameWord,List.map_map]
  rfl

theorem orbit_injective (inj : Function.Injective P) : Function.Injective (orbitWords P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c zero
  let M (d : I × RootPerm a) := (chartCopy (P d.1) d.2).val
  have hz (w) : ∑ d, c d.1 * wordVal (M d) w = 0 := congrFun zero w
  funext k
  let u : I × RootPerm a := (k,⟨1,rfl⟩)
  let s := univ.filter fun d => M d = M u
  have pos : 0 < s.card := card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have he (d : I × RootPerm a) (hd : d ∈ s) : c d.1 = c k := by
    have q : chartCopy (P d.1) d.2 = chartCopy (P k) u.2 :=
      Subtype.ext (mem_filter.mp hd).2
    exact congrArg c (inj ((copy_point _ _).symm.trans
      ((congrArg (Quotient.mk (keepMark a)) q).trans (copy_point _ _))))
  have h := word_separates M (fun d => c d.1) hz (M u)
  rw [← sum_filter] at h
  change ∑ d ∈ s, c d.1 = 0 at h
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr pos.ne')

end Sic4.SIC
