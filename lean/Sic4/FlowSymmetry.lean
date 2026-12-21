import Sic4.FlowTable
import Sic4.AntiClassification

/-! Antiunitary relabelling cancels the two orientations on every marked subset. -/
noncomputable section
namespace Sic4.Flow
open Finset Sic4.SIC

private def post {B : Finset Label} (σ : Equiv.Perm Label) (x : Copies B) : Copies B :=
  ⟨cut B (σ * lift x), σ * lift x, rfl⟩

private theorem post_lift {B : Finset Label} (σ : Equiv.Perm Label) (x : Copies B)
    (i : Label) (hi : i ∈ B) : lift (post σ x) i = σ (lift x i) :=
  label_lift B (σ * lift x) i hi

private theorem post_cancel {B : Finset Label} (σ τ : Equiv.Perm Label)
    (h : σ * τ = 1) (x : Copies B) : post σ (post τ x) = x := by
  apply Subtype.ext
  have eq : cut B (lift x) = x.val := Classical.choose_spec x.property
  refine Eq.trans ?_ eq
  apply Function.Embedding.ext
  intro i
  change σ (lift (post τ x) i.val) = lift x i.val
  rw [post_lift τ x _ i.property, ← Equiv.Perm.mul_apply, h, Equiv.Perm.one_apply]

private def postPerm (B : Finset Label) (σ : Equiv.Perm Label) : Equiv.Perm (Copies B) where
  toFun := post σ
  invFun := post σ⁻¹
  left_inv := post_cancel σ⁻¹ σ (inv_mul_cancel σ)
  right_inv := post_cancel σ σ⁻¹ (mul_inv_cancel σ)

private theorem table_aligned {S : SIC} {U : Mat} {σ : Equiv.Perm Label}
  (anti : S.AntiVia U σ) (B : Finset Label) (a : Label) (ha : a ∈ B) (x : Copies B) :
    table S B a (true,x) = table S B a (false,post σ x) := by
  apply Matrix.ext
  intro i j
  simp only [table,Matrix.of_apply]
  by_cases ok : keep B a (i,j)
  · rw [if_pos ok, if_pos ok]
    have hi : i ∈ B := mem_of_mem_erase ok.1
    have hj : j ∈ B := mem_of_mem_erase ok.2.1
    change S.conjugateFrame.chartGram (lift x a) (lift x i) (lift x j) =
      S.chartGram (lift (post σ x) a) (lift (post σ x) i) (lift (post σ x) j)
    rw [post_lift σ x a ha,post_lift σ x i hi,post_lift σ x j hj]
    have eq := (S.conjugateFrame_triple (lift x a) (lift x i) (lift x j)).trans
      (anti.triples _ _ _)
    simp only [chart_triple,σ.injective.eq_iff] at eq
    refine mul_right_cancel₀ ?_ eq
    split <;> norm_num
  · rw [if_neg ok,if_neg ok]

private theorem signed_vanish {I : Type} [Fintype I] (e : Equiv.Perm I)
    (u : Bool × I → ℂ) (eq : ∀ i, u (true,i) = u (false,e i)) :
    (∑ x : Bool × I, (if x.1 then (-1 : ℂ) else 1) * u x) = 0 := by
  have same : (∑ x : I, u (true,x)) = ∑ x : I, u (false,x) :=
    Fintype.sum_equiv e _ _ eq
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [sum_neg_distrib,same]

theorem standard_zero (S : SIC) (h : S.IsStandard) (B : Finset Label) (a : Label)
    (ha : a ∈ B) (w : List SIC.Letter) : difference S B a w = 0 := by
  obtain ⟨U,σ,anti⟩ := S.standard_iff_anti.mp h
  refine signed_vanish (postPerm B σ) (fun x => wordVal (table S B a x) w) ?_
  intro x
  exact congrArg (fun M => wordVal M w) (table_aligned anti B a ha x)

end Sic4.Flow
