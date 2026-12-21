import Sic4.FixedBound

/-! A common projective profile over independent anchor lines has
multiplicity at most two, with no restriction on the anchor signs. -/
namespace Sic4.SIC
open Matrix
open scoped Matrix

private theorem reverse_overlap (x y : Vec) : star (overlap x y) = overlap y x := by
  rw [overlap, overlap, ← Matrix.star_dotProduct]

theorem fiber_le_two (S : SIC) (b : Fin 4 → Label) (hb : Function.Injective b)
    (t : Fin 4 → ℂ) (ht : t 0 = 1) (F : Finset Label)
    (hf : ∀ x ∈ F, ∀ i, overlap (S.v (b i)) (S.v x) =
      t i * overlap (S.v (b 0)) (S.v x)) : F.card ≤ 2 := by
  by_contra! h
  have card : Fintype.card (Fin 3) ≤ Fintype.card F := by
    rw [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le card
  let a : Fin 3 → Label := fun i => (e i).val
  have ha : Function.Injective a := Subtype.val_injective.comp e.injective
  let c : Fin 3 → Label := fun j => b j.castSucc
  have hc : Function.Injective c := hb.comp (Fin.castSucc_injective 3)
  have orth (i j : Fin 3) :
      overlap (S.v (a i)) (S.v (c j) - star (t j.castSucc / t 0) • S.v (c 0)) = 0 := by
    have eq := congrArg star (hf (a i) (e i).property j.castSucc)
    rw [reverse_overlap, StarMul.star_mul, reverse_overlap, mul_comm] at eq
    rw [ht, div_one, overlap, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    exact sub_eq_zero.mpr eq
  exact S.no_three_orthogonal_differences c a hc ha _ _
    (fun i => orth i 1) (fun i => orth i 2)

end Sic4.SIC
