import Sic4.DyadSpaces
import Sic4.PoleMoments

/-! Relating dyads in a full-rank factorization to the two-step matrices. -/

namespace Sic4.DyadSplit

open Matrix Module PoleMoments

variable {ι κ F : Type} [Field F] [Fintype ι] [Fintype κ]
  {N : Matrix ι ι F} {X : Matrix ι κ F} {Y : Matrix κ ι F}

/-- A single injection identifies the two spans for every set of labels. -/
private theorem sandwich_spaces (fac : X * Y = N) (hr : N.rank = Fintype.card κ) :
    ∃ Q : Matrix κ κ F →ₗ[F] Matrix ι ι F, Function.Injective Q ∧
      ∀ H : Set ι, space N H = (Submodule.span F (dyad X Y '' H)).map Q := by
  subst N
  let Q : Matrix κ κ F →ₗ[F] Matrix ι ι F := {
    toFun := fun M => X * M * Y
    map_add' := fun M L => by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun r M => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have he : Q ∘ dyad X Y = atom (X * Y) := by
    funext i
    ext a b
    exact two_step X Y i a b
  refine ⟨Q, sandwich_injective hr, ?_⟩
  intro H
  rw [space, Submodule.map_span, ← Set.image_comp, he]

theorem sandwich_dim (fac : X * Y = N) (hr : N.rank = Fintype.card κ) (H : Set ι) :
    finrank F (space N H) = finrank F (Submodule.span F (dyad X Y '' H)) := by
  obtain ⟨Q, hi, he⟩ := sandwich_spaces fac hr
  rw [he H]
  exact (Submodule.equivMapOfInjective Q hi _).finrank_eq.symm

theorem sandwich_sep (fac : X * Y = N) (hr : N.rank = Fintype.card κ)
    {H G : Set ι} (d : Disjoint (space N H) (space N G)) :
    Disjoint (Submodule.span F (dyad X Y '' H)) (Submodule.span F (dyad X Y '' G)) := by
  obtain ⟨Q, hi, he⟩ := sandwich_spaces fac hr
  rw [he H, he G] at d
  apply Submodule.disjoint_def.mpr
  intro M hH hG
  apply hi
  rw [map_zero]
  exact Submodule.disjoint_def.mp d (Q M) ⟨M, hH, rfl⟩ ⟨M, hG, rfl⟩

end Sic4.DyadSplit
