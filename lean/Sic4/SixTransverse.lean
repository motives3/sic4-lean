import Sic4.SixDelta

/-! A nonsingular six-label incidence at every SIC vector. -/
noncomputable section
namespace Sic4.Six
open Matrix
open scoped Matrix

private def grad (x : Vec) : Mat →ₗ[ℂ] Row where
  toFun A := Sum.elim (star x ᵥ* A) (A *ᵥ x)
  map_add' A B := by
    funext j
    cases j <;> simp [vecMul_add, add_mulVec]
  map_smul' c A := by
    funext j
    cases j <;> simp [vecMul_smul, smul_mulVec]

private def incidence (S : SIC) (x : Vec) (j : Label) : Row :=
  grad x ((5 : ℂ) • S.P j - 1)

private theorem full_span (S : SIC) (x : Vec) (unit : star x ⬝ᵥ x = 1) :
    ⊤ ≤ Submodule.span ℂ ({left (star x), right x} ∪ Set.range (incidence S x)) := by
  let L := Submodule.span ℂ ({left (star x), right x} ∪ Set.range (incidence S x))
  have vl : left (star x) ∈ L := Submodule.subset_span (Or.inl (by simp))
  have vr : right x ∈ L := Submodule.subset_span (Or.inl (by simp))
  have one : grad x 1 ∈ L := by
    have e : grad x 1 = left (star x) + right x := by
      funext i
      cases i <;> simp [grad, left, right]
    rw [e]
    exact L.add_mem vl vr
  have rays (j : Label) : grad x (S.P j) ∈ L := by
    have e : incidence S x j ∈ L := Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    rw [incidence, map_sub, map_smul] at e
    have sum := L.add_mem e one
    rw [sub_add_cancel] at sum
    have div := L.smul_mem (5 : ℂ)⁻¹ sum
    rwa [inv_smul_smul₀ (by norm_num : (5 : ℂ) ≠ 0)] at div
  have all (A : Mat) : grad x A ∈ L := by
    obtain ⟨c, h⟩ := S.expansion A
    rw [← h, map_sum]
    exact L.sum_mem fun j _ => by rw [map_smul]; exact L.smul_mem _ (rays j)
  have first (u : Vec) : left u ∈ L := by
    have e : grad x (vecMulVec x u) = left u + (u ⬝ᵥ x) • right x := by
      funext i
      cases i <;> simp [grad, left, right, vecMul_vecMulVec, vecMulVec_mulVec, unit, mul_comm]
    have h := all (vecMulVec x u)
    rw [e] at h
    simpa only [add_sub_cancel_right] using L.sub_mem h (L.smul_mem (u ⬝ᵥ x) vr)
  have second (v : Vec) : right v ∈ L := by
    have e : grad x (vecMulVec v (star x)) = right v + (star x ⬝ᵥ v) • left (star x) := by
      funext i
      cases i <;> simp [grad, left, right, vecMul_vecMulVec, vecMulVec_mulVec, unit]
    have h := all (vecMulVec v (star x))
    rw [e] at h
    simpa only [add_sub_cancel_right] using L.sub_mem h (L.smul_mem (star x ⬝ᵥ v) vl)
  intro w _
  have split : w = left (fun i => w (Sum.inl i)) + right (fun i => w (Sum.inr i)) := by
    funext i
    cases i <;> simp [left, right]
  rw [split]
  exact L.add_mem (first _) (second _)

private theorem pair_independent (x : Vec) (unit : star x ⬝ᵥ x = 1) :
    left (star x) ≠ right x ∧ LinearIndepOn ℂ id {left (star x), right x} := by
  have nz : left (star x) ≠ 0 := by
    intro e
    have y := left_dot (star x) x 0
    rw [e, zero_dotProduct, unit] at y
    exact zero_ne_one y
  have mult (c : ℂ) : c • left (star x) ≠ right x := by
    intro e
    have y := congrArg (fun u : Row => u ⬝ᵥ Sum.elim (0 : Vec) (star x)) e
    dsimp only at y
    rw [smul_dotProduct, left_dot, right_dot, dotProduct_zero, smul_zero,
      dotProduct_comm x, unit] at y
    exact zero_ne_one y
  have ne : left (star x) ≠ right x := by simpa using mult 1
  exact ⟨ne, (linearIndepOn_pair_iff id ne nz).mpr mult⟩

private theorem align {J : Type} (e : I ≃ J) (a b : J) (ab : a ≠ b) :
    ∃ p : I ≃ J, p r = a ∧ p s = b := by
  classical
  let p := e.trans (Equiv.swap (e r) a)
  have pr : p r = a := Equiv.swap_apply_left _ _
  have ps : p r ≠ p s := fun h => rs (p.injective h)
  refine ⟨p.trans (Equiv.swap (p s) b), ?_, Equiv.swap_apply_left _ _⟩
  rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ps (pr ▸ ab : p r ≠ b), pr]

private theorem choose_rows (u v : Row) (ne : u ≠ v)
    (ind : LinearIndepOn ℂ id {u,v}) (w : Label → Row)
    (full : ⊤ ≤ Submodule.span ℂ ({u,v} ∪ Set.range w)) :
    ∃ t : I → Label,
      IsUnit (((Matrix.of (fun i => w (t i))).updateRow r u).updateRow s v) := by
  classical
  let D : Set Row := {u,v} ∪ Set.range w
  have sub : ({u,v} : Set Row) ⊆ D := Set.subset_union_left
  let B := ind.extend sub
  have finite : D.Finite := (Set.finite_singleton v |>.insert u).union (Set.finite_range w)
  letI : Fintype B := (finite.subset (ind.extend_subset sub)).fintype
  let basis : Module.Basis B ℂ Row := Module.Basis.extendLe ind sub full
  have card : Fintype.card I = Fintype.card B := by
    rw [← Module.finrank_eq_card_basis basis, Module.finrank_pi]
  let a : B := ⟨u, ind.subset_extend sub (by simp)⟩
  let b : B := ⟨v, ind.subset_extend sub (by simp)⟩
  obtain ⟨p, pr, ps⟩ := align (Fintype.equivOfCardEq card) a b
    (fun h => ne (congrArg Subtype.val h))
  have pick (i : I) : ∃ j : Label, i ≠ r → i ≠ s → w j = (p i).val := by
    by_cases ir : i = r
    · exact ⟨0, fun h => (h ir).elim⟩
    by_cases is' : i = s
    · exact ⟨0, fun _ h => (h is').elim⟩
    have mem : (p i).val ∈ D := ind.extend_subset sub (p i).property
    rcases mem with e | ⟨j,hj⟩
    · rcases Set.mem_insert_iff.mp e with eu | ev
      · exact (ir (p.injective ((show p i = a from Subtype.ext eu).trans pr.symm))).elim
      · exact (is' (p.injective ((show p i = b from Subtype.ext ev).trans ps.symm))).elim
    · exact ⟨j, fun _ _ => hj⟩
  choose t ht using pick
  refine ⟨t, Matrix.linearIndependent_rows_iff_isUnit.mp ?_⟩
  have rows : (((Matrix.of (fun i => w (t i))).updateRow r u).updateRow s v).row =
      (Subtype.val : B → Row) ∘ p := by
    funext i
    change ((Matrix.of (fun j => w (t j))).updateRow r u).updateRow s v i = (p i).val
    by_cases ir : i = r
    · subst i
      rw [updateRow_ne rs, updateRow_self, pr]
    by_cases is' : i = s
    · subst i
      rw [updateRow_self, ps]
    rw [updateRow_ne is', updateRow_ne ir]
    exact ht i ir is'
  rw [rows]
  have hi : LinearIndependent ℂ (Subtype.val : B → Row) :=
    (ind.linearIndepOn_extend sub).linearIndependent
  exact hi.comp p p.injective

/-- At every ray, six of the incidence rows complete the two fixed
rows to a nonsingular matrix. -/
theorem transverse (S : SIC) (i : Label) : ∃ t : I → Label, jac (measure S t) (S.v i) ≠ 0 := by
  let x := S.v i
  have unit : star x ⬝ᵥ x = 1 := S.unit i
  obtain ⟨ne, ind⟩ := pair_independent x unit
  obtain ⟨t, ht⟩ := choose_rows _ _ ne ind (incidence S x) (full_span S x unit)
  refine ⟨t, ?_⟩
  unfold jac border pair
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  exact ht

end Sic4.Six
