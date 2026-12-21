import Sic4.GroupMass
import Sic4.ThirdQuartet

/-! Every four-point orbit of a pair of commuting involutions has
positive Gram entries after dephasing at one of its lines. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable {S : SIC} {U V : Mat} {σ τ : Equiv.Perm Label}

private theorem reverse_positive {x y : Vec} (h : overlap x y = rootFive/5) :
    overlap y x = rootFive/5 := by
  rw [overlap, Matrix.star_dotProduct]
  change star (overlap x y) = _
  rw [h]
  simp [rootFive, Complex.star_def]

private theorem mapped_dephase (S : SIC) (a : Label) (X : Mat) (π : Equiv.Perm Label)
    (pa : ∀ i, X * S.P i * Xᴴ = S.P (π i)) (herm : Xᴴ = X) (free : π a ≠ a) :
    (S.dephaseAt a).v (π a) =
      (S.signHalf X rootFive a • X) *ᵥ (S.dephaseAt a).v a := by
  let T := S.dephaseAt a
  have act : S.P (π a) = X * T.P a * X := by
    rw [← pa, herm, show T.P a = S.P a from S.dephase_projector a a]
  have e : overlap (T.v (π a)) (T.v a) = rootFive/5 :=
    reverse_positive (S.dephase_row a _ free)
  have pv (i : Label) (y : Vec) : T.P i *ᵥ y = overlap (T.v i) y • T.v i := by
    rw [P, vecMulVec_mulVec]
    funext k
    exact mul_comm _ _
  have eq : T.v (π a) = rootFive • (S.P (π a) *ᵥ T.v a) := by
    have q : rootFive * (rootFive/5) = 1 := by rw [← mul_div_assoc, ← sq, sq_rootFive]; norm_num
    rw [show S.P (π a) = T.P (π a) from (S.dephase_projector a _).symm, pv]
    change T.v (π a) = rootFive • overlap (T.v (π a)) (T.v a) • T.v (π a)
    rw [e, smul_smul, q, one_smul]
  change T.v (π a) = (S.signHalf X rootFive a • X) *ᵥ T.v a
  rw [eq, act, signHalf, ← S.dephase_projector a a]
  change rootFive • ((X * T.P a * X) *ᵥ T.v a) = ((rootFive * (X * T.P a).trace) • X) *ᵥ T.v a
  rw [← mulVec_mulVec, ← mulVec_mulVec, pv, mulVec_smul, P, mul_vecMulVec,
    trace_vecMulVec, dotProduct_comm, smul_mulVec, smul_smul, overlap]

private theorem signed_unit (X : Mat) (h : Xᴴ * X = 1) (u : ℂ) (hs : u = 1 ∨ u = -1) :
    (u • X)ᴴ * (u • X) = 1 := by
  rcases hs with rfl | rfl <;> simp [h]

private theorem same_overlap {X : Mat} (h : Xᴴ * X = 1) (x y : Vec) :
    overlap (X *ᵥ x) (X *ᵥ y) = overlap x y := by
  rw [overlap, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec, overlap]

theorem JointData.orbit_positive (d : S.JointData U V σ τ) (a : Label) :
    (S.dephaseAt a).PositiveQuartet := by
  let T := S.dephaseAt a
  let A := S.signHalf U rootFive a • U
  let B := S.signHalf V rootFive a • V
  have hA : Aᴴ * A = 1 := signed_unit U d.first.unitary _ (d.first.signs a)
  have hB : Bᴴ * B = 1 := signed_unit V d.second.unitary _ (d.second.signs a)
  have sq : A * A = 1 := by
    unfold A
    rcases d.first.signs a with h | h <;> rw [h] <;> simp [d.first.square]
  have abc : A * B = B * A := by
    unfold A B
    rw [smul_mul_assoc, mul_smul_comm, d.commuting, smul_mul_assoc, mul_smul_comm, smul_comm]
  have ai : T.v (σ a) = A *ᵥ T.v a :=
    mapped_dephase S a U σ (S.projector_action d.first.action) d.first.hermitian (d.first.free a)
  have aj : T.v (τ a) = B *ᵥ T.v a :=
    mapped_dephase S a V τ (S.projector_action d.second.action) d.second.hermitian (d.second.free a)
  have act (i : Label) : U * V * S.P i * (U * V)ᴴ = S.P ((σ*τ) i) := by
    rw [conjTranspose_mul, Matrix.mul_assoc U V, ← Matrix.mul_assoc, Matrix.mul_assoc U,
      S.projector_action d.second.action, S.projector_action d.first.action]
    rfl
  have herm : (U*V)ᴴ = U*V := by
    rw [conjTranspose_mul, d.first.hermitian, d.second.hermitian, d.commuting]
  have ak : T.v ((σ*τ) a) = (A*B) *ᵥ T.v a := by
    have h := mapped_dephase S a (U*V) (σ*τ) act herm (d.free a)
    unfold A B
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← d.product_sign]
    exact h
  have ui : T.v ((σ*τ) a) = A *ᵥ T.v (τ a) := by rw [ak, aj, mulVec_mulVec]
  have vj : T.v ((σ*τ) a) = B *ᵥ T.v (σ a) := by rw [ak, ai, mulVec_mulVec, abc]
  have e1 : overlap (T.v a) (T.v (σ a)) = rootFive/5 := S.dephase_row a _ (d.first.free a)
  have e2 : overlap (T.v a) (T.v (τ a)) = rootFive/5 := S.dephase_row a _ (d.second.free a)
  have e3 : overlap (T.v a) (T.v ((σ*τ) a)) = rootFive/5 := S.dephase_row a _ (d.free a)
  have e12 : overlap (T.v (σ a)) (T.v (τ a)) = rootFive/5 := by
    rw [← same_overlap hA, ← ui, ai, mulVec_mulVec, sq, one_mulVec, e3]
  have e13 : overlap (T.v (σ a)) (T.v ((σ*τ) a)) = rootFive/5 := by
    rw [ai, ui, same_overlap hA, e2]
  have e23 : overlap (T.v (τ a)) (T.v ((σ*τ) a)) = rootFive/5 := by
    rw [aj, vj, same_overlap hB, e1]
  let b : Fin 4 → Label := ![a, σ a, τ a, (σ*τ) a]
  have edges (i j : Fin 4) (hne : i ≠ j) : overlap (T.v (b i)) (T.v (b j)) = rootFive/5 := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact e1
    · exact e2
    · exact e3
    · exact reverse_positive e1
    · exact (hne rfl).elim
    · exact e12
    · exact e13
    · exact reverse_positive e2
    · exact reverse_positive e12
    · exact (hne rfl).elim
    · exact e23
    · exact reverse_positive e3
    · exact reverse_positive e13
    · exact reverse_positive e23
    · exact (hne rfl).elim
  refine ⟨b, ?_, edges⟩
  intro i j he
  by_contra hn
  have h := edges i j hn
  rw [he, T.unit] at h
  have e : rootFive = 5 := by linear_combination -5 * h
  have bad := sq_rootFive
  rw [e] at bad
  norm_num at bad

theorem JointData.positive (d : S.JointData U V σ τ) :
    ∃ T : SIC, S.EquivalentVia T 1 ∧ T.PositiveQuartet :=
  ⟨S.dephaseAt 0, S.dephase_equivalent 0, d.orbit_positive 0⟩

theorem positive_of_transitive (S : SIC)
    (ht : MulAction.IsPretransitive S.symmetryGroup Label) :
    ∃ T : SIC, S.EquivalentVia T 1 ∧ T.PositiveQuartet := by
  obtain ⟨_, _, _, _, _, _, d⟩ := S.hermitian_pair le_rfl ht
  exact d.positive

end Sic4.SIC
