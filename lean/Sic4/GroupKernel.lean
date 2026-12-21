import Sic4.GroupSign

/-! The sign kernel has a two-dimensional fixed space. Its elements outside
the central pair have order at most four, and order-four lifts have a
two-point orbit under conjugation by the kernel. -/

noncomputable section
namespace Sic4.SIC.LiftFamily
open Matrix
open scoped Matrix

variable {S : SIC} {A : Subgroup (Equiv.Perm Label)} (F : LiftFamily S A)

theorem rho_adjoint (g : A) (M : Mat) : F.rho g Mᴴ = (F.rho g M)ᴴ := by
  rw [rho, rho, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem outside {B : Type} [Group B] {K : Subgroup B} (hi : K.index = 2) :
    ∃ b : B, b ∉ K := by
  obtain ⟨b, hb⟩ := Subgroup.index_eq_two_iff.mp hi
  refine ⟨b, ?_⟩
  have hh := hb 1
  rw [one_mul, xor_iff_iff_not] at hh
  exact fun h => hh.mp h K.one_mem

theorem index_two_sum {B : Type} [Group B] (φ : B →* A) (K : Subgroup B)
    (hi : K.index = 2) (M : Mat) (hm : ∀ k ∈ K, F.rho (φ k) M = M)
    (a : B) (ha : a ∉ K) (g : B) :
    F.rho (φ g) (M + F.rho (φ a) M) = M + F.rho (φ a) M := by
  have eo (b : B) (hb : b ∉ K) : F.rho (φ b) M = F.rho (φ a) M := by
    have e : a⁻¹ * b ∈ K := by
      rw [Subgroup.mul_mem_iff_of_index_two hi, K.inv_mem_iff]
      exact iff_of_false ha hb
    calc
      _ = F.rho (φ (a * (a⁻¹ * b))) M := by rw [mul_inv_cancel_left]
      _ = _ := by rw [map_mul, F.rho_prod, hm _ e]
  rw [F.rho_add, ← F.rho_prod, ← map_mul]
  by_cases hg : g ∈ K
  · have hga : g*a ∉ K := by rw [K.mul_mem_cancel_left hg]; exact ha
    rw [hm g hg, eo (g*a) hga]
  · have hga : g*a ∈ K := (Subgroup.mul_mem_iff_of_index_two hi).mpr (iff_of_false hg ha)
    rw [hm (g*a) hga, eo g hg, add_comm]

/-- A matrix fixed by the sign kernel and orthogonal to the identity and
the central lift vanishes. This avoids decomposing the regular representation. -/
theorem kernel_zero (ha : A ≤ S.symmetryGroup) (hc : Nat.card A = 16)
    (z : A) (hz : z ∈ Subgroup.center A) (ho : orderOf z = 2)
    (M : Mat) (hm : ∀ g ∈ F.fixes (F.U z), F.rho g M = M)
    (htr : M.trace = 0) (hzt : ((F.U z)ᴴ * M).trace = 0) : M = 0 := by
  have hi := (F.sign_kernel ha hc z hz ho).1
  have both (g : A) : F.rho g ((F.U z)ᴴ * M) = (F.U z)ᴴ * M := by
    rw [F.rho_mul, F.rho_adjoint]
    by_cases hg : g ∈ F.fixes (F.U z)
    · rw [(F.mem_fixes g _).mp hg, hm g hg]
    · have hzero : M + F.rho g M = 0 :=
        F.invariant_zero ha hc _ (F.index_two_sum (MonoidHom.id A) _ hi M hm g hg)
          (by rw [trace_add, F.rho_trace, htr, zero_add])
      rw [(F.rho_sign z hz ho g).resolve_left hg, eq_neg_of_add_eq_zero_right hzero,
        conjTranspose_neg, neg_mul_neg]
  have eq := F.invariant_zero ha hc _ both hzt
  calc
    M = F.U z * ((F.U z)ᴴ * M) := by rw [← Matrix.mul_assoc, F.rev, one_mul]
    _ = _ := by rw [eq, mul_zero]

/-- Every lift outside the central pair has a nontrivial orbit under the kernel. -/
theorem proper_orbit (ha : A ≤ S.symmetryGroup) (hc : Nat.card A = 16)
    (z : A) (hz : z ∈ Subgroup.center A) (ho : orderOf z = 2)
    (a : A) (an : a ≠ 1) (az : a ≠ z) :
    1 < ((F.fixes (F.U a)).subgroupOf (F.fixes (F.U z))).index := by
  have ne : (F.fixes (F.U a)).subgroupOf (F.fixes (F.U z)) ≠ ⊤ := by
    intro e
    have hh : ∀ g ∈ F.fixes (F.U z), F.rho g (F.U a) = F.U a := by
      intro g hg
      exact show (⟨g, hg⟩ : F.fixes (F.U z)) ∈
        (F.fixes (F.U a)).subgroupOf (F.fixes (F.U z)) by rw [e]; trivial
    exact F.U_ne_zero a (F.kernel_zero ha hc z hz ho _ hh (F.U_traceless ha hc a an)
      (S.orthogonal_lifts ha hc z a az.symm _ _ (F.unit z) (F.unit a) (F.rays z) (F.rays a)))
  exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨Subgroup.index_ne_zero_of_finite, mt Subgroup.index_eq_one.mp ne⟩

theorem kernel_order_bound (ha : A ≤ S.symmetryGroup) (hc : Nat.card A = 16)
    (z : A) (hz : z ∈ Subgroup.center A) (ho : orderOf z = 2)
    (a : A) (ak : a ∈ F.fixes (F.U z)) (an : a ≠ 1) (az : a ≠ z) :
    orderOf a ≤ 4 ∧
    (orderOf a = 4 → ((F.fixes (F.U a)).subgroupOf (F.fixes (F.U z))).index = 2) := by
  let K := (F.fixes (F.U a)).subgroupOf (F.fixes (F.U z))
  have hs : (⟨a, ak⟩ : F.fixes (F.U z)) ∈ K := F.self_mem a
  have hd := K.orderOf_dvd_natCard hs
  rw [← Subgroup.orderOf_coe] at hd
  change orderOf a ∣ Nat.card K at hd
  have hl := Nat.le_of_dvd Nat.card_pos hd
  have e : K.index * Nat.card K = 8 :=
    K.index_mul_card.trans (F.sign_kernel ha hc z hz ho).2
  have hi : 1 < K.index := F.proper_orbit ha hc z hz ho a an az
  have h4 : Nat.card K ≤ 4 := by nlinarith
  exact ⟨hl.trans h4, fun h => by
    change K.index = 2
    rw [show Nat.card K = 4 by omega] at e
    omega⟩


theorem kernel_anti (ha : A ≤ S.symmetryGroup) (hc : Nat.card A = 16)
    (z : A) (hz : z ∈ Subgroup.center A) (ho : orderOf z = 2)
    (a : A) (ak : a ∈ F.fixes (F.U z)) (ao : orderOf a = 4) :
    ∃ b ∈ F.fixes (F.U z), b ∉ F.fixes (F.U a) ∧ F.rho b (F.U a) = -F.U a := by
  have an : a ≠ 1 := by intro e; rw [e, orderOf_one] at ao; contradiction
  have az : a ≠ z := by intro e; rw [e, ho] at ao; contradiction
  let H := F.fixes (F.U z)
  let K := (F.fixes (F.U a)).subgroupOf H
  have hi : K.index = 2 := (F.kernel_order_bound ha hc z hz ho a ak an az).2 ao
  obtain ⟨b, hb⟩ := outside hi
  refine ⟨b.val, b.property, hb, ?_⟩
  have ht := F.U_traceless ha hc a an
  have hzt := S.orthogonal_lifts ha hc z a az.symm _ _ (F.unit z) (F.unit a) (F.rays z) (F.rays a)
  have he : F.rho b.val (F.U z) = F.U z := b.property
  have hm (g : A) (hg : g ∈ H) :
      F.rho g (F.U a + F.rho b.val (F.U a)) = F.U a + F.rho b.val (F.U a) :=
    F.index_two_sum H.subtype K hi _ (fun _ hk => hk) b hb ⟨g, hg⟩
  apply eq_neg_of_add_eq_zero_right
  refine F.kernel_zero ha hc z hz ho _ hm ?_ ?_
  · rw [trace_add, F.rho_trace, ht, zero_add]
  · have e := F.rho_trace b.val ((F.U z)ᴴ * F.U a)
    rw [F.rho_mul, F.rho_adjoint, he, hzt] at e
    rw [mul_add, trace_add, hzt, e, zero_add]

theorem anti_commutes (a b : A) (h : F.rho b (F.U a) = -F.U a) :
    Commute a b := by
  change a * b = b * a
  apply Subtype.ext
  apply Equiv.Perm.ext
  intro i
  apply S.independent.injective
  have e : F.rho b (F.rho a (S.P i)) = F.rho a (F.rho b (S.P i)) := by
    change F.rho b (F.U a * S.P i * (F.U a)ᴴ) = F.U a * F.rho b (S.P i) * (F.U a)ᴴ
    rw [F.rho_mul, F.rho_mul, F.rho_adjoint, h, conjTranspose_neg, neg_mul, neg_mul_neg]
  rw [← F.rho_prod, ← F.rho_prod, F.rho_P, F.rho_P] at e
  exact e.symm

end Sic4.SIC.LiftFamily
