import Sic4.GroupAction
import Mathlib.GroupTheory.Sylow

/-! A transitive SIC symmetry group contains a regular group of order sixteen.
Only the fixed-point theorem for involutions is used in this reduction. -/

namespace Sic4.SIC
open MulAction Matrix
open scoped Matrix

variable (S : SIC) {A G : Subgroup (Equiv.Perm Label)}

theorem regular_stabilizer (ha : A ≤ S.symmetryGroup) (hc : Nat.card A = 16)
    (i : Label) : Nat.card (stabilizer A i) = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hp := IsPGroup.of_card (p := 2) (n := 4) hc
  rcases (hp.to_subgroup (stabilizer A i)).card_eq_or_dvd with he | hd
  · exact he
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 hd
  have ho : orderOf (g.val.val : Equiv.Perm Label) = 2 := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hg]
  have hi : i ∈ fixed g.val.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.property⟩
  have h0 := S.involution_fixed_card _ (ha g.val.property) ho
  exact False.elim ((Finset.card_pos.mpr ⟨i, hi⟩).ne' h0)

theorem regular_action (ha : A ≤ S.symmetryGroup) (hc : Nat.card A = 16) (i : Label) :
    Function.Bijective (fun g : A => g.val i) := by
  haveI := (Nat.card_eq_one_iff_unique.mp (S.regular_stabilizer ha hc i)).1
  have hinj : Function.Injective (fun g : A => g.val i) := by
    intro g h he
    have hm : h⁻¹ * g ∈ stabilizer A i := by
      rw [mem_stabilizer_iff, MulAction.mul_smul, show g • i = h • i from he, inv_smul_smul]
    have eq := Subsingleton.elim (⟨h⁻¹ * g, hm⟩ : stabilizer A i) 1
    exact (inv_mul_eq_one.mp (congrArg Subtype.val eq)).symm
  exact hinj.bijective_of_nat_card_le (by rw [hc, Nat.card_eq_fintype_card, Fintype.card_fin])

/-- Every transitive subgroup contains a sharply transitive subgroup of order sixteen. -/
theorem regular_subgroup (hG : G ≤ S.symmetryGroup) (ht : IsPretransitive G Label) :
    ∃ A : Subgroup (Equiv.Perm Label), A ≤ G ∧ Nat.card A = 16 ∧
      ∀ i : Label, Function.Bijective (fun g : A => g.val i) := by
  have eq := Nat.card_congr (orbitProdStabilizerEquivGroup G (0 : Label))
  rw [Nat.card_prod, orbit_eq_univ, Nat.card_univ,
    show Nat.card Label = 16 by rw [Nat.card_eq_fintype_card, Fintype.card_fin]] at eq
  have hd : 2^4 ∣ Nat.card G := ⟨_, eq.symm⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 2 hd
  have hle : K.map G.subtype ≤ G := Subgroup.map_subtype_le K
  have hc : Nat.card (K.map G.subtype) = 16 := by
    rw [Subgroup.card_map_of_injective G.subtype_injective, hK]
    decide
  exact ⟨_, hle, hc, S.regular_action (hle.trans hG) hc⟩

theorem central_involution (hc : Nat.card A = 16) :
    ∃ z : A, z ∈ Subgroup.center A ∧ orderOf z = 2 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hp := IsPGroup.of_card (p := 2) (n := 4) hc
  haveI : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  haveI := hp.center_nontrivial
  have hd := (hp.to_subgroup (Subgroup.center A)).card_eq_or_dvd.resolve_left
    Finite.one_lt_card.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 hd
  exact ⟨z.val, z.property, (Subgroup.orderOf_coe z).trans hz⟩

/-- Distinct lifts from any order-sixteen group of symmetries are pairwise
orthogonal in the trace pairing. No choice or normalization is needed. -/
theorem orthogonal_lifts (ha : A ≤ S.symmetryGroup) (hc : Nat.card A = 16)
    (g h : A) (hn : g ≠ h) (U V : Mat)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hg : S.PermutesRays U g.val) (hh : S.PermutesRays V h.val) :
    (Uᴴ * V).trace = 0 := by
  let σ : Equiv.Perm Label := g.val⁻¹ * h.val
  have free (i : Label) : σ i ≠ i := by
    intro hi
    have he : h.val i = g.val i := by simpa [σ] using congrArg g.val hi
    exact hn ((S.regular_action ha hc i).injective he.symm)
  have emp : fixed σ = ∅ := by ext i; simp [fixed, free i]
  have act (i : Label) : (Uᴴ * V) * S.P i * (Uᴴ * V)ᴴ = S.P (σ i) := by
    have hgi := S.projector_action hg (σ i)
    rw [show g.val (σ i) = h.val i by simp [σ]] at hgi
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ V, Matrix.mul_assoc Uᴴ (V * S.P i), S.projector_action hh i, ← hgi]
    simp only [← Matrix.mul_assoc, hu, one_mul]
    rw [Matrix.mul_assoc, hu, mul_one]
  have unit : Uᴴ * V * (Uᴴ * V)ᴴ = 1 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ V, Matrix.mul_eq_one_comm.mp hv, mul_one, hu]
  have he := S.fixed_normSq (Uᴴ * V) σ unit act
  rw [emp, Finset.card_empty, Nat.cast_zero] at he
  exact Complex.normSq_eq_zero.mp he.symm

end Sic4.SIC
