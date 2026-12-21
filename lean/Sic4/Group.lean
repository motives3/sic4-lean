import Sic4.Character
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! The finite-group part of the order bound for symmetries of a four-dimensional SIC.
The only geometric input here is a restriction on prime-order permutations.
Burnside's counting formula is applied first to each stabilizer, then to the group.
-/

namespace Sic4

open MulAction

/-- Prime-order inputs to the group argument. -/
def PrimeCycleTypes (G : Subgroup (Equiv.Perm Label)) : Prop :=
  ∀ σ ∈ G, Nat.Prime (orderOf σ) →
    (orderOf σ = 2 ∧ (fixed σ).card = 0) ∨ (orderOf σ = 3 ∧ (fixed σ).card = 1)

namespace PrimeCycleTypes

variable {G : Subgroup (Equiv.Perm Label)}

/-- Passing to a prime-order power preserves every fixed label. -/
theorem fixed_le_one (h : PrimeCycleTypes G) (σ : Equiv.Perm Label)
    (hg : σ ∈ G) (hne : σ ≠ 1) : (fixed σ).card ≤ 1 := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hne)
  let n := orderOf σ / p
  have he : orderOf (σ ^ n) = p := orderOf_pow_orderOf_div (orderOf_pos σ).ne' hd
  have incl : fixed σ ⊆ fixed (σ ^ n) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have hpw (t : ℕ) : (σ ^ t) i = i := by
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ, Equiv.Perm.mul_apply, hi', ih]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw n⟩
  apply (Finset.card_le_card incl).trans
  rcases h _ (G.pow_mem hg n) (he.symm ▸ hp) with h2 | h3
  · rw [h2.2]; decide
  · exact h3.2.le

private theorem fixed_card (σ : Equiv.Perm Label) :
    Nat.card (fixedBy Label σ) = (fixed σ).card := by
  change Nat.card {i : Label // σ i = i} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private theorem label_card : Nat.card Label = 16 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem fixed_id {H : Type*} [Group H] [MulAction H Label] :
    Nat.card (fixedBy Label (1 : H)) = 16 := by
  have he : fixedBy Label (1 : H) = Set.univ := by
    ext x
    exact iff_of_true (mem_fixedBy.mpr (one_smul H x)) (Set.mem_univ x)
  rw [he, Nat.card_univ, label_card]

private theorem count_orbits (H : Type*) [Group H] [Fintype H] [MulAction H Label] :
    (∑ g : H, Nat.card (fixedBy Label g)) =
      Nat.card (orbitRel.Quotient H Label) * Nat.card H := by
  have eq := Nat.card_congr (sigmaFixedByEquivOrbitsProdGroup H Label)
  rwa [Nat.card_sigma, Nat.card_prod] at eq

theorem stabilizer_dvd_fifteen (h : PrimeCycleTypes G) (i : Label) :
    Nat.card (stabilizer G i) ∣ 15 := by
  classical
  let H := stabilizer G i
  letI : Fintype H := Fintype.ofFinite H
  have term (g : H) :
      Nat.card (fixedBy Label g) = (if g = 1 then 15 else 0) + 1 := by
    split
    · subst g
      exact fixed_id
    · rename_i hn
      let σ := ((g.val : G) : Equiv.Perm Label)
      have hne : σ ≠ 1 := fun e => hn (Subtype.ext (Subtype.ext e))
      have hi : i ∈ fixed σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.property⟩
      change Nat.card (fixedBy Label σ) = 1
      rw [fixed_card]
      exact Nat.le_antisymm (h.fixed_le_one σ g.val.property hne)
        (Finset.card_pos.mpr ⟨i, hi⟩)
  have he := count_orbits H
  simp only [term, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_eq_nat_card] at he
  apply Nat.dvd_add_self_right.mp
  rw [he]
  exact dvd_mul_left _ _

/-- Every point stabilizer is either trivial or cyclic of order three. -/
theorem stabilizer_card (h : PrimeCycleTypes G) (i : Label) :
    Nat.card (stabilizer G i) = 1 ∨ Nat.card (stabilizer G i) = 3 := by
  have h5 : ¬ 5 ∣ Nat.card (stabilizer G i) := by
    intro hd
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 5 hd
    have hh : orderOf (g.val.val : Equiv.Perm Label) = 5 := by
      rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hg]
    rcases h _ g.val.property (hh.symm ▸ (by decide : Nat.Prime 5)) with h2 | h3
    · exact (by decide : (5 : ℕ) ≠ 2) (hh.symm.trans h2.1)
    · exact (by decide : (5 : ℕ) ≠ 3) (hh.symm.trans h3.1)
  have cop := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm
  apply (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
  exact cop.dvd_of_dvd_mul_right (h.stabilizer_dvd_fifteen i)

/-- The group order divides three times the size of every orbit. -/
theorem card_dvd (h : PrimeCycleTypes G) : Nat.card G ∣ 48 := by
  classical
  letI : Fintype (orbitRel.Quotient G Label) := Fintype.ofFinite _
  have he := Nat.card_congr (selfEquivSigmaOrbits G Label)
  rw [label_card, Nat.card_sigma] at he
  rw [show (48 : ℕ) = 16 * 3 by decide, he, Finset.sum_mul]
  refine Finset.dvd_sum fun ω _ => ?_
  have eq := Nat.card_congr (orbitProdStabilizerEquivGroup G ω.out)
  rw [Nat.card_prod] at eq
  rw [← eq]
  exact mul_dvd_mul_left _ ((Nat.dvd_prime (by decide : Nat.Prime 3)).mpr (h.stabilizer_card _))

/-- The nonidentity terms in the orbit count are at most one each. -/
theorem orbit_count_bound (h : PrimeCycleTypes G) :
    Nat.card (orbitRel.Quotient G Label) * Nat.card G ≤ 15 + Nat.card G := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  rw [← count_orbits]
  calc
    _ ≤ ∑ g : G, ((if g = 1 then 15 else 0) + 1 : ℕ) := by
      refine Finset.sum_le_sum fun g _ => ?_
      split
      · subst g
        exact fixed_id.le
      · rename_i hn
        change Nat.card (fixedBy Label (g.val : Equiv.Perm Label)) ≤ 1
        rw [fixed_card]
        exact h.fixed_le_one _ g.property (fun e => hn (Subtype.ext e))
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_eq_nat_card]

/-- More than fifteen elements already imply transitivity. -/
theorem transitive (h : PrimeCycleTypes G) (hg : 15 < Nat.card G) : IsPretransitive G Label := by
  have hq : Nat.card (orbitRel.Quotient G Label) = 1 := by
    have hn : 0 < Nat.card (orbitRel.Quotient G Label) := Nat.card_pos
    by_contra ht
    have hm := Nat.mul_le_mul_right (Nat.card G)
      (show 2 ≤ Nat.card (orbitRel.Quotient G Label) by omega)
    have hb := hm.trans h.orbit_count_bound
    omega
  haveI := (Nat.card_eq_one_iff_unique.mp hq).1
  constructor
  intro i j
  exact Quotient.exact (Subsingleton.elim (Quotient.mk (orbitRel G Label) j)
    (Quotient.mk (orbitRel G Label) i))

theorem large_card (h : PrimeCycleTypes G) (hg : 15 < Nat.card G) :
    Nat.card G = 16 ∨ Nat.card G = 48 := by
  haveI := h.transitive hg
  have eq := Nat.card_congr (orbitProdStabilizerEquivGroup G (0 : Label))
  rw [Nat.card_prod, orbit_eq_univ, Nat.card_univ, label_card] at eq
  rcases h.stabilizer_card (0 : Label) with h1 | h3
  · left; rw [← eq, h1]
  · right; rw [← eq, h3]

end PrimeCycleTypes

theorem group_bounds (G : Subgroup (Equiv.Perm Label)) (h : PrimeCycleTypes G) :
    (∀ i : Label, Nat.card (stabilizer G i) = 1 ∨ Nat.card (stabilizer G i) = 3) ∧
      Nat.card G ∣ 48 ∧ Nat.card G ≠ 24 := by
  refine ⟨h.stabilizer_card, h.card_dvd, ?_⟩
  intro he
  have h' := h.large_card (by omega)
  omega

end Sic4

