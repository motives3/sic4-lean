import Sic4.FifthLift
import Sic4.FifthRanks
import Sic4.FifthObstruction
import Sic4.FixedBound
import Sic4.Group
import Sic4.GroupSeven

/-! Prime orders, line stabilizers, and the order of the projective symmetry group.
All geometric hypotheses here come from the original sixteen unit vectors. -/
namespace Sic4.SIC
open MulAction

variable (S : SIC)

theorem no_five_one_fixed (σ : Equiv.Perm Label) (hσ : σ ∈ S.symmetryGroup)
    (ho : orderOf σ = 5) (hf : (fixed σ).card = 1) : False := by
  obtain ⟨U, hu, h⟩ := (S.mem_symmetryGroup σ).mp hσ
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hf
  obtain ⟨W, per, l, r, chars, moved⟩ := S.fifth_data hu h ho a ha
  obtain ⟨z, hz, hn, h0, h1, h2, h3⟩ :=
    fifth_missing W (S.P a) per l r (S.P_idem a) (S.tr_P a) chars
  exact S.fifth_incompatible W a z hz hn per h0 h1 h2 h3 moved

theorem symmetry_prime_types : PrimeCycleTypes S.symmetryGroup := by
  intro σ hσ hp
  have two (h : orderOf σ = 2) (i : Label) : σ i ≠ i := by
    intro hi
    have hm : i ∈ fixed σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    rw [Finset.card_eq_zero.mp (S.involution_fixed_card σ hσ h)] at hm
    exact Finset.notMem_empty i hm
  have hf := S.prime_fixed_bound σ hp two (S.orthogonal_orbit σ hσ)
  rcases S.small_prime_cases σ hσ hp hf with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (S.no_five_one_fixed σ hσ h.1 h.2).elim
  · exact (S.no_seven σ hσ h.1 h.2).elim

theorem no_order_five (σ : Equiv.Perm Label) (hσ : σ ∈ S.symmetryGroup) :
    orderOf σ ≠ 5 := by
  intro h
  have he := S.symmetry_prime_types σ hσ (by rw [h]; decide)
  omega

theorem symmetry_fixed_le_one (σ : Equiv.Perm Label) (hσ : σ ∈ S.symmetryGroup)
    (hne : σ ≠ 1) : (fixed σ).card ≤ 1 :=
  S.symmetry_prime_types.fixed_le_one σ hσ hne

theorem symmetry_order_dvd : Nat.card S.symmetryGroup ∣ 48 :=
  S.symmetry_prime_types.card_dvd

theorem symmetry_bounds :
    (∀ i : Label, Nat.card (stabilizer S.symmetryGroup i) = 1 ∨
      Nat.card (stabilizer S.symmetryGroup i) = 3) ∧
    Nat.card S.symmetryGroup ∣ 48 ∧ Nat.card S.symmetryGroup ≠ 24 :=
  group_bounds S.symmetryGroup S.symmetry_prime_types

theorem symmetry_large (h : 12 < Nat.card S.symmetryGroup) :
    IsPretransitive S.symmetryGroup Label ∧
      (Nat.card S.symmetryGroup = 16 ∨ Nat.card S.symmetryGroup = 48) := by
  have h15 : 15 < Nat.card S.symmetryGroup := by
    have hd := S.symmetry_order_dvd
    by_contra ht
    have cases : Nat.card S.symmetryGroup = 13 ∨ Nat.card S.symmetryGroup = 14 ∨
        Nat.card S.symmetryGroup = 15 := by omega
    rcases cases with he | he | he <;> rw [he] at hd <;> revert hd <;> decide
  exact ⟨S.symmetry_prime_types.transitive h15, S.symmetry_prime_types.large_card h15⟩

/-- To classify all SICs with a symmetry, it suffices to classify these two types. -/
theorem symmetry_reduction (σ : Equiv.Perm Label) (hσ : σ ∈ S.symmetryGroup)
    (hne : σ ≠ 1) :
    ∃ τ ∈ S.symmetryGroup, (orderOf τ = 2 ∧ (fixed τ).card = 0) ∨
      (orderOf τ = 3 ∧ (fixed τ).card = 1) := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hne)
  let n := orderOf σ / p
  have he : orderOf (σ ^ n) = p := orderOf_pow_orderOf_div (orderOf_pos σ).ne' hd
  have hm := S.symmetryGroup.pow_mem hσ n
  exact ⟨σ^n, hm, S.symmetry_prime_types _ hm (he.symm ▸ hp)⟩

end Sic4.SIC
