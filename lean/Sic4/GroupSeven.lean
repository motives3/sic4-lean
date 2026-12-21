import Sic4.GroupAction
import Sic4.Rigidity

/-! A pair of fixed rays forces every moving cycle into a hyperplane. -/

namespace Sic4.SIC

variable (S : SIC)

theorem ray_difference_ne_zero (a b : Label) (hne : a ≠ b) (z : ℂ) :
    S.v b - z • S.v a ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  have entry (i : Label) : overlap (S.v i) (S.v b) = z * overlap (S.v i) (S.v a) := by
    calc
      _ = overlap (S.v i) (z • S.v a) := by rw [he]
      _ = _ := by rw [overlap, dotProduct_smul, smul_eq_mul]; rfl
  have ht := entry a
  rw [S.unit, mul_one] at ht
  have ha := congrArg Complex.normSq (entry b)
  rw [S.unit, map_one, map_mul, ← ht, S.angle a b hne, S.angle b a hne.symm] at ha
  norm_num at ha

/-- Two distinct fixed labels force every cycle to have length at most six.
Here the support of the cycle of a fixed label is empty. -/
theorem fixed_pair_cycle_bound (σ : Equiv.Perm Label) (hσ : σ ∈ S.symmetryGroup)
    (hf : 1 < (fixed σ).card) (j : Label) :
    (σ.cycleOf j).support.card ≤ 6 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hf
  let z := overlap (S.v j) (S.v b) / overlap (S.v j) (S.v a)
  by_contra ht
  apply S.ray_difference_ne_zero a b hab z
  apply S.orthogonal_seven (σ.cycleOf j).support (by omega)
  intro k hk
  obtain ⟨n, rfl⟩ := (Equiv.Perm.mem_support_cycleOf_iff.mp hk).1.exists_nat_pow_eq
  have hh := S.orthogonal_orbit σ hσ a b j (Finset.mem_filter.mp ha).2
    (Finset.mem_filter.mp hb).2 n
  unfold overlap at hh ⊢
  rw [Matrix.star_dotProduct, show star (S.v ((σ ^ n) j)) ⬝ᵥ (S.v b - z • S.v a) = 0 from hh,
    star_zero]

theorem large_prime_fixed_le_one (σ : Equiv.Perm Label) (hσ : σ ∈ S.symmetryGroup)
    (hp : Nat.Prime (orderOf σ)) (h7 : 7 ≤ orderOf σ) : (fixed σ).card ≤ 1 := by
  by_contra hf
  have hne : σ ≠ 1 := by
    intro he
    rw [he, orderOf_one] at h7
    omega
  have hm : ∃ j, σ j ≠ j := by
    by_contra hn
    exact hne (Equiv.ext fun j => by_contra fun hj => hn ⟨j, hj⟩)
  obtain ⟨j, hj⟩ := hm
  have hc : orderOf (σ.cycleOf j) = orderOf σ := by
    apply ((Nat.dvd_prime hp).mp (σ.orderOf_cycleOf_dvd_orderOf j)).resolve_left
    exact fun e => hj ((σ.cycleOf_eq_one_iff).mp (orderOf_eq_one_iff.mp e))
  rw [(σ.isCycle_cycleOf hj).orderOf] at hc
  have hb := S.fixed_pair_cycle_bound σ hσ (by omega) j
  omega

theorem no_seven (σ : Equiv.Perm Label) (hσ : σ ∈ S.symmetryGroup)
    (ho : orderOf σ = 7) (hf : (fixed σ).card = 2) : False := by
  have hh := S.large_prime_fixed_le_one σ hσ (by rw [ho]; decide) ho.ge
  omega

theorem prime_order_le_five (σ : Equiv.Perm Label) (hσ : σ ∈ S.symmetryGroup)
    (hp : Nat.Prime (orderOf σ)) : orderOf σ ≤ 5 := by
  by_contra hn
  have h7 : 7 ≤ orderOf σ := by
    have h6 : orderOf σ ≠ 6 := by intro he; rw [he] at hp; exact (by decide : ¬ Nat.Prime 6) hp
    omega
  have hh := S.large_prime_fixed_le_one σ hσ hp h7
  have hc := S.small_prime_cases σ hσ hp (by omega)
  omega

end Sic4.SIC
