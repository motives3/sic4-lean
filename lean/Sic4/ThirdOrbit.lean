import Sic4.ThirdLift

/-! Order three forces a unique fixed label in the two-dimensional fixed
eigenspace. The moving overlaps have two prescribed power sums. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

variable (S : SIC) {σ : Equiv.Perm Label} {W : Mat}

structure ThirdData (W : Mat) (σ : Equiv.Perm Label) (a : Label) : Prop where
  fixed_set : fixed σ = {a}
  unit : Wᴴ * W = 1
  periodic : W ^ 3 = 1
  on_fixed : W * S.P a = S.P a
  action : ∀ i, W * S.P i = S.P (σ i) * W
  avg_trace : (thirdAverage W).trace = 2
  tr : W.trace = 1
  tr_sq : (W^2).trace = 1
  moving : ∀ i, i ≠ a → (W * S.P i).trace * (W^2 * S.P i).trace = 1/5

theorem third_structure (h : σ ∈ S.symmetryGroup) (ho : orderOf σ = 3) :
    ∃ (a : Label) (W : Mat), S.ThirdData W σ a := by
  obtain ⟨U, hu, ha⟩ := (S.mem_symmetryGroup σ).mp h
  have one : (fixed σ).card = 1 := by
    have hc := S.symmetry_prime_types σ h (by rw [ho]; decide)
    omega
  obtain ⟨a, hf⟩ := Finset.card_eq_one.mp one
  have fix : σ a = a := (Finset.mem_filter.mp (show a ∈ fixed σ by simp [hf])).2
  obtain ⟨W, unit, pa, ap, comm, per⟩ := S.normalized_lift hu ha a fix
  rw [ho] at per
  have inv : W * W^2 = 1 := by rw [← pow_succ' W 2, per]
  have act (i : Label) : W * S.P i * W^2 = S.P (σ i) := by
    rw [comm, Matrix.mul_assoc, inv, mul_one]
  have ht := S.fixed_trace W (W^2) σ inv act
  rw [one, Nat.cast_one] at ht
  have moving (i : Label) (hi : i ≠ a) :
      (W * S.P i).trace * (W^2 * S.P i).trace = 1/5 := by
    have hne : σ i ≠ i := by
      intro he
      have hm : i ∈ fixed σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      rw [hf, Finset.mem_singleton] at hm
      exact hi hm
    rw [S.product_entry, act, tr_pair, if_neg hne]
  obtain ⟨h0, h1, h2⟩ := S.third_double a unit per pa ap ht.symm moving
  exact ⟨a, W, hf, unit, per, pa, comm, h0, h1, h2, moving⟩

def phase (W : Mat) (i : Label) : ℂ :=
  (Real.sqrt 5 : ℂ) * (W * S.P i).trace

variable {S} {a : Label}

theorem ThirdData.invariant (d : S.ThirdData W σ a) (i : Label) :
    S.phase W (σ i) = S.phase W i := by
  unfold phase
  rw [trace_mul_comm W (S.P (σ i)), ← d.action]

theorem ThirdData.unit_phase (d : S.ThirdData W σ a) (i : Label) (hi : i ≠ a) :
    Complex.normSq (S.phase W i) = 1 := by
  have adj : Wᴴ = W^2 := by
    calc
      Wᴴ = Wᴴ * (W * W^2) := by rw [← pow_succ' W 2, d.periodic, mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, d.unit, one_mul]
  have h := d.moving i hi
  have he : (W^2 * S.P i).trace = star (W * S.P i).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, S.P_hermitian, adj, trace_mul_comm]
  rw [he, Complex.star_def, Complex.mul_conj] at h
  have hn : Complex.normSq ((W * S.P i).trace) = 1/5 := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  rw [phase, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
    Real.sq_sqrt (by norm_num : (5 : ℝ) ≥ 0), hn]
  norm_num

theorem ThirdData.phase_sums (d : S.ThirdData W σ a) :
    (∑ i, S.phase W i) = 4 * (Real.sqrt 5 : ℂ) ∧ (∑ i, S.phase W i ^ 2) = 8 := by
  have hq : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (5 : ℝ) ≥ 0)
  constructor
  · simp only [phase, ← Finset.mul_sum, S.sum_tr, d.tr, one_mul, mul_comm (4 : ℂ)]
  · have h := S.second_moment W W
    rw [← sq, d.tr_sq, d.tr] at h
    simp only [phase, mul_pow, hq, ← Finset.mul_sum]
    simp only [sq]
    rw [h]
    norm_num

end Sic4.SIC
