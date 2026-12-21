import Sic4.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.OrderOfElement

/-! Exact fifth-root Fourier projectors. All identities are over matrices,
without requiring a unitary diagonalization. -/

noncomputable section
namespace Sic4

open Finset Matrix

def fifthProj (W : Mat) (z : ℂ) (j : ℕ) : Mat :=
  (1/5 : ℂ) • ∑ t ∈ range 5, (z^(j*t)) • W^t

variable {W : Mat} {z : ℂ}

theorem fifthGeom (hz : z^5 = 1) (hn : z ≠ 1) (n : ℕ) :
    (∑ i ∈ range 5, z^(n*i)) = if 5 ∣ n then 5 else 0 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he : z ^ n = 1 ↔ 5 ∣ n := by
    rw [← orderOf_dvd_iff_pow_eq_one, orderOf_eq_prime hz hn]
  simp only [pow_mul]
  split
  · rename_i h
    simp [he.mpr h]
  · rename_i h
    have hg := geom_sum_mul (z ^ n) 5
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr (mt he.mp h))

private theorem fifth_delta (hz : z^5 = 1) (hn : z ≠ 1) {k t : ℕ} (hk : k < 5) (ht : t < 5) :
    (∑ i ∈ range 5, z^((5-k)*i) * z^(i*t)) = if k=t then 5 else 0 := by
  have h (i : ℕ) : z^((5-k)*i) * z^(i*t) = z^((5-k+t)*i) := by
    rw [← pow_add, Nat.add_mul, Nat.mul_comm t i]
  simp only [h, fifthGeom hz hn, show 5 ∣ (5-k+t) ↔ k=t by omega]

theorem fifthProj_inv (W : Mat) (hz : z^5 = 1) (hn : z ≠ 1) {k : ℕ} (hk : k < 5) :
    ∑ i ∈ range 5, z^((5-k)*i) • fifthProj W z i = W^k := by
  have hr (i : ℕ) : z^((5-k)*i) • fifthProj W z i =
      (1/5 : ℂ) • ∑ t ∈ range 5, (z^((5-k)*i) * z^(i*t)) • W^t := by
    rw [fifthProj, smul_comm, Finset.smul_sum]
    simp only [smul_smul]
  simp only [hr, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hs (t : ℕ) (ht : t ∈ range 5) :
      ∑ i ∈ range 5, (z^((5-k)*i) * z^(i*t)) • W^t =
        if k=t then (5 : ℂ) • W^t else 0 := by
    rw [← Finset.sum_smul, fifth_delta hz hn hk (mem_range.mp ht)]
    split <;> simp
  rw [Finset.sum_congr rfl hs, Finset.sum_ite_eq, if_pos (mem_range.mpr hk), smul_smul]
  norm_num

theorem fifthProj_sum (W : Mat) (hz : z^5 = 1) (hn : z ≠ 1) :
    ∑ i ∈ range 5, fifthProj W z i = 1 := by
  simpa only [Nat.sub_zero, pow_mul, hz, one_pow, one_smul, pow_zero] using
    fifthProj_inv W hz hn (k := 0) (by decide)

private theorem fifth_shift (hW : W^5 = 1) (hz : z^5 = 1) (j : ℕ) :
    z^j • (W * fifthProj W z j) = fifthProj W z j := by
  let g (t : ℕ) := z^(j*t) • W^t
  have he : g 5 = g 0 := by
    simp [g, hW, Nat.mul_comm j 5, pow_mul z 5, hz]
  have hs : ∑ t ∈ range 5, g (t + 1) = ∑ t ∈ range 5, g t := by
    apply add_right_cancel (b := g 0)
    calc
      _ = ∑ t ∈ range (5+1), g t := (Finset.sum_range_succ' g 5).symm
      _ = _ := by rw [Finset.sum_range_succ, he]
  have step (t : ℕ) : z^j • (W * g t) = g (t+1) := by
    dsimp [g]
    rw [mul_smul_comm, smul_smul, ← pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm (j*t),
      ← pow_succ']
  change z^j • (W * ((1/5 : ℂ) • ∑ t ∈ range 5, g t)) =
    (1/5 : ℂ) • ∑ t ∈ range 5, g t
  rw [mul_smul_comm, smul_comm, Finset.mul_sum, Finset.smul_sum]
  simp only [step, hs]

theorem fifthProj_eigen (hW : W^5 = 1) (hz : z^5 = 1) {j : ℕ} (hj : j < 5) :
    W * fifthProj W z j = z^(5-j) • fifthProj W z j := by
  have he := congrArg (fun A : Mat => z^(5-j) • A) (fifth_shift hW hz j)
  dsimp only at he
  rwa [smul_smul, ← pow_add, Nat.sub_add_cancel hj.le, hz, one_smul] at he

theorem fifthProj_pow (hW : W^5 = 1) (hz : z^5 = 1) {j : ℕ} (hj : j < 5) (t : ℕ) :
    W^t * fifthProj W z j = z^((5-j)*t) • fifthProj W z j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Matrix.mul_assoc, fifthProj_eigen hW hz hj, mul_smul_comm, ih,
      smul_smul, ← pow_add, Nat.mul_succ, Nat.add_comm]

theorem fifthProj_mul (hW : W^5 = 1) (hz : z^5 = 1) (hn : z ≠ 1)
    {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    fifthProj W z i * fifthProj W z j = if i=j then fifthProj W z i else 0 := by
  have h (t : ℕ) : (z^(i*t) • W^t) * fifthProj W z j =
      (z^((5-j)*t) * z^(t*i)) • fifthProj W z j := by
    rw [smul_mul_assoc, fifthProj_pow hW hz hj, smul_smul, Nat.mul_comm i t, mul_comm]
  conv => lhs; lhs; rw [fifthProj]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp only [h, ← Finset.sum_smul, fifth_delta hz hn hj hi]
  by_cases he : i = j
  · subst i
    norm_num [smul_smul]
  · rw [if_neg (Ne.symm he), if_neg he, zero_smul, smul_zero]

end Sic4
