import Sic4.InvolutionHalf

/-! Taking one line in each two-cycle produces four trace-one idempotents
in each spectral plane, with sum twice the plane projection. -/

noncomputable section
namespace Sic4.SIC
open Matrix Finset
open scoped Matrix

variable (S : SIC) {W : Mat} {σ : Equiv.Perm Label}

def pairReps (W : Mat) (σ : Equiv.Perm Label) (q ε : ℂ) : Finset Label :=
  (S.halfLabels W q ε).filter fun i => i < σ i

private theorem sum_pairs {M : Type} [AddCommMonoid M] (t : Finset Label)
    (per : ∀ i, σ (σ i) = i) (free : ∀ i, σ i ≠ i)
    (stable : ∀ i, σ i ∈ t ↔ i ∈ t) (F : Label → M) (same : ∀ i, F (σ i) = F i) :
    (∑ i ∈ t, F i) = (∑ i ∈ t.filter (fun i => i < σ i), F i) +
      (∑ i ∈ t.filter (fun i => i < σ i), F i) := by
  rw [← sum_filter_add_sum_filter_not t (fun i => i < σ i)]
  congr 1
  refine sum_bij' (fun i _ => σ i) (fun i _ => σ i) ?_ ?_ (fun i _ => per i)
    (fun i _ => per i) (fun i _ => (same i).symm)
  · intro i hi
    obtain ⟨hit, hlt⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    rw [stable, per]
    exact ⟨hit, lt_of_le_of_ne (le_of_not_gt hlt) (free i)⟩
  · intro i hi
    obtain ⟨hit, hlt⟩ := mem_filter.mp hi
    apply mem_filter.mpr
    rw [stable, per]
    exact ⟨hit, (not_lt.mpr hlt.le)⟩

def halfMass (q ε δ : ℂ) : ℂ := (1 + ε * δ * q / 5) / 2

def compressed (E : Mat) (p : ℂ) (i : Label) : Mat :=
  p⁻¹ • (E * S.P i * E)

private theorem halfMass_ne_zero (q ε δ : ℂ) (hq : q^2=5)
    (he : ε^2=1) (hd : δ^2=1) : halfMass q ε δ ≠ 0 := by
  intro h
  have eq : ε * δ * q = -5 := by
    unfold halfMass at h
    linear_combination 10*h
  have hx := congrArg (fun z : ℂ => z ^ 2) eq
  dsimp only at hx
  rw [mul_pow, mul_pow, he, hd, hq] at hx
  norm_num at hx

/-- In either half of the partition, the four two-cycle representatives
compress to a tight quartet in either eigenspace. The compressed matrices
are normalized idempotents. No Hermitian hypothesis on W is required. -/
theorem involution_quartet (comm : ∀ i, W * S.P i = S.P (σ i) * W)
    (hw : W * W = 1) (free : ∀ i, σ i ≠ i)
    (q ε δ : ℂ) (hq : q^2=5) (he : ε^2=1) (hd : δ^2=1) :
    let E := eigHalf W δ
    let p := halfMass q ε δ
    let reps := S.pairReps W σ q ε
    reps.card = 4 ∧ p ≠ 0 ∧
    (∀ i ∈ reps, (E * S.P i).trace = p ∧ (S.compressed E p i).trace = 1 ∧
      S.compressed E p i * S.compressed E p i = S.compressed E p i) ∧
    (∑ i ∈ reps, S.compressed E p i) = (2 : ℂ) • E := by
  intro E p reps
  have hp : p ≠ 0 := halfMass_ne_zero q ε δ hq he hd
  have per (i : Label) : σ (σ i) = i := by
    apply S.independent.injective
    calc
      _ = S.P (σ (σ i)) * (W * W) := by rw [hw, mul_one]
      _ = _ := by
        rw [← Matrix.mul_assoc, ← comm, Matrix.mul_assoc, ← comm,
          ← Matrix.mul_assoc, hw, one_mul]
  obtain ⟨_, stable, hs⟩ := S.involution_halves comm hw free q hq
  have inv (i : Label) : σ i ∈ S.halfLabels W q ε ↔ i ∈ S.halfLabels W q ε := by
    simp [halfLabels, stable i]
  obtain ⟨card, total⟩ := hs ε he
  obtain ⟨_, left, ed⟩ := S.involution_eigHalf comm hw free δ hd
  have right : E * W = δ • E := by
    refine Eq.trans ?_ left
    dsimp only [E, eigHalf]
    rw [smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, mul_smul_comm,
      mul_add, mul_one, mul_smul_comm]
  have proj (i : Label) : W * S.P i * W = S.P (σ i) := by
    rw [comm, Matrix.mul_assoc, hw, mul_one]
  have same (i : Label) : E * S.P (σ i) * E = E * S.P i * E := by
    rw [← proj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, right,
      Matrix.mul_assoc _ W E, left, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, ← sq, hd, one_smul]
  refine ⟨?_, hp, ?_, ?_⟩
  · have c := sum_pairs _ per free inv (fun _ => (1 : ℕ)) (fun _ => rfl)
    simp only [sum_const, smul_eq_mul, mul_one, card] at c
    dsimp only [reps, pairReps]
    omega
  · intro i hi
    have ih := (mem_filter.mp (mem_filter.mp hi).1).2
    have eh : (E * S.P i).trace = p := by
      unfold signHalf at ih
      dsimp only [p, E, halfMass, eigHalf]
      rw [smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, trace_smul, trace_add,
        trace_smul, tr_P, smul_eq_mul, smul_eq_mul, ← ih]
      rw [show q * (W * S.P i).trace * δ * q = q^2 * δ * (W * S.P i).trace by ring, hq]
      ring
    have ee : E * E = E := ed
    refine ⟨eh, ?_, ?_⟩
    · rw [compressed, trace_smul, smul_eq_mul, trace_mul_cycle, ee, eh, inv_mul_cancel₀ hp]
    · have hsq : (E * S.P i * E) * (E * S.P i * E) = p • (E * S.P i * E) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ E E,
          ee, Matrix.mul_assoc E (S.P i) E, Matrix.mul_assoc E, sandwich,
          trace_mul_comm (S.P i) E, eh, mul_smul_comm, smul_mul_assoc,
          Matrix.mul_assoc]
      rw [compressed, smul_mul_assoc, mul_smul_comm, hsq, smul_smul p⁻¹ p,
        inv_mul_cancel₀ hp, one_smul]
  · have ee : E * E = E := ed
    have hs' := sum_pairs _ per free inv (fun i => E * S.P i * E) same
    have hu : (∑ i ∈ reps, E * S.P i * E) = (2*p) • E := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, total, mul_add, mul_smul_comm,
        mul_one, mul_smul_comm, right, add_mul, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, ee, smul_smul, ← add_smul] at hs'
      change _ = (∑ i ∈ reps, E * S.P i * E) + (∑ i ∈ reps, E * S.P i * E) at hs'
      rw [← two_smul ℂ] at hs'
      have h := congrArg (fun A : Mat => (1/2 : ℂ) • A) hs'.symm
      dsimp only at h
      rw [smul_smul, smul_smul, show (1/2 : ℂ)*2=1 by norm_num, one_smul] at h
      rw [h]
      congr 1
      dsimp [p, halfMass]
      ring
    unfold compressed
    rw [← Finset.smul_sum, hu, smul_smul, mul_left_comm, inv_mul_cancel₀ hp, mul_one]

end Sic4.SIC
