import Sic4.FourierExterior

/-! Initial differences of matrices at a common residue point. -/
namespace Sic4.SIC
open IsLocalRing FourierTail Finset

/-- Two distinct lifts give a nonzero residue direction. The scale is
an entry of the difference, so a uniformizer is unnecessary. -/
theorem first_difference {K : Type} [Field K] {V : ValuationSubring K}
    {G H : Matrix Label Label K} {A : Matrix Label Label (ResidueField V)}
    (hne : G ≠ H) (hG : ∀ i j, Reduces V (G i j) (A i j))
    (hH : ∀ i j, Reduces V (H i j) (A i j)) :
    ∃ t : K, t ≠ 0 ∧ Reduces V t 0 ∧
      ∃ (D : Matrix Label Label K) (d : Matrix Label Label (ResidueField V)),
        d ≠ 0 ∧ H - G = t • D ∧ ∀ i j, Reduces V (D i j) (d i j) := by
  classical
  let x (p : Label × Label) := H p.1 p.2 - G p.1 p.2
  obtain ⟨m,_,hm⟩ := exists_max_image univ (fun p => V.valuation (x p)) univ_nonempty
  have divs (p) : ∃ b : V, (b : K) * x m = x p :=
    (V.valuation_le_iff _ _).mp (hm p (mem_univ _))
  have nz : x m ≠ 0 := by
    intro e
    apply hne
    ext i j
    obtain ⟨b,hb⟩ := divs (i,j)
    rw [e,mul_zero] at hb
    exact (sub_eq_zero.mp hb.symm).symm
  have ht : Reduces V (x m) 0 := by
    simpa only [x,sub_self] using (hH m.1 m.2).sub (hG m.1 m.2)
  have bounded (i j : Label) : x (i,j) * (x m)⁻¹ ∈ V := by
    obtain ⟨b,hb⟩ := divs (i,j)
    rw [← hb,mul_assoc,mul_inv_cancel₀ nz,mul_one]
    exact b.property
  choose r hr using fun i j => red_of_mem (bounded i j)
  refine ⟨x m,nz,ht,Matrix.of (fun i j => x (i,j) * (x m)⁻¹),Matrix.of r,?_,?_,hr⟩
  · have one : r m.1 m.2 = 1 := by
      apply (hr m.1 m.2).unique
      rw [Prod.mk.eta,mul_inv_cancel₀ nz]
      exact ⟨1,rfl,map_one _⟩
    intro e
    have zero : r m.1 m.2 = 0 := congrArg (fun M => M m.1 m.2) e
    exact one_ne_zero (one.symm.trans zero)
  · ext i j
    change x (i,j) = x m * (x (i,j) * (x m)⁻¹)
    rw [mul_left_comm,mul_inv_cancel₀ nz,mul_one]

end Sic4.SIC
