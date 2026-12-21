import Sic4.DyadicHalfEntries
import Sic4.DyadicHalfEval
import Sic4.DyadicHalfPivot
import Sic4.DyadicBalance
import Sic4.DyadicCorner

/-! No rank-four reciprocal array admits the dephased contact data of
the four quartets at slope one half. -/
namespace Sic4.Dyadic
open Matrix Finset

/-- The projective contact data alone suffice for the ten-label obstruction.
The proof derives the integral three-coordinate factorization and both
incompatible statements about the sum on the three near positions. -/
theorem half_excluded : HalfExcluded := by
  intro R F K _ _ _ _ _ _ φ f ker units inj comp T q rk h
  obtain ⟨G,X,Y,g,diag,opp,x,y,ends,middle⟩ := half_entries h ker inj
  obtain ⟨P,ip,last⟩ := half_pivot h units
  have fac : G.submatrix near near = (2:R) • (X * (P * diagonal ![2,2,1]) * Y) := by
    ext i j
    let W (k : Fin 3) : R := 2 * (![2,2,1] k * Y k j)
    have w (k) : f (W k) =
        f (![2,2,1] k) * (f q * T (h.z k) (h.e (near j)) - 1) := by
      unfold W
      rw [mul_left_comm,map_mul,y]
    have eq := evaluate_half h inj rk G g X P x ip (near j) W w i
    rw [Matrix.submatrix_apply,eq,Matrix.smul_apply,smul_eq_mul,← Matrix.mul_assoc]
    conv_rhs => arg 2; rw [Matrix.mul_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal]
    dsimp only [W]
    ring
  have ng : ∀ i j : Fin 3, φ (G (near i) (near j)) = 0 := by
    intro i j
    change φ ((G.submatrix near near) i j) = 0
    rw [fac,Matrix.smul_apply,smul_eq_mul,map_mul]
    rw [show (2 : R) = 1 + 1 by ring,map_add,map_one,CharTwo.add_self_eq_zero,zero_mul]
  have far (i : Fin 3) (j : Fin 7) (hj : 3 ≤ j.val) :
      φ (G (near i) j) = φ (G (near i) 3) := by
    have reduce (l : Fin 7) (hl : 3 ≤ l.val) :
        φ (G (near i) l) =
          ∑ k : Fin 3, φ ((X * P) i k) * (![h.u,0,0] k - φ (![2,2,1] k)) := by
      choose t ht rt using fun k => h.far k l hl
      let W (k : Fin 3) := q * t k - ![2,2,1] k
      have hw (k) : f (W k) =
          f (![2,2,1] k) * (f q * T (h.z k) (h.e l) - 1) := by
        dsimp only [W]
        rw [map_sub,map_mul,ht]
        ring
      rw [evaluate_half h inj rk G g X P x ip l W hw i,map_sum]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [W]
      rw [map_mul,map_sub,map_mul,h.unity,rt,one_mul]
    exact (reduce j hj).trans (reduce 3 (by decide)).symm
  have bal := near_balance φ ker G (half_factor h inj comp rk G g) diag opp ng far
  have ne := corner_nonzero φ ker (G.submatrix near near) X Y P
    (fun i => diag (near i))
    (fun i j ne => opp _ _ (fun he => ne (Fin.ext (congrArg (fun w : Fin 7 => w.val) he))))
    fac last ends
  apply ne
  simp_rw [middle]
  exact bal

end Sic4.Dyadic
