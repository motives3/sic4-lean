import Sic4.FourierPair
import Sic4.FourierProfiles

/-! Pairing the two scaled limits of one external label on a six-label pivot. -/
noncomputable section
namespace Sic4.FourierPair
open FourierProfiles FourierKernel Matrix Finset
open scoped Matrix
variable {F : Type} [Field F] [CharZero F] {h w : F} {e k : Bool → F}
    {x y a b : Idx → F}

def slice (x : Idx → F) (r : Bool) (i : Fin 3) : F := x (r,i)
def leftMean (k : Bool → F) (h : F) (a : Idx → F) (r : Bool) : F :=
  k r * blockSum a r + cross h r * blockSum a (!r)
def rightMean (k : Bool → F) (h : F) (b : Idx → F) (r : Bool) : F :=
  k r * blockSum b r + cross h (!r) * blockSum b (!r)

theorem cross_ne (hh : h ≠ 0) (r : Bool) : cross h r ≠ 0 := by
  cases r
  · exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hh)
  · exact hh

theorem pair_blocks (he : ∀ r, e r^2+e r+1 = 0)
    (hx : pair e k h *ᵥ a = x) (hy : b ᵥ* pair e k h = y) (r : Bool) :
    Block (mode (e r)) (slice x r) (slice y r) (leftMean k h a r)
      (colCoeff e k a r) (rightMean k h b r) (rowCoeff e k b r) := by
  subst x y
  exact Block.of_root (he r) (pair_mulVec e k h a r) (vecMul_pair e k h b r)

/-- If the column vanishes on one block, the row on the opposite
block vanishes, and their pairing is zero, one mean must vanish. -/
theorem off_block (he : ∀ r, e r^2+e r+1 = 0) (hk : ∀ r, 15*k r*(1-k r)=4)
    (hh : h ≠ 0) (hx : pair e k h *ᵥ a = x) (hy : b ᵥ* pair e k h = y)
    (dot : y ⬝ᵥ a = 0) (r s : Bool) (hne : r ≠ s)
    (xs : slice x s = 0) (yr : slice y r = 0) :
    leftMean k h a r * rightMean k h b s = 0 := by
  have eq : (!s) = r := by cases r <;> cases s <;> simp_all only [ne_eq,not_true_eq_false,Bool.not_false,Bool.not_true]
  have er : (!r) = s := by rw [← eq,Bool.not_not]
  have P := pair_blocks he hx hy s
  obtain ⟨hl,hm⟩ := mode_independent (he s) (A := leftMean k h a s)
    (B := colCoeff e k a s) (fun i => (P.left i).symm.trans (congrFun xs i))
  have hk' : 1-k s ≠ 0 := by
    intro ht
    have H := hk s
    rw [ht] at H
    norm_num at H
  have inner : (∑ i : Fin 3, a (s,i) / mode (e s) i) = 0 :=
    (mul_eq_zero.mp hm).resolve_left hk'
  have dr : (∑ i : Fin 3, y (r,i) * a (r,i)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    have hf : y (r,i)=0 := congrFun yr i
    rw [hf,zero_mul]
  have ds : (∑ i : Fin 3, y (s,i) * a (s,i)) = 0 := by
    rw [dotProduct,Fintype.sum_prod_type,Fintype.sum_bool] at dot
    rw [← eq] at dr
    cases s
    · rw [show (∑ i : Fin 3, y (true,i)*a (true,i)) = 0 from dr, zero_add] at dot
      exact dot
    · rw [show (∑ i : Fin 3, y (false,i)*a (false,i)) = 0 from dr, add_zero] at dot
      exact dot
  have D : rightMean k h b s * blockSum a s = 0 := by
    have f (i) : y (s,i)*a (s,i) =
        rightMean k h b s * a (s,i) + rowCoeff e k b s * (a (s,i) / mode (e s) i) := by
      change slice y s i * _ = _
      rw [P.right]
      ring
    simp_rw [f] at ds
    rw [sum_add_distrib,← mul_sum,← mul_sum,inner,mul_zero,add_zero] at ds
    exact ds
  rcases mul_eq_zero.mp D with q|q
  · exact mul_eq_zero_of_right _ q
  unfold leftMean at hl ⊢
  rw [q,eq,mul_zero,zero_add] at hl
  have hr := (mul_eq_zero.mp hl).resolve_left (cross_ne hh s)
  rw [er,q,hr,mul_zero,mul_zero,add_zero,zero_mul]

/-- Every external label has a pure profile on at least one triple.
In the row case the ratios are inverted. -/
theorem some_mode (he : ∀ r, e r^2+e r+1 = 0) (hk : ∀ r, 15*k r*(1-k r)=4)
    (hh : h ≠ 0) (hx : pair e k h *ᵥ a = x) (hy : b ᵥ* pair e k h = y)
    (xn : x ≠ 0) (yn : y ≠ 0) (pr : ∀ i, x i * y i = w) (dot : y ⬝ᵥ a = 5*w) :
    ∃ r, PureMode 1 (slice x r) ∨ PureMode (mode (e r)) (slice x r) ∨
      PureMode (mode (e r))⁻¹ (slice y r) := by
  have blocks := pair_blocks he hx hy
  by_cases hw : w = 0
  · rw [hw,mul_zero] at dot
    have nx : slice x ≠ 0 := fun q => xn (funext fun i => congrFun (congrFun q i.1) i.2)
    have ny : slice y ≠ 0 := fun q => yn (funext fun i => congrFun (congrFun q i.1) i.2)
    have prod (r : Bool) (i : Fin 3) : slice x r i * slice y r i = 0 :=
      (pr (r,i)).trans hw
    have cr (r s : Bool) (hrs : r ≠ s) (xr : slice x r ≠ 0) (ys : slice y s ≠ 0) :
        leftMean k h a r * rightMean k h b s = 0 :=
      off_block he hk hh hx hy dot r s hrs
        (((blocks s).zero_product (prod s)).resolve_right ys)
        (((blocks r).zero_product (prod r)).resolve_left xr)
    obtain ⟨r, hr⟩ := separated_endpoint blocks nx ny prod cr
    exact ⟨r,.inr (hr.imp And.left And.left)⟩
  have q := (blocks true).constant_nonzero hw (fun i => pr (true,i))
  exact ⟨true,q.imp And.left (fun h => .inl h.1)⟩

end Sic4.FourierPair
