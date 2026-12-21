import Sic4.SixExchange

/-! A bilinear bordered determinant for the six overlap equations. -/
noncomputable section
namespace Sic4.Six
open Matrix
open scoped Matrix

abbrev Forms := I → Mat
def r : I := Sum.inl 0
def s : I := Sum.inr 0
theorem rs : r ≠ s := by decide

def left (a : Vec) : Row := Sum.elim a 0
def right (b : Vec) : Row := Sum.elim 0 b

def block (A : Forms) (x z : Vec) : Block :=
  Matrix.of fun i => Sum.elim (star x ᵥ* A i) (A i *ᵥ z)

def root (A : Forms) (x : Vec) : Prop :=
  ∀ i, i ≠ r → i ≠ s → star x ⬝ᵥ (A i *ᵥ x) = 0

def border (A : Forms) (x z a : Vec) : ℂ :=
  pair (block A x z) r s (left a) (right x)

def jac (A : Forms) (x : Vec) : ℂ := border A x x (star x)

def term (A : Forms) (a b c z x : Vec) : ℂ :=
  (b ⬝ᵥ x) * (c ⬝ᵥ x) * border A x z a

theorem left_dot (a u v : Vec) : left a ⬝ᵥ Sum.elim u v = a ⬝ᵥ u := by
  simp [left, dotProduct, Fintype.sum_sum_type]
theorem right_dot (a u v : Vec) : right a ⬝ᵥ Sum.elim u v = a ⬝ᵥ v := by
  simp [right, dotProduct, Fintype.sum_sum_type]

theorem dot_block (A : Forms) (x z u v : Vec) (i : I) :
    block A x z i ⬝ᵥ Sum.elim u v =
      star x ⬝ᵥ (A i *ᵥ u) + v ⬝ᵥ (A i *ᵥ z) := by
  rw [dotProduct_mulVec, dotProduct_comm v]
  simp [block, dotProduct, Fintype.sum_sum_type]

theorem border_scale (A : Forms) (a b x z : Vec) (hx : root A x) :
    (a ⬝ᵥ x) * border A x z b = (b ⬝ᵥ x) * border A x z a := by
  have k : ∀ i, i ≠ r → i ≠ s → block A x z i ⬝ᵥ Sum.elim x (0 : Vec) = 0 := by
    intro i ir is'
    rw [dot_block, hx i ir is', zero_dotProduct, add_zero]
  have h := exchange _ _ _ rs _ k (left a) (left b) (right x)
  rw [left_dot,left_dot,right_dot,dotProduct_zero,neg_zero,zero_mul] at h
  exact sub_eq_zero.mp h

theorem border_cross (A : Forms) (a b x z : Vec) (unit : overlap x x = 1) :
    (a ⬝ᵥ z) * border A x z b - (b ⬝ᵥ z) * border A x z a =
      pair (block A x z) r s (left a) (left b) := by
  have k : ∀ i, i ≠ r → i ≠ s → block A x z i ⬝ᵥ Sum.elim z (-star x) = 0 := by
    intro i _ _
    rw [dot_block, neg_dotProduct, add_neg_cancel]
  have h := exchange _ _ _ rs _ k (left a) (left b) (right x)
  unfold overlap at unit
  rw [left_dot,left_dot,right_dot,dotProduct_neg,dotProduct_comm x,unit,neg_neg,one_mul] at h
  exact h

theorem term_symm (A : Forms) (a b c z x : Vec) (hx : root A x) :
    term A a b c z x = term A b a c z x := by
  unfold term
  linear_combination -(c ⬝ᵥ x) * border_scale A a b x z hx

theorem term_diag (A : Forms) (a x : Vec) (hx : root A x)
    (unit : overlap x x = 1) (ax : a ⬝ᵥ x = 1) :
    term A a a a x x = jac A x := by
  have h := border_scale A (star x) a x x hx
  unfold overlap at unit
  rw [unit,ax,one_mul,one_mul] at h
  rw [term,ax,one_mul,one_mul,h,jac]

theorem term_off (A : Forms) (a z x : Vec) (hz : root A z) (hx : root A x)
    (ux : overlap x x = 1) (uz : overlap z z = 1)
    (ne : vecMulVec x (star x) ≠ vecMulVec z (star z)) :
    term A a a a z x = 0 := by
  unfold term
  by_cases ax : a ⬝ᵥ x = 0
  · rw [ax,zero_mul,zero_mul]
  let d := x ⬝ᵥ star z
  let t := (a ⬝ᵥ z) / (a ⬝ᵥ x)
  let u := z - t • x
  let v := star z - d • star x
  have nv : v ≠ 0 := by
    intro ev
    have e : star z = d • star x := sub_eq_zero.mp ev
    have l : z = star d • x := by
      funext i
      have h := congrArg (fun v : Vec => star (v i)) e
      simpa only [Pi.smul_apply,Pi.star_apply,smul_eq_mul,StarMul.star_mul,star_star,mul_comm] using h
    have w : d * star d = 1 := by
      unfold overlap at ux uz
      rw [e,l,smul_dotProduct,dotProduct_smul,ux,smul_eq_mul,smul_eq_mul,mul_one] at uz
      exact uz
    apply ne
    rw [e,l]
    ext i j
    simp only [vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -(x i * star x j) * w
  have hne : Sum.elim (d • u) v ≠ (0 : Row) := by
    intro e
    exact nv (funext fun i => congrFun e (Sum.inr i))
  have k : ∀ i, i ≠ r → i ≠ s → block A x z i ⬝ᵥ Sum.elim (d • u) v = 0 := by
    intro i ir is'
    unfold v u
    rw [dot_block, mulVec_smul, mulVec_sub, mulVec_smul, dotProduct_smul,
      dotProduct_sub, dotProduct_smul, hx i ir is', sub_dotProduct, hz i ir is',
      smul_dotProduct]
    simp
  have la : left a ⬝ᵥ Sum.elim (d • u) v = 0 := by
    unfold u t
    rw [left_dot,dotProduct_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      smul_eq_mul,div_mul_cancel₀ _ ax,sub_self,mul_zero]
  have rx : right x ⬝ᵥ Sum.elim (d • u) v = 0 := by
    unfold v
    unfold overlap at ux
    rw [right_dot, dotProduct_sub, dotProduct_smul, dotProduct_comm x (star x),
      ux, smul_eq_mul, mul_one]
    exact sub_self _
  rw [border,pair_zero_of_kernel _ _ _ rs _ hne k _ _ la rx,mul_zero]

end Sic4.Six
