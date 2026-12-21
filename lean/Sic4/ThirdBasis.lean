import Sic4.ThirdOrbit
import Mathlib.Tactic.FinCases

/-! A unitary eigenbasis of the normalized third-order lift, with first
column the fixed SIC vector. The other columns are obtained by normalizing
nonzero columns of the three trace-one spectral matrices. -/

noncomputable section
namespace Sic4.SIC
open Matrix
open scoped Matrix

private theorem cubic_root : ∃ w : ℂ, w^2 + w + 1 = 0 ∧ star w = w^2 := by
  let r := (Real.sqrt 3 : ℂ)
  have hr : r ^ 2 = 3 := by
    unfold r
    exact_mod_cast Real.sq_sqrt (by norm_num : (3:ℝ) ≥ 0)
  let w := (-1 + r * Complex.I)/2
  have hw : w^2 + w + 1 = 0 := by
    unfold w
    linear_combination r^2/4 * Complex.I_sq - hr/4
  have hc : star w + w + 1 = 0 := by
    unfold w r
    simp only [Complex.star_def, map_div₀, map_add, map_neg, map_one, map_mul, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I]
    ring
  exact ⟨w, hw, by linear_combination hc - hw⟩

private theorem normal_column (A : Mat) (ht : A.trace = 1) :
    ∃ x : Vec, overlap x x = 1 ∧ ∀ (T : Mat) (z : ℂ), T*A = z • A → T *ᵥ x = z • x := by
  have h : ∃ i, A i i ≠ 0 := by
    by_contra! h
    simp [Matrix.trace, h] at ht
  obtain ⟨i, hi⟩ := h
  let y : Vec := fun j => A j i
  let s := ∑ j, Complex.normSq (y j)
  have hs : 0 < s := by
    have pos : 0 < Complex.normSq (y i) :=
      lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (mt Complex.normSq_eq_zero.mp hi))
    exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, pos⟩
  have ss : overlap y y = (s : ℂ) := by
    unfold s
    rw [show (Complex.ofReal : ℝ → ℂ) = Complex.ofRealHom from rfl, map_sum]
    simp only [overlap, dotProduct, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofRealHom_eq_coe]
  let r := (Real.sqrt s)⁻¹
  have rr : r^2 * s = 1 := by
    unfold r
    rw [inv_pow, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']
  refine ⟨(r : ℂ) • y, ?_, ?_⟩
  · have hs' : star ((r : ℂ) • y) = (r : ℂ) • star y := by
      funext j
      simp [Complex.star_def, mul_comm]
    rw [overlap, hs', smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change (r : ℂ) * ((r : ℂ) * overlap y y) = 1
    rw [ss, ← mul_assoc, ← sq]
    exact_mod_cast rr
  · intro T z eq
    have col : T *ᵥ y = z • y := by
      funext j
      exact congrArg (fun M : Mat => M j i) eq
    rw [mulVec_smul, col, smul_comm]

variable {S : SIC} {W : Mat} {σ : Equiv.Perm Label} {a : Label}

private theorem third_eigenvector (d : S.ThirdData W σ a)
    (z : ℂ) (hz : z^2 + z + 1 = 0) :
    ∃ x : Vec, overlap x x = 1 ∧ W *ᵥ x = z • x := by
  have hz3 : z^3 = 1 := by linear_combination (z-1)*hz
  let E := (1/3 : ℂ) • ((1 : Mat) + (z^2) • W + z • (W^2))
  have ht : E.trace = 1 := by
    unfold E
    rw [trace_smul, trace_add, trace_add, trace_smul, trace_smul, d.tr, d.tr_sq, trace_one]
    norm_num
    linear_combination hz/3
  have eig : W * E = z • E := by
    unfold E
    rw [mul_smul_comm, mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm,
      ← pow_succ' W 2, d.periodic, ← sq, smul_comm z (1/3:ℂ), smul_add z, smul_add z,
      smul_smul z (z^2), smul_smul z z, ← pow_succ' z 2, hz3, one_smul,
      ← sq, add_comm _ (z • (1:Mat)), add_assoc]
  obtain ⟨x, nx, h⟩ := normal_column _ ht
  exact ⟨x, nx, h W z eig⟩

private theorem fixed_eigenvectors (d : S.ThirdData W σ a) :
    W *ᵥ S.v a = S.v a ∧ ∃ y : Vec,
      overlap y y = 1 ∧ W *ᵥ y = y ∧ overlap (S.v a) y = 0 := by
  have wx : W *ᵥ S.v a = S.v a := by
    have hx : S.P a *ᵥ S.v a = S.v a := by
      rw [P, vecMulVec_mulVec, show star (S.v a) ⬝ᵥ S.v a = 1 from S.unit a]
      simp
    calc
      _ = W *ᵥ (S.P a *ᵥ S.v a) := by rw [hx]
      _ = _ := by rw [mulVec_mulVec, d.on_fixed, hx]
  have adj : Wᴴ = W^2 := by
    calc
      Wᴴ = Wᴴ * (W * W^2) := by rw [← pow_succ' W 2, d.periodic, mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, d.unit, one_mul]
  have pw : S.P a * W = S.P a := by
    have h := congrArg Matrix.conjTranspose d.on_fixed
    rw [conjTranspose_mul, S.P_hermitian, adj] at h
    have h' := congrArg (fun T => T * W) h
    dsimp only at h'
    rw [Matrix.mul_assoc, ← pow_succ W 2, d.periodic, mul_one] at h'
    exact h'.symm
  let E := thirdAverage W - S.P a
  have ht : E.trace = 1 := by
    unfold E
    rw [trace_sub, d.avg_trace, S.tr_P]
    norm_num
  have f : W * E = (1:ℂ) • E := by
    unfold E thirdAverage
    rw [one_smul, mul_sub, d.on_fixed, mul_smul_comm, mul_add, mul_add, mul_one,
      ← pow_succ' W 2, d.periodic, ← sq, add_comm _ (1:Mat), add_assoc]
  have zero : S.P a * E = (0:ℂ) • E := by
    have tri : S.P a + S.P a + S.P a = (3:ℂ) • S.P a := by
      rw [show (3:ℂ) = 1+1+1 by norm_num, add_smul, add_smul, one_smul]
    unfold E thirdAverage
    rw [zero_smul, mul_sub, S.P_idem, mul_smul_comm, mul_add, mul_add, mul_one, pw,
      sq, ← Matrix.mul_assoc, pw, pw, tri, smul_smul]
    norm_num
  obtain ⟨y, ny, hy⟩ := normal_column _ ht
  have orr := hy (S.P a) 0 zero
  rw [P, vecMulVec_mulVec, zero_smul] at orr
  have ne : S.v a ≠ 0 := by
    intro e
    have h := S.unit a
    rw [e, overlap, dotProduct_zero] at h
    exact zero_ne_one h
  exact ⟨wx, y, ny, by simpa only [one_smul] using hy W 1 f,
    congrArg MulOpposite.unop ((smul_eq_zero.mp orr).resolve_right ne)⟩


private theorem eigen_orthogonal {x y : Vec} {u v : ℂ}
    (hu : Wᴴ * W = 1) (hx : W *ᵥ x = u • x) (hy : W *ᵥ y = v • y)
    (hu' : u * star u = 1) (hne : u ≠ v) : overlap x y = 0 := by
  have inv : overlap (W *ᵥ x) (W *ᵥ y) = overlap x y := by
    rw [overlap, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hu, one_mulVec, overlap]
  have sx : star (u • x) = star u • star x := by funext j; simp
  rw [hx, hy, overlap, sx, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at inv
  have e : v * overlap x y = u * overlap x y := by
    change star u * (v * overlap x y) = overlap x y at inv
    calc
      _ = (u * star u) * (v * overlap x y) := by rw [hu', one_mul]
      _ = _ := by rw [mul_assoc, inv]
  exact (mul_eq_zero.mp ((sub_mul v u (overlap x y)).trans (sub_eq_zero.mpr e))).resolve_left
    (sub_ne_zero.mpr hne.symm)

private theorem ortho_swap {x y : Vec} (h : overlap x y = 0) : overlap y x = 0 := by
  unfold overlap at *
  rw [star_dotProduct y x, h, star_zero]

private theorem fixed_in_basis (B : Mat) (hb : Bᴴ * B = 1)
    (h : S.v a = B *ᵥ Pi.single 0 1) : Bᴴ * S.P a * B = Matrix.single 0 0 1 := by
  have e : Bᴴ *ᵥ S.v a = Pi.single 0 1 := by rw [h, mulVec_mulVec, hb, one_mulVec]
  have re : star (S.v a) ᵥ* B = Pi.single 0 1 := by
    have e' := congrArg star e
    rw [star_mulVec, conjTranspose_conjTranspose] at e'
    rw [e']
    funext j
    by_cases hj : j = 0 <;> simp [Pi.single_apply, hj]
  rw [P, mul_vecMulVec, vecMulVec_mul, e, re, single_eq_single_vecMulVec_single]

/-- Diagonalization adapted to the fixed line, with no choice of phases
or basis assumed beforehand. -/
theorem ThirdData.spectral_basis (d : S.ThirdData W σ a) :
    ∃ (B : Mat) (w : ℂ), Bᴴ * B = 1 ∧ B * Bᴴ = 1 ∧ w^2 + w + 1 = 0 ∧ star w = w^2 ∧
      Bᴴ * S.P a * B = Matrix.single 0 0 1 ∧
      ∀ j k : Fin 4, (W * B) j k = ![(1:ℂ),1,w,w^2] k * B j k := by
  obtain ⟨w, hw, hc⟩ := cubic_root
  have hw3 : w^3 = 1 := by linear_combination (w-1)*hw
  have hw2 : (w^2)^2 + w^2 + 1 = 0 := by linear_combination (w^2-w+1)*hw
  have nw : 1 ≠ w := by intro e; rw [← e] at hw; norm_num at hw
  have nw2 : 1 ≠ w^2 := by intro e; rw [← e] at hw2; norm_num at hw2
  have nw' : w ≠ w^2 := by
    intro e
    have h : w*w = w := by rw [← sq, ← e]
    apply nw
    rw [← hw3, pow_succ, sq, h, h]
  obtain ⟨hx, y, ny, hy, xy⟩ := fixed_eigenvectors d
  obtain ⟨z, nz, hz⟩ := third_eigenvector d w hw
  obtain ⟨t, nt, ht⟩ := third_eigenvector d (w^2) hw2
  have x1 : W *ᵥ S.v a = (1:ℂ) • S.v a := by rw [one_smul, hx]
  have y1 : W *ᵥ y = (1:ℂ) • y := by rw [one_smul, hy]
  have unit : (1:ℂ) * star 1 = 1 := by simp
  have wu : w * star w = 1 := by rw [hc, ← pow_succ' w 2, hw3]
  have xz := eigen_orthogonal d.unit x1 hz unit nw
  have xt := eigen_orthogonal d.unit x1 ht unit nw2
  have yz := eigen_orthogonal d.unit y1 hz unit nw
  have yt := eigen_orthogonal d.unit y1 ht unit nw2
  have zt := eigen_orthogonal d.unit hz ht wu nw'
  let cols : Fin 4 → Vec := ![S.v a, y, z, t]
  let B : Mat := Matrix.of fun i j => cols j i
  have hb : Bᴴ * B = 1 := by
    ext i j
    change overlap (cols i) (cols j) = (1 : Mat) i j
    fin_cases i <;> fin_cases j <;>
      simp [cols, S.unit a, ny, nz, nt, xy, xz, xt, yz, yt, zt,
        ortho_swap xy, ortho_swap xz, ortho_swap xt, ortho_swap yz, ortho_swap yt, ortho_swap zt]
  have b0 : S.v a = B *ᵥ Pi.single 0 1 := by rw [mulVec_single_one]; rfl
  refine ⟨B, w, hb, Matrix.mul_eq_one_comm.mp hb, hw, hc, fixed_in_basis _ hb b0, ?_⟩
  intro j k
  have spec : W *ᵥ cols k = ![(1:ℂ),1,w,w^2] k • cols k := by
    fin_cases k
    · exact x1
    · exact y1
    · exact hz
    · exact ht
  exact congrFun spec j

end Sic4.SIC
