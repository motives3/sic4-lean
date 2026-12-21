import Sic4.QuartetMatch

/-! Pairwise real parts in the measurement code of a positive quartet. -/
noncomputable section
namespace Sic4.Link

private theorem unit_mul (u : ℂ) (hu : Complex.normSq u = 1) : u * star u = 1 := by
  rw [Complex.star_def, Complex.mul_conj, hu, Complex.ofReal_one]

private theorem ratio_re (u v : ℂ) (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1)
    (x : ℝ) (hx : x = (u * star v).re) :
    u^2 + v^2 = 2 * (x : ℂ) * (u*v) ∧ Complex.normSq (u+v) = 2*(1+x) := by
  subst x
  constructor
  · have e := Complex.add_conj (u * star v)
    push_cast at e
    rw [← Complex.star_def, star_mul, star_star] at e
    rw [← e]
    linear_combination -v^2 * unit_mul u hu - u^2 * unit_mul v hv
  · simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at *
    linear_combination hu + hv

private theorem cross_norm (a b : ℂ) :
    2 * (a * star b).re ^ 2 = Complex.normSq a * Complex.normSq b + ((a*star b)^2).re := by
  simp only [Complex.star_def, Complex.normSq_apply, sq, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

set_option maxHeartbeats 800000 in
private theorem real_part (u v y z : ℂ)
    (hu : Complex.normSq u = 1) (hv : Complex.normSq v = 1)
    (hy : Complex.normSq y = 1) (hz : Complex.normSq z = 1)
    (h2 : u^2+v^2+(y^2+z^2) = 0)
    (h : Complex.normSq (u+v+(y+z)) = 2+2*Real.sqrt 5)
    (x t : ℝ) (hx : x = (u*star v).re) (ht : t = (y*star z).re) :
    x = 0 ∨ x = (Real.sqrt 5 - 1)/2 ∨ x^2 = (Real.sqrt 5 - 1)/2 := by
  obtain ⟨e,ua⟩ := ratio_re u v hu hv x hx
  obtain ⟨f,ub⟩ := ratio_re y z hy hz t ht
  have uv : (x : ℂ) * (u*v) = -(t : ℂ) * (y*z) := by linear_combination (h2-e-f)/2
  have eq := congrArg Complex.normSq uv
  simp only [map_mul,Complex.normSq_neg,Complex.normSq_ofReal,hu,hv,hy,hz,mul_one] at eq
  have branch : (x-t)*(x+t)=0 := by linear_combination eq
  have normadd (A B : ℂ) :
      Complex.normSq (A+B) = Complex.normSq A + Complex.normSq B + 2*(A*star B).re := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [normadd,ua,ub] at h
  have r : ((u+v)*star (y+z)).re = Real.sqrt 5 - 1 - x - t := by linarith
  have ua2 : (u+v)^2 = 2*(1+(x:ℂ))*(u*v) := by linear_combination e
  have ub2 : (y+z)^2 = 2*(1+(t:ℂ))*(y*z) := by linear_combination f
  have pr : (x:ℂ)*((u+v)*star (y+z))^2 = -4*(t:ℂ)*(1+x)*(1+t) := by
    rw [mul_pow,← star_pow,ua2,ub2,star_mul,star_mul (2:ℂ),star_add,star_one,star_ofNat,
      show star (t:ℂ) = t by simp]
    have yz := unit_mul (y*z) (by rw [map_mul,hy,hz,mul_one])
    linear_combination 4*(1+(x:ℂ))*(1+(t:ℂ))*star (y*z)*uv -
      4*(t:ℂ)*(1+x)*(1+t)*yz
  have re := congrArg Complex.re pr
  have kn := cross_norm (u+v) (y+z)
  rw [ua,ub,r] at kn
  generalize ((u+v)*star (y+z))^2 = K at re kn
  simp [Complex.mul_re,Complex.mul_im] at re
  have final : x*(Real.sqrt 5-1-x-t)^2 = 2*(x-t)*(1+x)*(1+t) := by
    linear_combination (x*kn+re)/2
  by_cases zero : x = 0
  · exact Or.inl zero
  right
  rcases mul_eq_zero.mp branch with ht'|ht'
  · left
    rw [← sub_eq_zero.mp ht',sub_self,mul_zero,zero_mul,zero_mul] at final
    have root := (mul_eq_zero.mp final).resolve_left zero
    linarith [sq_eq_zero_iff.mp root]
  · right
    rw [show t = -x by linarith] at final
    have he : x*((Real.sqrt 5-1)^2 - 4*(1-x^2))=0 := by linear_combination final
    linarith [(mul_eq_zero.mp he).resolve_left zero,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]


theorem real_code {S : SIC} (Q : Quartet S) (k : Label) (hk : k ∈ Q.rest)
    (i j : Fin 4) (hij : i ≠ j) :
    let x := (Q.code k i * star (Q.code k j)).re
    x = 0 ∨ x = (Real.sqrt 5 - 1)/2 ∨ x^2 = (Real.sqrt 5 - 1)/2 := by
  let τ := Equiv.swap (0 : Fin 4) i
  let ρ := (Equiv.swap 1 (τ.symm j)).trans τ
  have hne : 0 ≠ τ.symm j := by
    intro he
    have h := congrArg τ he
    rw [τ.apply_symm_apply] at h
    exact hij (by simpa [τ] using h)
  have h0 : ρ 0 = i := by
    rw [show ρ 0 = τ (Equiv.swap 1 (τ.symm j) 0) from rfl,
      Equiv.swap_apply_of_ne_of_ne (by decide) hne]
    exact Equiv.swap_apply_left _ _
  have h1 : ρ 1 = j := by simp [ρ]
  have sm := (Equiv.sum_comp ρ (Q.code k)).trans (Q.code_sum k hk)
  have sm2 := (Equiv.sum_comp ρ (fun l => Q.code k l ^ 2)).trans (Q.code_square k hk)
  rw [Fin.sum_univ_four,h0,h1] at sm sm2
  have u := Q.code_unit k hk
  apply real_part _ _ _ _ (u i) (u j) (u (ρ 2)) (u (ρ 3)) _ _ _ _ rfl rfl
  · linear_combination sm2
  · rw [show Q.code k i + Q.code k j + (Q.code k (ρ 2) + Q.code k (ρ 3)) = Quartet.s
      by linear_combination sm, Complex.normSq_ofReal, ← sq, Quartet.ssq]

end Sic4.Link
