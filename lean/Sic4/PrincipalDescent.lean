import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Local statements for descent from principal subarrays and
the exclusion of levels of size four in characteristic three. -/
namespace Sic4.PrincipalDescent

variable {K : Type*} [Field K]

/-- A nonzero field element fixed by the 81st power belongs to the
multiplicative alphabet of order 80. -/
theorem split_alphabet {x : K} (hn : x ≠ 0) (h : x^81=x) : x^80=1 := by
  apply mul_right_cancel₀ hn
  rw [← pow_succ, one_mul, h]

/-- For a fixed exterior pair in the companion case the norm is a ratio. -/
theorem companion_norm {x y a b : K} (hb : b ≠ 0)
    (h : b*x^81=a*y) (k : x*y=1) : x^82=a/b := by
  apply (eq_div_iff hb).mpr
  linear_combination x*h + a*k

/-- Dephasing uses products along triangles. The twisted factors
therefore cancel without having to pick any roots. -/
theorem triangle_alphabet {x y z a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : x^82=a/b) (i : y^82=b/c) (j : z^82=c/a) :
    (x*y*z)^82=1 := by
  rw [mul_pow, mul_pow, h, i, j, div_mul_div_cancel₀ hb, div_mul_div_cancel₀ hc,
      div_self ha]

/-- The diagonal of the homogeneous minor test is the determinant
of the associated evaluation. -/
theorem minor_square (a b c d x y e f g h : K) :
    (x*a+y*e)*(x*d+y*h)-(x*b+y*f)*(x*c+y*g) =
      x^2*(a*d-b*c)+x*y*(a*h+e*d-b*g-f*c)+y^2*(e*h-f*g) := by
  ring

/-- Independent columns remain independent after taking their tensor
squares. The dual coordinate functions isolate a single coefficient. -/
theorem isolate_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → K) (f : ι → ι → K)
    (h : ∀ i j, f i j = if i=j then 1 else 0)
    (hs : ∀ i, ∑ j, c j * f i j * f i j = 0) : ∀ i, c i = 0 := by
  intro i
  simpa [h] using hs i

/-- A trace-one vector with diagonal tensor square is a single basis
element. The coefficients are those of the remaining normalized dyads. -/
theorem diagonal_square {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → K)
    (h : ∀ i j, i ≠ j → a i*a j=0) (ht : ∑ i, a i = 1) :
    ∃ i, ∀ j, a j = if j=i then 1 else 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hzero
    simp [hzero] at ht
  have he : ∀ j, a j = if j=i then a i else 0 := by
    intro j
    split
    · rename_i e; rw [e]
    · rename_i e; exact (mul_eq_zero.mp (h j i e)).resolve_right hi
  have hs : ∑ j, a j = a i := calc
    _ = ∑ j, if j=i then a i else 0 := Finset.sum_congr rfl fun j _ => he j
    _ = _ := by simp
  refine ⟨i, fun j => ?_⟩
  exact (he j).trans (by rw [hs.symm.trans ht])

/-- A totally isotropic six-space cannot occur with eleven nonzero
weights. The form is used through its map to the dual space. -/
theorem six_in_eleven {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (b : V →ₗ[K] Module.Dual K V) (hb : Function.Injective b)
    (W : Submodule K V) (h : ∀ x ∈ W, ∀ y ∈ W, b x y = 0)
    (hw : Module.finrank K W = 6) (hd : Module.finrank K V = 11) : False := by
  let f : W →ₗ[K] W.dualAnnihilator :=
    (b.comp W.subtype).codRestrict W.dualAnnihilator (by
      intro x
      rw [Submodule.mem_dualAnnihilator]
      exact fun _ hy => h x.val x.property _ hy)
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (hb (congrArg (fun z : W.dualAnnihilator => z.val) he))
  have hk := LinearMap.finrank_le_finrank_of_injective hi
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  omega

/-- Trace and determinant of a rank-one product after removing its scalar part. -/
theorem trace_determinant (x y z w : K) :
    (x*w+y*z)^2 = -((2*x*w-(x*w+y*z))*(2*y*z-(x*w+y*z)) -
        (2*x*z)*(2*y*w)) := by
  ring

/-- The root comparison in the cubic cycle identity fixes the
projective coordinate ratio. -/
theorem cycle_root {x y z u v w : K} (hx : x ≠ 0) (hv : v ≠ 0)
    (hvw : v ≠ w) (hxz : x ≠ z)
    (h : (x*v-x*w)*(x*v-z*v)*(x*v-y*u)=0) : x*v=y*u := by
  have k : (x*v-x*w)*(x*v-z*v) ≠ 0 := by
    rw [← mul_sub, ← sub_mul]
    exact mul_ne_zero (mul_ne_zero hx (sub_ne_zero.mpr hvw))
      (mul_ne_zero (sub_ne_zero.mpr hxz) hv)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left k)

/-- The two last-slot weights at the merged anchors. -/
theorem merged_weight {a : K} (ha : a ≠ 0) :
    a^2*((1+a)/a+a-1)=a*(1+a^2) := by
  apply mul_left_cancel₀ ha
  linear_combination a^2*(mul_div_cancel₀ (1+a) ha)

/-- Exceptional case of the pure second moment on the ten labels. -/
theorem remaining_weight [CharP K 3] {a : K} (h : a^2= -1) :
    -2*a^2*(1-a)^2= -a := by
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  linear_combination (-2*a^2+4*a)*h - a*h3

end Sic4.PrincipalDescent
