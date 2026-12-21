import Sic4.TernaryOdd
import Sic4.TernaryUniversal

/-! The coefficient field of the moment obstruction can be the prime
field even when none of the matrices has entries in that field. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing

variable {F : Type} [Field F] {a : Label} {g : List Letter → F}

theorem odd_map (h : OddMoments a g) (f : F →+ ZMod 3) : OddMoments a (f ∘ g) := by
  obtain ⟨⟨per,diag,mark,opp,sq,pol,det⟩,rev,move⟩ := h
  have n (m : ℕ) (x : F) : f ((m:F)*x) = m * f x := by
    simpa only [nsmul_eq_mul] using map_nsmul f m x
  have z (m : ℤ) (x : F) : f ((m:F)*x) = m * f x := by
    simpa only [zsmul_eq_mul] using map_zsmul f m x
  have four (x : F) : f (4*x) = 4 * f x := by simpa using n 4 x
  have five (x : F) : f (5*x) = 5 * f x := by simpa using n 5 x
  refine ⟨⟨fun _ _ h => congrArg f (per _ _ h),fun i w => congrArg f (diag i w),
    fun i w => congrArg f (mark i w),?_,?_,?_,?_⟩,?_,?_⟩
  · intro i j w ne
    simpa only [five] using congrArg f (opp i j w ne)
  · intro i j w
    simpa only [map_sum,four] using congrArg f (sq i j w)
  · intro i j k l w
    simpa only [map_sum,four,five,map_add] using congrArg f (pol i j k l w)
  · intro p q w
    simpa only [map_sum,z,map_zero] using congrArg f (det p q w)
  · intro w
    simpa only [map_neg] using congrArg f (rev w)
  · intro σ w
    simpa only [n] using congrArg f (move σ w)

theorem odd_prime [CharP F 3] (h : OddMoments a g) {w : List Letter} (one : g w = 1) :
    ∃ r : List Letter → ZMod 3, OddMoments a r ∧ r w = 1 := by
  letI : Algebra (ZMod 3) F := ZMod.algebra _ _
  let f := Algebra.linearMap (ZMod 3) F
  have inj : Function.Injective f := (algebraMap (ZMod 3) F).injective
  obtain ⟨l,e⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨_,odd_map h l.toAddMonoidHom,?_⟩
  change l (g w) = _
  rw [one]
  have z : f 1 = 1 := map_one (algebraMap (ZMod 3) F)
  rw [← z]
  exact DFunLike.congr_fun e 1

/-- A nonstandard SIC forces a solution of a linear system over the
three-element field, independently of the field of definition of the SIC. -/
theorem prime_obstruction (a : Label) (S : SIC) (ns : ¬ S.IsStandard) :
    ∃ r : List Letter → ZMod 3, OddMoments a r ∧ ∃ w, AdmissibleWord a w ∧ r w = 1 := by
  obtain ⟨V,h3,_⟩ := common_place_three
  letI := h3
  obtain ⟨g,h,w,l,e⟩ := odd_obstruction V a S ns
  obtain ⟨r,rh,re⟩ := odd_prime h e
  exact ⟨r,rh,w,l,re⟩

theorem uniqueness_of_odd_test (a : Label)
    (test : ∀ r : List Letter → ZMod 3, OddMoments a r →
      ∀ w, AdmissibleWord a w → r w = 0) (S : SIC) : S.IsStandard := by
  by_contra ns
  obtain ⟨r,h,w,l,e⟩ := prime_obstruction a S ns
  exact one_ne_zero (e.symm.trans (test r h w l))

end Sic4.SIC
