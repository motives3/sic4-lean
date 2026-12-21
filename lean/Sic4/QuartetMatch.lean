import Sic4.QuartetCodes
import Sic4.QuartetSaturation
import Sic4.QuartetPolynomial
import Sic4.QuartetSwap
import Sic4.QuartetCayley

/-! The twelve remaining labels yield half of the 24 permutations of a
fixed four-tuple. No adjacent pair via a transposition can occur. -/

noncomputable section
namespace Sic4.Quartet
open Finset

variable {S T : SIC} (Q : Quartet S) (D : Quartet T)

theorem code_square (x : Label) (hx : x ∈ Q.rest) :
    (∑ i, Q.code x i ^ 2) = 0 := by
  have he := S.quartet_saturation Q.b Q.inj Q.gram x ((Q.mem_rest _).mp hx)
  simp only [code_apply, mul_pow, ← mul_sum, he, mul_zero]

theorem swap_free (x y : Label) (hx : x ∈ Q.rest) (hne : x ≠ y)
    (i j : Fin 4) (hij : i ≠ j) (he : ∀ k, Q.code y k = Q.code x (Equiv.swap i j k)) :
    False := by
  have hu := Q.code_unit x hx
  have h1 := Q.code_sum x hx
  have h2 := Q.code_square x hx
  have hp := quartet_prod_one _ s s_ne h1 h2 hu
  have f := quartet_swap _ s hu h1 h2 hp ssq i j
  exact (Q.swap_distance x y hne i j hij he).elim f.1 f.2

private theorem realize (u : Vec) (h1 : ∑ i, u i = (s:ℂ)) (h2 : ∑ i, u i ^ 2 = 0)
    (hu : ∀ i, Complex.normSq (u i) = 1) :
    ∃ A : Finset (Equiv.Perm (Fin 4)), A.card = 12 ∧
      (∀ g ∈ A, ∀ i j : Fin 4, i ≠ j → g * Equiv.swap i j ∉ A) ∧
      (∀ x ∈ Q.rest, ∃ g ∈ A, ∀ i, Q.code x i = u (g i)) ∧
      (∀ g ∈ A, ∃ x ∈ Q.rest, ∀ i, Q.code x i = u (g i)) := by
  have ex (x : Label) : ∃ g : Equiv.Perm (Fin 4), x ∈ Q.rest → ∀ i, Q.code x i = u (g i) := by
    by_cases h : x ∈ Q.rest
    · obtain ⟨g,e⟩ := quartet_perm (Q.code x) u s s_ne (Q.code_sum x h) (Q.code_square x h)
        (Q.code_unit x h) h1 h2 hu
      exact ⟨g,fun _ => e⟩
    exact ⟨1,fun k => (h k).elim⟩
  choose g hg using ex
  have inj : Set.InjOn g (↑Q.rest : Set Label) := by
    intro x hx y hy h
    apply Q.code_inj
    funext i
    rw [hg x hx, hg y hy, h]
  refine ⟨Q.rest.image g, (card_image_iff.mpr inj).trans Q.rest_card, ?_,
    fun x hx => ⟨g x, mem_image_of_mem _ hx, hg x hx⟩, ?_⟩
  · intro l hl i j hij h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨y,hy,eq⟩ := mem_image.mp h
    have ne : x ≠ y := by
      intro e
      subst y
      have hh := congrArg (fun p : Equiv.Perm (Fin 4) => p i) eq
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hh
      exact hij ((g x).injective hh)
    exact Q.swap_free x y hx ne i j hij (fun k => by
      rw [hg y hy, hg x hx, eq, Equiv.Perm.mul_apply])
  · intro l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    exact ⟨x,hx,hg x hx⟩

theorem matching :
    ∃ p : Equiv.Perm (Fin 4), ∀ x : Label, ∃ y : Label, ∀ i,
      Q.code x i = D.code y (p i) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.rest.card by rw [Q.rest_card]; decide)
  obtain ⟨A,ha,fa,ma,_⟩ := Q.realize (Q.code x) (Q.code_sum x hx)
    (Q.code_square x hx) (Q.code_unit x hx)
  obtain ⟨B,hb,fb,_,mb⟩ := D.realize (Q.code x) (Q.code_sum x hx)
    (Q.code_square x hx) (Q.code_unit x hx)
  obtain ⟨p,hp⟩ := quartet_translate A B ha hb fa fb
  refine ⟨p⁻¹,?_⟩
  intro k
  by_cases hk : k ∈ Q.rest
  · obtain ⟨g,hg,e⟩ := ma k hk
    obtain ⟨l,_,hl⟩ := mb (g*p) ((hp g).mp hg)
    exact ⟨l,fun i => by rw [e, hl, Equiv.Perm.mul_apply, Equiv.Perm.apply_inv_self]⟩
  · rw [rest, mem_compl, not_not] at hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact ⟨D.b (p⁻¹ i),fun j => by rw [Q.code_anchor, D.code_anchor]; simp⟩

end Sic4.Quartet
