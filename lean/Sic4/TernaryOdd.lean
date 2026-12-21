import Sic4.TernaryLetters
import Sic4.TernarySupport
import Sic4.TernaryDivisors
import Sic4.TernaryConcentration

/-! A characteristic-three obstruction that retains the difference
between a configuration and its conjugate, even if they coalesce. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing FourierTail Finset
open scoped Classical

def OddMoments {F : Type} [Field F] (a : Label) (g : List Letter → F) : Prop :=
  WordEquations a g ∧
  (∀ w, g (w.map (reverseLetter a)) = -g w) ∧
  (∀ (σ : Equiv.Perm Label) w, ↑(edgeFactor a w) * g (reroot a σ w) = g w)

private def weight (p : Orientation) : ℂ := if p.1 then -1 else 1

private def orientationSum (S : SIC) (a : Label) (w : List Letter) : ℂ :=
  ∑ p : Orientation, weight p * wordVal (copyChart S a p).val w

private theorem orientationSum_flip (S : SIC) (a : Label) (w : List Letter) :
    orientationSum S a (w.map (reverseLetter a)) = -orientationSum S a w := by
  unfold orientationSum
  rw [← sum_neg_distrib]
  let e : Equiv.Perm Orientation := Equiv.prodCongr (⟨fun b => !b,fun b => !b,by intro b; cases b <;> rfl,by intro b; cases b <;> rfl⟩ : Equiv.Perm Bool) (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨b,σ⟩
  change _ = -(weight (!b,σ) * wordVal (copyChart S a (!b,σ)).val w)
  rw [flip_word]
  cases b <;> simp [weight]

private theorem orientationSum_move (S : SIC) (a : Label) (p : Equiv.Perm Label) (w : List Letter) :
    ↑(edgeFactor a w) * orientationSum S a (reroot a p w) = orientationSum S a w := by
  unfold orientationSum
  rw [mul_sum]
  let e : Equiv.Perm Orientation := Equiv.prodCongr (Equiv.refl _) (Equiv.mulRight p)
  refine Fintype.sum_equiv e _ _ ?_
  rintro ⟨b,σ⟩
  rw [mul_left_comm,copy_move]
  rfl

private theorem orientationSum_ne (S : SIC) (ns : ¬ S.IsStandard) (a : Label) :
    orientationSum S a ≠ 0 := by
  intro h
  let i : Orientation := (false,1)
  let P (p : Orientation) := (copyChart S a p).val
  have inj : Function.Injective P := fun _ _ e => copy_injective S a ns (Subtype.ext e)
  have e := word_separates P weight (fun w => congrFun h w) (P i)
  simp only [inj.eq_iff,sum_ite_eq',mem_univ,if_true] at e
  exact one_ne_zero e

variable {V : ValuationSubring ℂ} {a : Label} {S : SIC}

private theorem normalized_odd {c : ℂ} {g : List Letter → ResidueField V}
    (red : ∀ w, Reduces V (c * orientationSum S a w) (g w)) :
    OddMoments a g := by
  refine ⟨residue_equations (copyChart S a) (fun p => c * weight p) g ?_,?_,?_⟩
  · intro w
    simpa only [orientationSum,mul_sum,mul_assoc] using red w
  · intro w
    have d := (red (w.map (reverseLetter a))).add (red w)
    rw [orientationSum_flip,mul_neg,neg_add_cancel] at d
    exact eq_neg_of_add_eq_zero_left (d.unique ⟨0,rfl,map_zero _⟩)
  · intro σ w
    have m := (reduces_nat V (edgeFactor a w)).mul (red (reroot a σ w))
    rw [mul_left_comm,orientationSum_move] at m
    exact m.unique (red _)

def AdmissibleWord (a : Label) (w : List Letter) : Prop :=
  w.length ≤ 58800 ∧ (∀ l, w.count l ≤ halfBound a l) ∧
    ∀ l, w.count l = 0 ∨ w.count l.swap = 0

def SparseWord (a : Label) (w : List Letter) : Prop :=
  AdmissibleWord a w ∧ w.length ≤ 2661 ∧
    (univ.filter (fun l => 0 < w.count l)).card ≤ 45 ∧
    (∏ l, (w.count l + 1)) ≤ 2 * Nat.factorial 16

private theorem list_count_eq (e : Letter) (u : List Letter) :
    @List.count Letter instBEqOfDecidableEq e u = u.count e := by
  induction u with
  | nil => rfl
  | cons l v ih => simp only [List.count_cons,beq_iff_eq,ih]

private theorem orientation_card : Fintype.card Orientation = 2 * Nat.factorial 16 := by
  have gen (n : ℕ) [Fintype (Bool × Equiv.Perm (Fin n))] :
      Fintype.card (Bool × Equiv.Perm (Fin n)) = 2 * Nat.factorial n := by
    rw [← Nat.card_eq_fintype_card,Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_bool,
      Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  exact gen 16

private theorem list_size (w : List Letter) : ∑ l, w.count l = w.length := by
  have len := sum_counts w
  simp only [list_count_eq] at len
  exact len

private theorem sparse_bound (w : List Letter)
    (budget : (∏ l, (@List.count Letter instBEqOfDecidableEq l w + 1)) ≤
      Fintype.card Orientation) : (∏ l, (w.count l + 1)) ≤ 2 * Nat.factorial 16 := by
  rw [orientation_card] at budget
  simp only [list_count_eq] at budget
  exact budget

private theorem sparse_of_counts (a : Label) (w : List Letter)
    (hb : ∀ l, w.count l ≤ halfBound a l)
    (hs : ∀ l, w.count l = 0 ∨ w.count l.swap = 0)
    (budget : (∏ l, (w.count l + 1)) ≤ 2 * Nat.factorial 16) :
    SparseWord a w := by
  have cap (l : Letter) : w.count l ≤ 560 :=
    (hb l).trans (by unfold halfBound; split <;> decide)
  have degree := degree_of_product (fun l => w.count l) cap budget
  rw [list_size] at degree
  exact ⟨⟨half_length a w hb hs,hb,hs⟩,degree,support_of_product (fun l => w.count l) budget,budget⟩

/-- Every nonstandard system forces a nonzero odd functional.
First minimize the set of labels on which the maximum is attained.
Collapsing the other labels to the mark preserves that maximum.
Choose a sparse maximizer there before normalizing the full orbit. -/
theorem minimal_odd_obstruction (V : ValuationSubring ℂ) [CharP (ResidueField V) 3]
    (a : Label) (S : SIC) (ns : ¬ S.IsStandard) :
    ∃ g : List Letter → ResidueField V, OddMoments a g ∧
      ∃ A : Finset Label, a ∈ A ∧ ∃ w, LivesOn A w ∧ SparseWord a w ∧ g w = 1 ∧
        ∀ B ⊂ A, a ∈ B → ∀ u, LivesOn B u → g u = 0 := by
  let P (p : Orientation) (l : Letter) := (copyChart S a p).val l.1 l.2
  have intg (p : Orientation) (l : Letter) : P p l ∈ V := by
    obtain ⟨_,_,_,red⟩ := chart_specialization_three V (copyChart S a p).property
    exact (red l.1 l.2).1.mem
  have pair (l : Letter) : ∃ d : ℂ, d ∈ V ∧ d⁻¹ ∈ V ∧ d ≠ 0 ∧
      ∀ p, P p l * P p l.swap = d := by
    by_cases h : l.1 = l.2
    · refine ⟨1,V.one_mem,by simp,one_ne_zero,fun p => ?_⟩
      simp only [P,Prod.fst_swap,Prod.snd_swap,h,(copyChart S a p).property.2.1,one_mul]
    · have h5 : Reduces V 5 5 := by simpa using reduces_nat V 5
      have nz : (5 : ResidueField V) ≠ 0 :=
        (PoleReduction.Ground.five (V := V) ⟨.inr inferInstance⟩).out
      exact ⟨1/5,by rw [one_div]; exact (h5.inv nz).mem,
        by rw [one_div,inv_inv]; exact h5.mem,by norm_num,
        fun p => (copyChart S a p).property.2.2.1 _ _ h⟩
  have fixed (l : Letter) (e : l.swap = l) : halfBound a l = 0 := by
    have d : l.1 = l.2 := congrArg Prod.snd e
    simp [halfBound,d]
  let f := orientationSum S a
  obtain ⟨v,hv⟩ := word_maximum V weight P intg
  change ∀ u, V.valuation (f u) ≤ V.valuation (f v) at hv
  have good (x) (hx : V.valuation (f v) ≤ V.valuation (f x)) : f x ≠ 0 := by
    intro z
    apply orientationSum_ne S ns a
    funext u
    obtain ⟨r,hr⟩ := (V.valuation_le_iff _ _).mp ((hv u).trans hx)
    rw [z,mul_zero] at hr
    exact hr.symm
  let family : Set (Finset Label) :=
    {A | a ∈ A ∧ ∃ x, LivesOn A x ∧ V.valuation (f v) ≤ V.valuation (f x)}
  have ex : family.Nonempty :=
    ⟨univ,mem_univ _,v,(fun _ _ => ⟨mem_univ _,mem_univ _⟩),le_rfl⟩
  obtain ⟨A,⟨root,x,hx,top⟩,minimal⟩ := (Set.toFinite family).exists_minimal ex
  let r (i : Label) := if i ∈ A then i else a
  let q (l : Letter) := (r l.1,r l.2)
  let Q (p : Orientation) (l : Letter) := P p (q l)
  have same {u} (hu : LivesOn A u) : (∑ p, weight p * (u.map (Q p)).prod) = f u := by
    apply sum_congr rfl
    intro p _
    change weight p * (u.map (Q p)).prod = weight p * (u.map (P p)).prod
    have e : u.map (Q p) = u.map (P p) := by
      apply List.map_congr_left
      intro l hl
      obtain ⟨h₁,h₂⟩ := hu l hl
      simp only [Q,q,r,if_pos h₁,if_pos h₂,Prod.mk.eta]
    rw [e]
  have intq (p l) : Q p l ∈ V := intg _ _
  have nx : (∑ p, weight p * (x.map (Q p)).prod) ≠ 0 := by
    rw [same hx]
    exact good x top
  obtain ⟨w,budget,mx,least⟩ := divisor_maximum V weight Q intq ⟨x,nx⟩
  obtain ⟨hb,hs⟩ := balanced_of_shortest V weight Q intq (fun l => halfBound a (q l))
    (fun l => scalar_width S a (q l)) Prod.swap (fun l => pair (q l))
    (fun l eq => fixed (q l) (congrArg q eq)) w least
  simp only [list_count_eq] at hb hs
  have lives : LivesOn A w := by
    intro l hl
    have pos := List.count_pos_iff.mpr hl
    have lim := hb l
    constructor
    · by_contra n
      simp [q,r,n,halfBound] at lim
      omega
    · by_contra n
      simp [q,r,n,halfBound] at lim
      omega
  have cap (l) : w.count l ≤ halfBound a l := by
    by_cases h : l ∈ w
    · obtain ⟨h₁,h₂⟩ := lives l h
      simpa only [q,r,if_pos h₁,if_pos h₂,Prod.mk.eta] using hb l
    · rw [List.count_eq_zero_of_not_mem h]
      exact Nat.zero_le _
  have high := mx x
  rw [same hx,same lives] at high
  have maxi (u) : V.valuation (orientationSum S a u) ≤ V.valuation (orientationSum S a w) :=
    (hv u).trans (top.trans high)
  have nz : orientationSum S a w ≠ 0 := good w (top.trans high)
  let c := (orientationSum S a w)⁻¹
  have integral (u) : c * orientationSum S a u ∈ V := by
    obtain ⟨x,hx⟩ := (V.valuation_le_iff _ _).mp (maxi u)
    unfold c
    rw [← hx,mul_comm,mul_assoc,mul_inv_cancel₀ nz,mul_one]
    exact x.property
  choose g red using fun u => red_of_mem (integral u)
  have dead (B : Finset Label) (sub : B ⊂ A) (ha : a ∈ B) (u : List Letter)
      (hu : LivesOn B u) : g u = 0 := by
    by_contra ng
    have inverse := ((red u).inv ng).mem
    have un : orientationSum S a u ≠ 0 := by
      intro z
      apply ng
      apply (red u).unique
      rw [z,mul_zero]
      exact ⟨0,rfl,map_zero _⟩
    have h : V.valuation (f w) ≤ V.valuation (f u) := by
      apply (V.valuation_le_iff _ _).mpr
      refine ⟨⟨_,inverse⟩,?_⟩
      change (c * orientationSum S a u)⁻¹ * orientationSum S a u = orientationSum S a w
      rw [mul_inv_rev,show c⁻¹ = orientationSum S a w by simp [c]]
      field_simp
    exact sub.2 (minimal ⟨ha,u,hu,(top.trans high).trans h⟩ sub.1)
  refine ⟨g,normalized_odd red,A,root,w,lives,sparse_of_counts a w cap hs
    (sparse_bound w budget),?_,dead⟩
  apply (red w).unique
  rw [show c * orientationSum S a w = 1 from inv_mul_cancel₀ nz]
  exact ⟨1,rfl,map_one _⟩

theorem sparse_odd_obstruction (V : ValuationSubring ℂ) [CharP (ResidueField V) 3]
    (a : Label) (S : SIC) (ns : ¬ S.IsStandard) :
    ∃ g : List Letter → ResidueField V, OddMoments a g ∧
      ∃ w, SparseWord a w ∧ g w = 1 := by
  obtain ⟨g,gh,_,_,w,_,hw,e,_⟩ := minimal_odd_obstruction V a S ns
  exact ⟨g,gh,w,hw,e⟩

theorem odd_obstruction (V : ValuationSubring ℂ) [CharP (ResidueField V) 3]
    (a : Label) (S : SIC) (ns : ¬ S.IsStandard) :
    ∃ g : List Letter → ResidueField V, OddMoments a g ∧
      ∃ w, AdmissibleWord a w ∧ g w = 1 := by
  obtain ⟨g,h,w,hw,e⟩ := sparse_odd_obstruction V a S ns
  exact ⟨g,h,w,hw.1,e⟩

end Sic4.SIC
