import Sic4.FourierTail

/-! Initial forms of linear combinations of word evaluations. -/
noncomputable section
namespace Sic4.SIC
open IsLocalRing FourierTail Finset

variable {K : Type} [Field K] (V : ValuationSubring K)

section Words

variable {I E : Type}

private def wordSum (s : Finset I) (P : I → E → K) (c : I → K) (u : List E) : K :=
  ∑ i ∈ s, c i * (u.map (P i)).prod

/-- Subtracting the contribution of the initial letter at one index
removes this index from the sum for every suffix. -/
private theorem word_step [DecidableEq I] {s : Finset I} {a : I} (ha : a ∉ s)
    (P : I → E → K) (c : I → K) (e : E) (u : List E) :
    wordSum (insert a s) P c (e :: u) - P a e * wordSum (insert a s) P c u =
      wordSum s P (fun i => c i * (P i e - P a e)) u := by
  simp only [wordSum, sum_insert ha, List.map_cons, List.prod_cons, mul_add, mul_sum]
  rw [add_sub_add_comm, show c a * (P a e * (u.map (P a)).prod) -
      P a e * (c a * (u.map (P a)).prod) = 0 by ring,zero_add,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Bounding the words of length at most one less than the number of
points bounds the entire series, even over an infinite alphabet. -/
private theorem word_bound (s : Finset I) (P : I → E → K) (hp : ∀ i e, P i e ∈ V)
    (c : I → K) (d : K)
    (bound : ∀ u : List E, u.length ≤ s.card - 1 →
      V.valuation (wordSum s P c u) ≤ V.valuation d) :
    ∀ u, V.valuation (wordSum s P c u) ≤ V.valuation d := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => intro u; simp [wordSum]
  | @insert a s ha ih =>
    let f := wordSum (insert a s) P c
    have mul_bound (e : E) (u : List E) (h : V.valuation (f u) ≤ V.valuation d) :
        V.valuation (P a e * f u) ≤ V.valuation d :=
      (show V.valuation (P a e * f u) ≤ V.valuation (f u) from
        (V.valuation_le_iff _ _).mpr ⟨⟨P a e,hp a e⟩,rfl⟩).trans h
    intro u
    induction u with
    | nil => exact bound [] (Nat.zero_le _)
    | cons e u hu =>
      have small : V.valuation (f (e :: u) - P a e * f u) ≤ V.valuation d := by
        unfold f
        rw [word_step ha]
        refine ih _ ?_ u
        intro w hw
        by_cases empty : s = ∅
        · rw [empty,wordSum,sum_empty]
          exact (V.valuation_le_iff _ _).mpr ⟨0,zero_mul d⟩
        have pos := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
        rw [← word_step ha P c]
        apply V.valuation.map_sub_le
        · apply bound
          rw [card_insert_of_notMem ha,List.length_cons]
          omega
        · apply mul_bound
          apply bound
          rw [card_insert_of_notMem ha]
          omega
      have h := V.valuation.map_add_le small (mul_bound e u hu)
      rwa [sub_add_cancel] at h

theorem finite_short_words (E : Type) [Finite E] (n : ℕ) :
    {u : List E | u.length ≤ n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List E)).subset
    intro u h
    simpa using h
  | succ n ih =>
    have s := ((Set.finite_univ (α := E)).prod ih).image (fun p => p.1 :: p.2)
    apply (s.insert []).subset
    rintro (_|⟨e,u⟩) h
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨(e,u),⟨Set.mem_univ e,by simpa using h⟩,rfl⟩

/-- For r point evaluations on integral letter weights, a word of length
at most r minus one attains the largest value. Repeated points are allowed. -/
theorem short_word_maximum [Fintype I] [Finite E] (c : I → K) (P : I → E → K)
    (hp : ∀ i e, P i e ∈ V) :
    ∃ w : List E, w.length ≤ Fintype.card I - 1 ∧ ∀ u : List E,
      V.valuation (∑ i, c i * (u.map (P i)).prod) ≤
      V.valuation (∑ i, c i * (w.map (P i)).prod) := by
  classical
  let t := finite_short_words E (Fintype.card I - 1)
  have nonempty : t.toFinset.Nonempty := ⟨[],t.mem_toFinset.mpr (Nat.zero_le _)⟩
  obtain ⟨w,hw,b⟩ := exists_max_image t.toFinset (fun u => V.valuation (wordSum univ P c u)) nonempty
  refine ⟨w,t.mem_toFinset.mp hw,word_bound V univ P hp c (wordSum univ P c w) ?_⟩
  intro u hu
  rw [card_univ] at hu
  exact b u (t.mem_toFinset.mpr hu)

theorem word_maximum [Fintype I] [Finite E] (c : I → K) (P : I → E → K)
    (hp : ∀ i e, P i e ∈ V) :
    ∃ w : List E, ∀ u : List E,
      V.valuation (∑ i, c i * (u.map (P i)).prod) ≤
      V.valuation (∑ i, c i * (w.map (P i)).prod) := by
  obtain ⟨w,_,hw⟩ := short_word_maximum V c P hp
  exact ⟨w,hw⟩

end Words

variable {W : Type} {n : ℕ} (U : Submodule K (W → K)) (b : Fin n → W)
    (mx : ∀ f ∈ U, f ≠ 0 → ∃ w, ∀ u, V.valuation (f u) ≤ V.valuation (f w))
    (test : ∀ f ∈ U, ∀ g : W → ResidueField V, (∀ u, Reduces V (f u) (g u)) →
      (∀ i, g (b i) = 0) → g = 0)

include mx test

/-- Restriction is injective if every integral member with zero residues
at the test positions vanishes in the residue field. -/
theorem evaluation_injective :
    Function.Injective (fun f : U => fun i => f.val (b i)) := by
  intro f h eq
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  let x := f.val - h.val
  have mem : x ∈ U := U.sub_mem f.property h.property
  obtain ⟨w,hw⟩ := mx x mem hn
  have nz : x w ≠ 0 := by
    intro e
    apply hn
    funext u
    obtain ⟨a,ha⟩ := (V.valuation_le_iff _ _).mp (hw u)
    rw [e,mul_zero] at ha
    exact ha.symm
  let y := (x w)⁻¹ • x
  have integral (u) : y u ∈ V := by
    obtain ⟨a,ha⟩ := (V.valuation_le_iff _ _).mp (hw u)
    change (x w)⁻¹ * x u ∈ V
    rw [← ha,mul_comm, mul_assoc, mul_inv_cancel₀ nz,mul_one]
    exact a.property
  choose g red using fun u => red_of_mem (integral u)
  have zero : g = 0 := by
    apply test y (U.smul_mem _ mem) g red
    intro i
    have at_i : x (b i) = 0 := sub_eq_zero.mpr (congrFun eq i)
    apply (red _).unique
    change Reduces V ((x w)⁻¹ * x (b i)) 0
    rw [at_i,mul_zero]
    exact ⟨0,rfl,map_zero _⟩
  have one : g w = 1 := by
    apply (red _).unique
    change Reduces V ((x w)⁻¹ * x w) 1
    rw [inv_mul_cancel₀ nz]
    exact ⟨1,rfl,map_one _⟩
  exact zero_ne_one ((congrFun zero w).symm.trans one)

theorem finrank_of_residue_test : Module.finrank K U ≤ n := by
  let e : U →ₗ[K] (Fin n → K) :=
    { toFun := fun f i => f.val (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective e := evaluation_injective V U b mx test
  simpa only [Module.finrank_pi, Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective inj

end Sic4.SIC
