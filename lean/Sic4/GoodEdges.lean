import Sic4.EdgePhaseProducts

/-! No nonempty zero subsum on a connected set of edges suffices to
eliminate signs. We use both physical comparisons and field maps. -/
noncomputable section
namespace Sic4.SIC
open Finset

variable (S : SIC)

/-- All fourteen terms are indexed, even when some values are equal. -/
def GoodEdge (i j : Label) : Prop :=
  i ≠ j ∧ ∀ t : Finset Label, t ⊆ (univ.erase i).erase j →
    (∑ k ∈ t, S.trianglePhase i j k) = 0 → t = ∅

theorem phase_edge_sum {i j : Label} (ij : i ≠ j) :
    (∑ k ∈ (univ.erase i).erase j, S.trianglePhase i j k) = 2 * (Real.sqrt 5 : ℂ) := by
  refine Eq.trans ?_ (S.marked_phase_sums i j ij.symm).1
  apply sum_congr rfl
  intro k hk
  simp only [mem_erase] at hk
  exact S.trianglePhase_eq_markedPhase i j k ij hk.1.symm hk.2.1

theorem phase_faces (i j k l : Label) :
    S.trianglePhase i j l * S.trianglePhase j k l =
      S.trianglePhase i j k * S.trianglePhase i k l := by
  unfold trianglePhase
  calc
    _ = S.gramPhase i j * S.gramPhase j k * S.gramPhase k l * S.gramPhase l i *
        (S.gramPhase j l * S.gramPhase l j) := by ring
    _ = _ := by
      rw [S.gramPhase_cancel, mul_one]
      conv_rhs => rw [show S.gramPhase i j * S.gramPhase j k * S.gramPhase k i *
        (S.gramPhase i k * S.gramPhase k l * S.gramPhase l i) =
        S.gramPhase i j * S.gramPhase j k * S.gramPhase k l * S.gramPhase l i *
          (S.gramPhase k i * S.gramPhase i k) by ring]
      rw [S.gramPhase_cancel, mul_one]

/-- The good-edge relation is undirected. -/
theorem GoodEdge.symm {S : SIC} {i j : Label} (h : S.GoodEdge i j) :
    S.GoodEdge j i := by
  refine ⟨h.1.symm,fun t ht hz => h.2 t (by rwa [erase_right_comm]) ?_⟩
  have he (k : Label) : star (S.trianglePhase j i k) = S.trianglePhase i j k := by
    have d (x y : Label) : star (S.gramPhase x y) = S.gramPhase y x := by
      apply mul_left_cancel₀ (S.gramPhase_ne_zero x y)
      rw [Complex.star_def,Complex.mul_conj,gramPhase_unit,Complex.ofReal_one,gramPhase_cancel]
    simp only [trianglePhase,StarMul.star_mul,d]
    ring
  simpa only [star_sum,he,star_zero] using congrArg star hz

open scoped Classical in
theorem phase_changes_sum {i j : Label} (ij : i ≠ j) (q : Label → ℂ)
    (signs : ∀ k, q k = S.trianglePhase i j k ∨ q k = -S.trianglePhase i j k)
    (sm : (∑ k ∈ (univ.erase i).erase j, q k) = 2 * (Real.sqrt 5 : ℂ)) :
    (∑ k ∈ ((univ.erase i).erase j).filter (fun k => q k ≠ S.trianglePhase i j k),
      S.trianglePhase i j k) = 0 := by
  classical
  let s := (univ.erase i).erase j
  let p := S.trianglePhase i j
  let t := s.filter (fun k => q k ≠ p k)
  have e : (2 : ℂ) * ∑ k ∈ t, p k = (∑ k ∈ s, p k) - ∑ k ∈ s, q k := by
    unfold t
    rw [← sum_sub_distrib, sum_filter,mul_sum]
    apply sum_congr rfl
    intro k _
    split
    · next ne =>
        have he : q k = -p k := (signs k).resolve_left ne
        rw [he]
        ring
    · next eq => rw [not_ne_iff.mp eq]; ring
  change (2 : ℂ) * ∑ k ∈ t, S.trianglePhase i j k =
    (∑ k ∈ (univ.erase i).erase j, S.trianglePhase i j k) - ∑ k ∈ (univ.erase i).erase j, q k at e
  rw [S.phase_edge_sum ij,sm,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

/-- Any nonempty zero subsum has between two and nine indexed terms. -/
theorem zero_subsum_bounds {i j : Label} (ij : i ≠ j) (t : Finset Label)
    (ht : t ⊆ (univ.erase i).erase j) (ne : t.Nonempty)
    (hz : (∑ k ∈ t, S.trianglePhase i j k) = 0) : 2 ≤ t.card ∧ t.card ≤ 9 := by
  have pos := card_pos.mpr ne
  have one : t.card ≠ 1 := by
    intro e
    obtain ⟨k,rfl⟩ := card_eq_one.mp e
    rw [sum_singleton] at hz
    exact S.trianglePhase_ne_zero _ _ _ hz
  let s := (univ.erase i).erase j
  have cnt : s.card = 14 := by
    unfold s
    rw [card_erase_of_mem (by simp [ij.symm]),card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
  have sub : ∑ k ∈ s \ t, S.trianglePhase i j k = 2 * (Real.sqrt 5 : ℂ) := by
    rw [sum_sdiff_eq_sub ht,hz,sub_zero,S.phase_edge_sum ij]
  have unit (k : Label) : (S.trianglePhase i j k).re ≤ 1 := by
    have eq : Complex.normSq (S.trianglePhase i j k) = 1 := by
      simp only [trianglePhase,map_mul,gramPhase_unit,mul_one]
    rw [Complex.normSq_apply] at eq
    nlinarith [sq_nonneg (S.trianglePhase i j k).im]
  have re : (∑ k ∈ s \ t, (S.trianglePhase i j k).re) = 2 * Real.sqrt 5 := by
    have h := congrArg Complex.re sub
    simp only [← Complex.coe_reAddGroupHom,map_sum] at h
    simpa using h
  have le : 2 * Real.sqrt 5 ≤ ((s \ t).card : ℝ) := by
    rw [← re]
    simpa using sum_le_sum (s := s \ t) (fun k _ => unit k)
  have f : 4 < (s \ t).card := by
    have hl : (4:ℝ) < ((s \ t).card : ℝ) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
    exact_mod_cast hl
  rw [card_sdiff_of_subset ht,cnt] at f
  omega

/-- On one good edge, no sign can change. -/
theorem good_edge_equal {i j : Label} (h : S.GoodEdge i j) (q : Label → ℂ)
    (diag : q i = 1) (diag' : q j = 1)
    (signs : ∀ k, q k = S.trianglePhase i j k ∨ q k = -S.trianglePhase i j k)
    (sm : (∑ k ∈ (univ.erase i).erase j, q k) = 2 * (Real.sqrt 5 : ℂ)) :
    ∀ k, q k = S.trianglePhase i j k := by
  classical
  let s := (univ.erase i).erase j
  let p := S.trianglePhase i j
  let t := s.filter (fun k => q k ≠ p k)
  have st : t = ∅ := h.2 t (filter_subset _ _) (S.phase_changes_sum h.1 q signs sm)
  intro k
  by_cases a : k = i
  · rw [a,diag,trianglePhase_right]
  by_cases b : k = j
  · rw [b,diag',trianglePhase_middle]
  by_contra n
  have mem : k ∈ t := mem_filter.mpr ⟨by simp [s,a,b],n⟩
  rw [st] at mem
  exact notMem_empty _ mem

/-- A path of edges whose triangles agree can be shortened. -/
private theorem propagate_phase
    (paths : ∀ i j, Relation.ReflTransGen S.GoodEdge i j)
    (q : Label → Label → Label → ℂ) (diag : ∀ i l, q i i l = 1)
    (faces : ∀ i j k l, q i j l * q j k l = q i j k * q i k l)
    (agree : ∀ i j, S.GoodEdge i j → ∀ k, q i j k = S.trianglePhase i j k)
    (i j : Label) : ∀ k, q i j k = S.trianglePhase i j k := by
  have aux {x : Label} (reach : Relation.ReflTransGen S.GoodEdge i x) :
      ∀ k, q i x k = S.trianglePhase i x k := by
    induction reach with
    | refl => intro k; rw [diag,trianglePhase_left]
    | @tail x y _ xy ih =>
      intro k
      apply mul_left_cancel₀ (S.trianglePhase_ne_zero i x y)
      have e := faces i x y k
      rw [ih,agree _ _ xy,ih,S.phase_faces] at e
      exact e.symm
  exact aux (paths i j)

theorem signs_of_connected (T : SIC)
    (paths : ∀ i j, Relation.ReflTransGen S.GoodEdge i j)
    (h : S.TriangleSigns T) : S.EquivalentVia T 1 := by
  have agree (i j : Label) (ij : S.GoodEdge i j) :
      ∀ k, T.trianglePhase i j k = S.trianglePhase i j k := by
    apply S.good_edge_equal ij _ (T.trianglePhase_right _ _) (T.trianglePhase_middle _ _) _
      (T.phase_edge_sum ij.1)
    intro k
    have d := h.all i j k
    rw [← trianglePhase_ratio,div_eq_iff (S.trianglePhase_ne_zero i j k),
      div_eq_iff (S.trianglePhase_ne_zero i j k),one_mul,neg_one_mul] at d
    exact d
  apply (S.equivalentVia_iff_triple T 1 0).mpr
  intro i j
  have p := S.propagate_phase paths _ T.trianglePhase_left T.phase_faces agree 0 i j
  have e : S.triangleRatio T 0 i j = 1 := by
    rw [← trianglePhase_ratio,p,div_self (S.trianglePhase_ne_zero 0 i j)]
  unfold triangleRatio at e
  exact ((div_eq_iff (mul_ne_zero (mul_ne_zero (S.overlap_nonzero 0 i)
    (S.overlap_nonzero i j)) (S.overlap_nonzero j 0))).mp e |>.trans (one_mul _)).symm

theorem phase_sign_fixed (paths : ∀ i j, Relation.ReflTransGen S.GoodEdge i j)
    (σ : ℂ →+* ℂ) (sq : σ (Real.sqrt 5 : ℂ) = (Real.sqrt 5 : ℂ))
    (h : ∀ i j k, σ (S.trianglePhase i j k) = S.trianglePhase i j k ∨
      σ (S.trianglePhase i j k) = -S.trianglePhase i j k) :
    ∀ i j k, σ (S.trianglePhase i j k) = S.trianglePhase i j k := by
  apply S.propagate_phase paths (fun i j k => σ (S.trianglePhase i j k))
  · simp
  · intro i j k l
    rw [← map_mul,← map_mul,phase_faces]
  · intro i j ij
    apply S.good_edge_equal ij _ (by simp) (by simp) (h i j)
    rw [← map_sum, S.phase_edge_sum ij.1, map_mul, map_ofNat, sq]

end Sic4.SIC
