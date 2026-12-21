import Sic4.PoleStability

/-! A proper direct summand of the dyad span carries both moment equations.
The factor-dimension inequality in the final statement is an explicit
hypothesis. Neither this hypothesis nor connectedness is assumed in the
unconditional row and column deletion tests. -/
noncomputable section
namespace Sic4.PolePartition
open Matrix PoleMoments
open scoped Classical
variable {ι κ F : Type} [Field F] [Fintype ι] [Fintype κ]
    {N : Matrix ι ι F} {H : Set ι} {X : Matrix ι κ F} {Y : Matrix κ ι F}

theorem moments_of_dyad_split (fac : X * Y = N) (hr : N.rank = Fintype.card κ)
    (nil : N * N = 0)
    (pol : ∀ a b c d, ∑ i, (N a i * N i b) * (N c i * N i d) = 0)
    (sep : Disjoint (Submodule.span F (dyad X Y '' H))
      (Submodule.span F (dyad X Y '' Hᶜ))) : Moments N H := by
  have ds : Disjoint (Submodule.span F (dyad X Y '' (H.toFinset : Set ι)))
      (Submodule.span F (dyad X Y '' (H.toFinset : Set ι)ᶜ)) := by simpa using sep
  have both (a b c d : ι) := middle_moments fac hr nil pol ds
    (Finset.Subset.refl H.toFinset) a b c d (fun _ hi hn => (hn hi).elim)
  exact ⟨fun i j => (both i j i j).1,fun i j k l => (both i j k l).2⟩

/-- An isolated label cannot carry the local linear moment. -/
theorem Restrictions.at_least_two (h : Restrictions N) (hn : H.Nonempty) (m : Moments N H) :
    2 ≤ H.toFinset.card := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := h.col i
  obtain ⟨k,hk⟩ := h.row i
  have pos := Finset.card_pos.mpr (show H.toFinset.Nonempty from ⟨i,Set.mem_toFinset.mpr hi⟩)
  by_contra! hsmall
  have one : H.toFinset.card = 1 := by omega
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp one
  have e : i = x := Finset.mem_singleton.mp (hx ▸ (Set.mem_toFinset.mpr hi : i ∈ H.toFinset))
  have hz := m.1 j k
  rw [hx,Finset.sum_singleton,← e] at hz
  exact mul_ne_zero hj hk hz

/-- Every length-three walk would witness a nonzero triangular minor. -/
theorem Restrictions.no_chain (h : Restrictions N) (m : Moments N H)
    (lo : (N.submatrix (Subtype.val : H → ι) id).rank ≤ 3)
    {a b c d : ι} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (hd : d ∈ H)
    (hab : N a b ≠ 0) (hbc : N b c ≠ 0) (hcd : N c d ≠ 0) : False := by
  have diag (i) : N i i = 0 := by
    by_contra hn
    exact hn (h.oriented hn)
  have hm := rankLE_of_rank (h.inner m lo) ![a,b,c] ![b,c,d]
    (by intro i; fin_cases i <;> first | exact ha | exact hb | exact hc)
    (by intro i; fin_cases i <;> first | exact hb | exact hc | exact hd) (by simp)
  rw [det_fin_three] at hm
  change N a b * N b c * N c d - N a b * N b d * N c c - N a c * N b b * N c d +
      N a c * N b d * N c b + N a d * N b b * N c c - N a d * N b c * N c b = 0 at hm
  rw [diag b,diag c,h.oriented hbc] at hm
  simp only [mul_zero, zero_mul, sub_zero, add_zero] at hm
  exact (mul_ne_zero (mul_ne_zero hab hbc) hcd) hm

end Sic4.PolePartition

namespace Sic4.SIC
open IsLocalRing PoleClass PoleReduction PoleScale PoleMoments PolePartition Matrix
open scoped Classical
variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {A : Gauge R V} {ρ : LogGroup V}

/-- One proper piece of a direct decomposition, subject to the factor
dimension bound. Only the chosen piece has to satisfy that bound. -/
theorem StrictLeading.piece_bounds (hs : StrictLeading A ρ) (c : ℚ →+* V)
    {H : Set (activeRows A)} (hn : H.Nonempty) (outside : (Hᶜ : Set (activeRows A)).Nonempty)
    {X : Matrix (activeRows A) (Fin 4) (ResidueField V)}
    {Y : Matrix (Fin 4) (activeRows A) (ResidueField V)}
    (fac : X * Y = coreMatrix A)
    (sep : Disjoint (Submodule.span (ResidueField V) (dyad X Y '' H))
      (Submodule.span (ResidueField V) (dyad X Y '' Hᶜ)))
    (factor : ((coreMatrix A).submatrix (Subtype.val : H → activeRows A) id).rank +
        ((coreMatrix A).submatrix id (Subtype.val : H → activeRows A)).rank ≤
      Module.finrank (ResidueField V) (Submodule.span (ResidueField V) (dyad X Y '' H)) + 1) :
    Moments (coreMatrix A) H ∧
    ((coreMatrix A).submatrix (Subtype.val : H → activeRows A) id).rank ≤ 3 ∧
    ((coreMatrix A).submatrix id (Subtype.val : H → activeRows A)).rank ≤ 3 ∧
    ((coreMatrix A).submatrix (Subtype.val : H → activeRows A) (Subtype.val : H → activeRows A)).rank ≤ 2 ∧
    2 ≤ ((coreMatrix A).submatrix (Subtype.val : ↥(Hᶜ : Set (activeRows A)) → activeRows A) id).rank ∧
    2 ≤ ((coreMatrix A).submatrix id (Subtype.val : ↥(Hᶜ : Set (activeRows A)) → activeRows A)).rank := by
  letI := Gauge.residue_charZero c
  obtain ⟨_,_,_,_,nil,pol,_⟩ := hs.active_core c
  have r := hs.restrictions c
  have rk := r.rank.trans (Fintype.card_fin 4).symm
  have m := moments_of_dyad_split fac rk nil pol sep
  have n := moments_of_dyad_split fac rk nil pol (H:=Hᶜ) (by rw [compl_compl]; exact sep.symm)
  have nc := r.at_least_two outside n
  have nc' : 2 ≤ (Hᶜ : Set (activeRows A)).toFinset.card := by
    convert nc using 3
  have size := component_size (dyad_moments fac rk nil pol)
    (show H.toFinset.Nonempty by simpa using hn) (by simpa using sep)
  rw [Set.coe_toFinset] at size
  have both : (Hᶜ : Set (activeRows A)).toFinset.card + H.toFinset.card = Fintype.card (activeRows A) := by
    rw [Set.toFinset_compl,add_comm,Finset.card_add_card_compl]
  have up : Fintype.card (activeRows A) ≤ 16 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 16)
  have maxsize : 2 + H.toFinset.card ≤ 16 := (Nat.add_le_add_right nc' _).trans (both.le.trans up)
  have small : ((coreMatrix A).submatrix (Subtype.val : H → activeRows A) id).rank ≤ 3 := by
    by_contra! high
    have ub : ((coreMatrix A).submatrix (Subtype.val : H → activeRows A) id).rank ≤ 4 :=
      (Matrix.rank_submatrix_le _ (Equiv.refl _) _).trans_eq r.rank
    have full := (r.full_iff hn m).mp (le_antisymm ub high)
    rw [full,le_antisymm ub high] at factor
    omega
  have dual := r.proper hn m small
  refine ⟨m,small,dual,r.inner m small,?_,?_⟩
  · by_contra! h
    exact (by decide : ¬ 4 ≤ 3) (((hs.rank_stable c H).1 (Nat.le_of_lt_succ h)).symm.le.trans small)
  · by_contra! h
    exact (by decide : ¬ 4 ≤ 3) (((hs.rank_stable c H).2 (Nat.le_of_lt_succ h)).symm.le.trans dual)

end Sic4.SIC
