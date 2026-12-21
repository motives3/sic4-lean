import Sic4.EdgeSelection
import Sic4.OneEdge

/-! Generators for the oriented triple field over one marked square field. -/
noncomputable section
namespace Sic4.SIC
open Finset
open scoped Classical
variable (S : SIC)

theorem mem_squaredMark (a i j : Label) : S.triple a i j ^ 2 ∈ S.squaredMark a :=
  Subfield.subset_closure ⟨i,j,rfl⟩

theorem squaredMark_le (a : Label) : S.squaredMark a ≤ S.orientedField := by
  apply Subfield.closure_le.mpr
  rintro _ ⟨i,j,rfl⟩
  exact pow_mem (S.mem_orientedField a i j) 2

private theorem raw_low {a i : Label} (ai : a ≠ i) (t : Finset Label)
    (ht : t ⊆ others a i) (sm : (∑ j ∈ t, S.triple a i j) = 2/5) : 5 ≤ t.card := by
  have rest : (∑ j ∈ others a i \ t, S.trianglePhase a i j) = 0 := by
    calc
      _ = ∑ j ∈ others a i \ t, (5 * (Real.sqrt 5 : ℂ)) * S.triple a i j := by
        apply sum_congr rfl
        intro j hj
        have h := (mem_sdiff.mp hj).1
        exact S.trianglePhase_eq_markedPhase a i j ai (mem_erase.mp h).1.symm
          (mem_erase.mp (mem_erase.mp h).2).1
      _ = 0 := by
        rw [← mul_sum,sum_sdiff_eq_sub ht,sm,others,S.raw_edge_sum a i ai.symm,sub_self,mul_zero]
  have size := others_card ai
  rw [Fintype.card_coe] at size
  have b : (others a i \ t).card ≤ 9 := by
    rcases (others a i \ t).eq_empty_or_nonempty with h|h
    · simp [h]
    exact (S.zero_subsum_bounds ai _ sdiff_subset h rest).2
  rw [card_sdiff_of_subset ht] at b
  omega

private theorem algebraic_by_square (F : Subfield ℂ) (z : ℂ) (p : z^2 ∈ F) :
    IsAlgebraic F z := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  exact isAlgebraic_algebraMap (R := F) (A := ℂ) ⟨_,p⟩

private theorem raw_acts (F : Subfield ℂ) (a i : Label) (sub : S.squaredMark a ≤ F)
    (σ : ℂ →+* ℂ) (fix : ∀ x ∈ F, σ x = x) : EdgeSelection.acts (S.triple a i) σ := by
  intro j
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,fix _ (sub (S.mem_squaredMark a i j))]

/-- At most four entries control the whole row. A specified entry
outside the square field may be included in the selection. -/
theorem four_on_edge {a i : Label} (ai : a ≠ i) (z : Label) :
    ∃ B ⊆ others a i, B.card ≤ 4 ∧
      (∀ F : Subfield ℂ, S.squaredMark a ≤ F →
        (∀ j ∈ B, S.triple a i j ∈ F) → ∀ j, S.triple a i j ∈ F) ∧
      (z ∈ others a i → S.triple a i z ∉ S.squaredMark a → z ∈ B) := by
  obtain ⟨B,hB,sz,ctrl,hit⟩ := EdgeSelection.select (S.triple a i) (others a i) z
    (S.triple_nz a i) (S.raw_edge_sum a i ai.symm) (S.raw_low ai)
  have size := others_card ai
  rw [Fintype.card_coe] at size
  refine ⟨B,hB,by omega,?_,?_⟩
  · intro F sub mem j
    apply complex_descent F _ (algebraic_by_square F _ (sub (S.mem_squaredMark a i j)))
    intro σ fix
    by_cases ja : j = a
    · rw [ja,triple,S.unit,mul_one,S.overlap_reciprocal,if_neg ai,map_div₀,map_one,map_ofNat]
    by_cases ji : j = i
    · rw [ji,triple,S.unit,mul_one,S.overlap_reciprocal,if_neg ai,map_div₀,map_one,map_ofNat]
    exact ctrl σ (S.raw_acts F a i sub σ fix) (fun k hk => fix _ (mem k hk)) j (by
      simp [others,ja,ji])
  · intro hz n
    apply hit hz
    by_contra no
    apply n
    apply complex_descent _ _ (algebraic_by_square _ _ (S.mem_squaredMark a i z))
    intro σ fix
    by_contra ne
    exact no ⟨σ,S.raw_acts _ a i le_rfl σ fix,ne⟩

/-- A set of marked values which generates the oriented field over
the squared mark. Generation is phrased by containment in subfields. -/
def Generates (a : Label) (B : Finset ℂ) : Prop :=
  (∀ z ∈ B, ∃ i j, S.triple a i j = z) ∧
  ∀ F : Subfield ℂ, S.squaredMark a ≤ F → (∀ z ∈ B, z ∈ F) → S.orientedField ≤ F

private theorem five_in (F : Subfield ℂ) : (5 : ℂ) ∈ F := by
  rw [show (5 : ℂ) = 1+1+(1+1)+1 by norm_num]
  exact add_mem (add_mem (add_mem F.one_mem F.one_mem) (add_mem F.one_mem F.one_mem)) F.one_mem

private theorem reverse_mem (F : Subfield ℂ) (a i j : Label) (h : S.triple a j i ∈ F) :
    S.triple a i j ∈ F := by
  have pair (x y) : overlap (S.v x) (S.v y) * overlap (S.v y) (S.v x) ∈ F := by
    rw [S.overlap_reciprocal]
    split
    · exact F.one_mem
    exact F.div_mem F.one_mem (five_in F)
  have e : S.triple a i j * S.triple a j i ∈ F := by
    convert F.mul_mem (F.mul_mem (pair a i) (pair i j)) (pair j a) using 1
    unfold triple
    ring
  simpa only [mul_div_cancel_right₀ _ (S.triple_nz a j i)] using F.div_mem e h

/-- Two rows need at most seven selected values in total. If the
first row has a movable term, use its reverse in the second row. -/
theorem seven_generators (a : Label) : ∃ B, S.Generates a B ∧ B.card ≤ 7 := by
  let b : Label := if a = 0 then 1 else 0
  have ab : a ≠ b := by unfold b; split <;> simp_all
  have size := others_card ab
  rw [Fintype.card_coe] at size
  by_cases fixed : ∀ j, S.triple a b j ∈ S.squaredMark a
  · obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (others a b).card by omega)
    have ac := (mem_erase.mp (mem_erase.mp hc).2).1.symm
    have bc := (mem_erase.mp hc).1.symm
    obtain ⟨C,_,sz,rc,_⟩ := S.four_on_edge ac b
    refine ⟨C.image (S.triple a c),⟨?_,?_⟩,card_image_le.trans (by omega)⟩
    · intro z hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      exact ⟨_,_,rfl⟩
    · intro F sub mem
      exact S.oriented_of_rows ab ac bc F (fun i j => sub (S.mem_squaredMark a i j))
        (fun j => sub (fixed j)) (rc F sub (fun j hj => mem _ (mem_image_of_mem _ hj)))
  push Not at fixed
  obtain ⟨c,n⟩ := fixed
  have ca : c ≠ a := by
    rintro rfl
    apply n
    rw [triple,S.unit,mul_one,S.overlap_reciprocal,if_neg ab]
    exact div_mem (one_mem _) (five_in _)
  have cb : c ≠ b := by
    intro e
    apply n
    rw [e,triple,S.unit,mul_one,S.overlap_reciprocal,if_neg ab]
    exact div_mem (one_mem _) (five_in _)
  obtain ⟨B,_,sz,rb,hit⟩ := S.four_on_edge ab c
  obtain ⟨C,_,sc,rc,_⟩ := S.four_on_edge ca.symm b
  have hc := hit (by simp [others,ca,cb]) n
  let X := (B.erase c).image (S.triple a b)
  let Y := C.image (S.triple a c)
  refine ⟨X ∪ Y,⟨?_,?_⟩,?_⟩
  · intro z hz
    rcases mem_union.mp hz with hx|hy
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact ⟨b,j,rfl⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact ⟨c,j,rfl⟩
  · intro F sub mem
    have row := rc F sub (fun j hj => mem _ (mem_union_right X (mem_image_of_mem _ hj)))
    refine S.oriented_of_rows ab ca.symm cb.symm F (fun i j => sub (S.mem_squaredMark a i j))
      (rb F sub ?_) row
    intro j hj
    by_cases e : j = c
    · rw [e]
      exact S.reverse_mem F a b c (row b)
    exact mem _ (mem_union_left Y (mem_image_of_mem _ (mem_erase.mpr ⟨e,hj⟩)))
  · have sx : X.card ≤ (B.erase c).card := card_image_le
    rw [card_erase_of_mem hc] at sx
    have sy : Y.card ≤ C.card := card_image_le
    exact (card_union_le X Y).trans (by omega)

/-- With four-column independence the additional generators may
all be taken on any prescribed edge through the mark. -/
theorem FullSpark4.four_generators {S : SIC} (fs : S.FullSpark4) {a b : Label} (ab : a ≠ b) :
    ∃ B ⊆ others a b, S.Generates a (B.image (S.triple a b)) ∧ B.card ≤ 4 := by
  obtain ⟨B,hB,sz,ctrl,_⟩ := S.four_on_edge ab a
  refine ⟨B,hB,⟨?_,?_⟩,sz⟩
  · intro z hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact ⟨b,j,rfl⟩
  · intro F sub mem
    exact fs.oriented_of_row ab F (fun i j => sub (S.mem_squaredMark a i j))
      (ctrl F sub (fun j hj => mem _ (mem_image_of_mem _ hj)))

end Sic4.SIC
