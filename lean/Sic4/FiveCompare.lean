import Sic4.FiveJet
import Sic4.FiveRank
import Sic4.FiveExtraRank
import Sic4.FiveCombination
import Sic4.FiveSurjection
import Sic4.SevenCommon

/-! A five-anchor certificate also excludes exactly one additional
common ray. In that case the smaller residual set leaves room for
one more linear equation. -/
noncomputable section
namespace Sic4.Five
open Matrix Sic4.Six Finset
open scoped Matrix

private theorem shared_zero (A : Forms) (N : Pencil) (S T : SIC)
    (hs : fits A N S T) (ht : fits A N T S) (i : Label)
    (hi : i ∈ S.common T) (h : eqs A (S.v i)) (v : value N (S.v i) = 0) :
    quart A N S T (star (S.v i)) (star (S.v i)) (star (S.v i)) (S.v i) = 0 := by
  rw [corrected_sum A N S T hs ht]
  have zero (U V : SIC) (hv : fits A N U V) (m : Label) (e : S.P i = V.P m) :
      ∑ j ∈ (U.common V)ᶜ, corrected A N (star (S.v i)) (S.v i) (U.v j) = 0 := by
    refine sum_eq_zero fun j hj => corrected_off A N _ _ _ h v (hv j hj).1 (hv j hj).2
      (U.unit j) (S.unit i) ?_
    intro eq
    exact mem_compl.mp hj ((U.mem_common V j).mpr ⟨m, (show U.P j = S.P i from eq).trans e⟩)
  obtain ⟨m,e⟩ := (S.mem_common T i).mp hi
  rw [zero S T hs m e,zero T S ht i rfl,sub_self]

private theorem five_eq (S : SIC) (t : I → Label) (i : Label) (hi : i ∉ base t) :
    eqs (Six.measure S t) (S.v i) := by
  intro j jr js jk
  have ne : t j ≠ i := fun e => hi (e ▸ mem_image_of_mem t
    (mem_erase.mpr ⟨jk,(mem_slots j).mpr ⟨jr,js⟩⟩))
  have q : (Six.measure S t j * S.P i).trace = 0 := by
    rw [Six.measure, sub_mul, one_mul, smul_mul_assoc, trace_sub, trace_smul,
      smul_eq_mul, S.tr_pair, if_neg ne, S.tr_P]
    norm_num
  rw [SIC.P,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at q
  exact q

private theorem fit_pair (S T : SIC) (t : I → Label)
    (h : base t ⊆ S.common T) (card : (base t).card = 5)
    (small : (S.common T).card ≤ 6) (N : Fin 8 → Pencil)
    (van : ∀ j, ∀ i ∈ (base t)ᶜ, value (N j) (S.v i) = 0) :
    ∃ c : Fin 8 → ℂ, c ≠ 0 ∧
      (∀ i ∈ (T.common S)ᶜ, value (combine N c) (T.v i) = 0) ∧
      (∀ i ∈ S.common T, i ∉ base t → jet (Six.measure S t) (combine N c) (S.v i) = 0) := by
  have v (j) (i) (hi : i ∈ (S.common T)ᶜ) : value (N j) (S.v i) = 0 :=
    van j i (mem_compl.mpr (fun e => mem_compl.mp hi (h e)))
  by_cases same : base t = S.common T
  · rw [same] at card
    obtain ⟨c,nz,f⟩ := vanish_eight S T card (fun j => value (N j)) v
      (fun j => value_orth S T (N j))
    refine ⟨c,nz,fun i hi => ?_,fun i hi miss => (miss (same.symm ▸ hi)).elim⟩
    rw [value_combine]
    exact f i hi
  have eq : (S.common T).card = 6 := by
    have d := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,same⟩)
    omega
  obtain ⟨m,hm⟩ := card_eq_one.mp
    (show (S.common T \ base t).card = 1 by rw [card_sdiff_of_subset h,eq,card])
  obtain ⟨c,nz,f,g⟩ := vanish_extra S T eq (fun j => value (N j)) v
    (fun j => value_orth S T (N j)) (fun j => jet (Six.measure S t) (N j) (S.v m))
  refine ⟨c,nz,fun i hi => ?_,fun i hi miss => ?_⟩
  · rw [value_combine]
    exact f i hi
  · have im : i ∈ S.common T \ base t := mem_sdiff.mpr ⟨hi,miss⟩
    rw [hm,mem_singleton] at im
    rw [im,jet_combine]
    exact g

/-- This lower bound does not require independence of any four columns
in either configuration. -/
theorem seven_of_certificate (S T : SIC) (t : I → Label) (z w : Vec)
    (card : (base t).card = 5) (b : boundary (Six.measure S t) z w)
    (cert : certificate S t z w) (h : base t ⊆ S.common T) :
    7 ≤ (S.common T).card := by
  by_contra! small
  obtain ⟨N,van,vb,ind⟩ := cert
  obtain ⟨c,nz,vt,extra⟩ := fit_pair S T t h card (by omega) N van
  obtain ⟨p,q⟩ := base_residual S T t h
  have vs (i) (hi : i ∉ base t) : value (combine N c) (S.v i) = 0 := by
    rw [value_combine]
    exact sum_eq_zero fun j _ => by rw [van j i (mem_compl.mpr hi),mul_zero]
  let A := Six.measure S t
  have hs : fits A (combine N c) S T :=
    fun i hi => ⟨p i hi, vs i (fun e => mem_compl.mp hi (h e))⟩
  have ht : fits A (combine N c) T S := fun i hi => ⟨q i hi,vt i hi⟩
  obtain ⟨L,law⟩ := factor A _ S T hs ht
  have hz : L z = 0 := by
    obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra! all
      exact b.1 (funext all)
    have az : Pi.single j (z j)⁻¹ ⬝ᵥ z = 1 := by rw [single_dotProduct, inv_mul_cancel₀ hj]
    rw [← law _ _ az]
    apply at_boundary A _ S T hs ht _ w _ b az
    rw [boundary_combine]
    exact sum_eq_zero fun l _ => by rw [vb l,mul_zero]
  apply nz
  apply ind c L hz
  intro i hi
  rw [← jet_combine, ← law (star (S.v i)) _ (S.unit i)]
  by_cases hc : i ∈ S.common T
  · have n := mem_compl.mp hi
    rw [extra i hc n,shared_zero A _ S T hs ht i hc (five_eq S t i n) (vs i n)]
  · exact (on_list A _ S T hs ht i (mem_compl.mpr hc)).symm

theorem determines_of_certificate (S : SIC) (fs : S.FullSpark4) (t : I → Label) (z w : Vec)
    (card : (base t).card = 5) (b : boundary (Six.measure S t) z w)
    (cert : certificate S t z w) : determines S (base t) :=
  fun T h => Seven.seven_common S T fs (seven_of_certificate S T t z w card b cert h)

end Sic4.Five
