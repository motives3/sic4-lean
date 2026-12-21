import Sic4.SixDetermine
import Sic4.SixRephase
import Sic4.SixAlign
import Sic4.SixTransport

/-! A finite criterion for determining whether a SIC is standard.
The permutation is only tested inside the chosen subset. -/
noncomputable section
namespace Sic4.Six
open Matrix Finset
open scoped Matrix

def tripleMatch (S : SIC) (B : Finset Label) (a : Label) (τ : Label → Label) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, S.triple a i j = star (S.triple (τ a) (τ i) (τ j))

theorem mirror_of_triples (S : SIC) (fs : S.FullSpark4) (B : Finset Label) (hb : 4 ≤ B.card)
    (a : Label) (τ : Label → Label) (h : tripleMatch S B a τ) : mirror S B := by
  obtain ⟨z,unit,e⟩ := rephase S B τ a h
  obtain ⟨U,hu,y⟩ := align_gram S fs B hb (fun i => z i • star (S.v (τ i))) e
  apply transport S B τ U hu
  intro i hi
  have inv : star (z i) * z i = 1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,unit i hi,Complex.ofReal_one]
  refine ⟨star (z i),by rw [Complex.star_def,Complex.normSq_conj,unit i hi],?_⟩
  have act := y i hi
  rw [mulVec_smul] at act
  rw [← act,smul_smul,inv,one_smul]

theorem standard_matches (S : SIC) (h : S.IsStandard) (B : Finset Label) (a : Label) :
    ∃ τ : Equiv.Perm Label, tripleMatch S B a τ := by
  obtain ⟨_,τ,act⟩ := S.standard_iff_anti.mp h
  refine ⟨τ,fun i _ j _ => ?_⟩
  rw [← act.triples,star_star]

/-- For a determining set the matching must use one simultaneous map.
There is no requirement about its action on the other ten labels. -/
theorem one_test (S : SIC) (fs : S.FullSpark4) (B : Finset Label) (hb : B.card = 6)
    (d : determines S B) (a : Label) :
    S.IsStandard ↔ ∃ τ : Equiv.Perm Label, tripleMatch S B a τ := by
  refine ⟨fun h => standard_matches S h B a, ?_⟩
  rintro ⟨τ,h⟩
  exact standard_of_mirror S B d (mirror_of_triples S fs B (by omega) a τ h)

/-- The mark may be any one of the six labels. -/
theorem standard_iff_triples (S : SIC) (fs : S.FullSpark4) :
    S.IsStandard ↔ ∀ B : Finset Label, B.card = 6 →
      ∀ a ∈ B, ∃ τ : Equiv.Perm Label, tripleMatch S B a τ := by
  refine ⟨fun h B _ a _ => standard_matches S h B a, fun h => ?_⟩
  obtain ⟨B,hb,d⟩ := determining_six S fs
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < B.card by omega)
  exact (one_test S fs B hb d a).mpr (h B hb a ha)

/-- For a nonstandard input even an arbitrary map fails at each mark
of one determining sextuple. -/
theorem missing_mirror (S : SIC) (fs : S.FullSpark4) (ns : ¬ S.IsStandard) :
    ∃ B : Finset Label, B.card = 6 ∧ determines S B ∧
      ∀ a ∈ B, ∀ τ : Label → Label, ¬ tripleMatch S B a τ := by
  obtain ⟨B,hb,d⟩ := determining_six S fs
  exact ⟨B,hb,d,fun a _ τ h => ns (standard_of_mirror S B d
    (mirror_of_triples S fs B (by omega) a τ h))⟩

end Sic4.Six
