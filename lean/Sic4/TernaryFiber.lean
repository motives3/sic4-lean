import Sic4.ValuativeFiniteness
import Mathlib.Algebra.CharP.Algebra

/-! A valuative finiteness criterion for normalized reciprocal Grams
over a fixed field of characteristic three. -/

noncomputable section
namespace Sic4.SIC
open Matrix Filter Polynomial IsLocalRing

def ternaryChart (F : Type) [Field F] (a : Label) : Set (Matrix Label Label F) :=
  {G | G.rank ≤ 4 ∧ (∀ i, G i i = 1) ∧ (∀ i j, i ≠ j → G i j * G j i = 1/5) ∧
    ∀ j, G a j = 1}

private abbrev SequenceField (F : Type) := Germ (hyperfilter ℕ : Filter ℕ) F

/-- Evaluating at the reciprocals of distinct entries embeds the
polynomial ring into the ultrapower. A valuation at the variable
then gives the original sequence a pole. -/
private theorem sequence_pole {F : Type} [Field F] [CharP F 3] {s : ℕ → F}
    (hs : Function.Injective s) :
    ∃ V : ValuationSubring (SequenceField F), CharP (ResidueField V) 3 ∧
      Germ.coeRingHom (hyperfilter ℕ : Filter ℕ) s ∉ V := by
  classical
  let π : (ℕ → F) →+* SequenceField F := Germ.coeRingHom _
  let φ : F[X] →+* SequenceField F :=
    π.comp (Pi.ringHom fun n => evalRingHom ((s n)⁻¹))
  have inj : Function.Injective φ := by
    apply (RingHom.injective_iff_ker_eq_bot φ).mpr
    apply le_bot_iff.mp
    intro p hp
    change p = 0
    by_contra ne
    have ev : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), p.eval ((s n)⁻¹) = 0 :=
      (Germ.coe_eq (l := (hyperfilter ℕ : Filter ℕ))
        (f := fun n => p.eval ((s n)⁻¹)) (g := fun _ => 0)).mp hp
    have fin : ((fun n => (s n)⁻¹) ⁻¹' (↑p.roots.toFinset : Set F)).Finite :=
      (Finset.finite_toSet _).preimage (inv_injective.comp hs).injOn
    obtain ⟨n,hn,hr⟩ := (ev.and (hyperfilter_le_cofinite fin.compl_mem_cofinite)).exists
    apply hr
    change (s n)⁻¹ ∈ p.roots.toFinset
    rwa [Multiset.mem_toFinset,Polynomial.mem_roots ne]
  obtain ⟨V,hV,pole⟩ := valuation_at_variable φ inj
  let c : F →+* V := (φ.comp C).codRestrict V.toSubring hV
  refine ⟨V,charP_of_injective_ringHom ((residue V).comp c).injective 3,?_⟩
  have eq : φ X = (π s)⁻¹ := by
    change π (fun n => eval ((s n)⁻¹) X) = π s⁻¹
    simp only [eval_X,Pi.inv_def]
  rw [eq,inv_inv] at pole
  exact pole

/-- Factor each matrix through four coordinates before passing to the
field quotient of the sequence ring. -/
private theorem sequence_gram {F K : Type} [Field F] [CharP F 3] [Field K] {a : Label}
    (π : (ℕ → F) →+* K) (G : ℕ → Matrix Label Label F) (hG : ∀ n, G n ∈ ternaryChart F a) :
    ∃ R : Reciprocal K (1/5), (∀ i, R.gram a i = 1) ∧
      ∀ i j, R.gram i j = π (fun n => G n i j) := by
  choose L U fac using fun n => Reciprocal.rank_factor (G n) (hG n).1
  let v (i : Label) (k : Fin 4) := π fun n => L n i k
  let u (j : Label) (k : Fin 4) := π fun n => U n k j
  have gram (i j : Label) : v i ⬝ᵥ u j = π (fun n => G n i j) := by
    have eq : (fun n => G n i j) =
        ∑ k : Fin 4, (fun n => L n i k) * (fun n => U n k j) := by
      funext n
      rw [fac n,Matrix.mul_apply]
      simp only [Finset.sum_apply,Pi.mul_apply]
    rw [eq,map_sum]
    simp only [dotProduct,v,u,map_mul]
  have one (i j : Label) (eq : ∀ n, G n i j = 1) : v i ⬝ᵥ u j = 1 := by
    rw [gram,show (fun n => G n i j) = 1 from funext eq,map_one]
  let c := π.comp (Pi.constRingHom ℕ F)
  have angle : c (1/5) = 1/5 := by rw [map_div₀,map_one,map_ofNat]
  have opp (i j : Label) (ne : i ≠ j) : (v i ⬝ᵥ u j) * (v j ⬝ᵥ u i) = 1/5 := by
    rw [gram,gram,← map_mul,← angle]
    exact congrArg π (funext fun n => (hG n).2.2.1 i j ne)
  have ne : (1 : K)/5 ≠ 1 := by
    rw [← angle,← map_one c]
    apply c.injective.ne
    have h3 : (3 : F) = 0 := by simpa using CharP.cast_eq_zero F 3
    have h5 : (5 : F) = -1 := by linear_combination 2 * h3
    rw [h5,div_neg_eq_neg_div,div_one]
    intro e
    apply (one_ne_zero : (1 : F) ≠ 0)
    linear_combination h3 + e
  exact ⟨⟨u,v,fun i => one i i (fun n => (hG n).2.1 i),opp,ne⟩,
    fun i => one a i (fun n => (hG n).2.2.2 i),gram⟩

/-- The valuation hypothesis ranges over extensions, while all
matrices counted in the conclusion have entries in the same field F. -/
theorem finite_fiber_of_units {a : Label}
    (h : ∀ (K : Type) [Field K] (V : ValuationSubring K) [CharP (ResidueField V) 3]
      (R : Reciprocal K (1/5)), (∀ i, R.gram a i = 1) → ∀ i j, R.gram i j ∈ V)
    (F : Type) [Field F] [CharP F 3] : (ternaryChart F a).Finite := by
  let values (i j : Label) := (fun G : Matrix Label Label F => G i j) '' ternaryChart F a
  have finite (i j : Label) : (values i j).Finite := by
    by_contra inf
    let f := Set.Infinite.natEmbedding _ inf
    have pick (n : ℕ) : ∃ G ∈ ternaryChart F a, G i j = (f n).val := (f n).property
    choose G hG hv using pick
    have inj : Function.Injective (fun n => G n i j) := by
      intro m n e
      exact f.injective (Subtype.ext ((hv m).symm.trans (e.trans (hv n))))
    obtain ⟨V,h3,pole⟩ := sequence_pole inj
    letI := h3
    obtain ⟨R,mark,gram⟩ := sequence_gram (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)) G hG
    exact pole (gram i j ▸ h (SequenceField F) V R mark i j)
  exact (Set.Finite.pi fun i => Set.Finite.pi (finite i)).subset
    (fun G hG _ _ _ _ => ⟨G,hG,rfl⟩)

end Sic4.SIC
