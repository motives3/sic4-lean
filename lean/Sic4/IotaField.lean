import Sic4.IotaDescent
import Sic4.IotaDiscrepancy

/-! Conditional descent to the field of directed products with the
imaginary unit adjoined. All input conditions refer to fixed labels. -/
noncomputable section
namespace Sic4.SIC
open IntermediateField Finset
open scoped Classical

variable (S : SIC)

/-- A field map taking one entire marked table to another transports
every raw triple, and hence also every directed edge product. -/
theorem mapped_edge_product (T : SIC) (a : Label) (σ : ℂ →+* ℂ)
    (marked : ∀ i j, T.triple a i j = σ (S.triple a i j))
    {i j : Label} (ij : i ≠ j) : T.edgePhaseProduct i j = σ (S.edgePhaseProduct i j) := by
  have formula (U : SIC) (k : Label) : U.triple i j k =
      (U.triple a i j * U.triple a j k * U.triple a k i) /
      (U.triple a i i * U.triple a j j * U.triple a k k) := by
    apply (eq_div_iff (mul_ne_zero
      (mul_ne_zero (U.triple_nz a i i) (U.triple_nz a j j)) (U.triple_nz a k k))).mpr
    simp only [triple, U.unit]
    ring
  rw [T.edge_product_raw ij, S.edge_product_raw ij, map_mul, map_pow, map_ofNat, map_prod]
  congr 1
  apply prod_congr rfl
  intro k _
  rw [formula T k, formula S k]
  simp only [marked, map_div₀, map_mul]

/-- The arithmetic sign ambiguity over the edge products vanishes if
the square field is already full or the degrees six and eight cannot
occur simultaneously as the only possible disagreement counts. -/
theorem signs_over_edges {a : Label}
    (h : S.squaredMark a = S.orientedField ∨ S.NoEvenDiscrepancy a)
    (σ : ℂ →+* ℂ) (edge : ∀ i j, i ≠ j → σ (S.edgePhaseProduct i j) = S.edgePhaseProduct i j)
    (act : S.SignAction a σ) : ∀ i j, σ (S.triple a i j) = S.triple a i j := by
  by_cases same : S.squaredMark a = S.orientedField
  · have sub : S.squaredMark a ≤ σ.eqLocusField (RingHom.id ℂ) := by
      apply Subfield.closure_le.mpr
      rintro _ ⟨i,j,rfl⟩
      change σ (S.triple a i j ^ 2) = S.triple a i j ^ 2
      rw [map_pow]
      exact sq_eq_sq_iff_eq_or_eq_neg.mpr (act i j)
    rw [same] at sub
    exact fun i j => sub (S.mem_orientedField a i j)
  have ns : ¬ S.IsStandard := fun std => same (S.standard_squares std a)
  obtain ⟨T,eq⟩ := S.physical_sign_image a σ act
  have power (i j) : T.triple a i j ^ 2 = S.triple a i j ^ 2 := by
    rw [eq]
    exact sq_eq_sq_iff_eq_or_eq_neg.mpr (act i j)
  have agree (i j) (ij : i ≠ j) : T.edgePhaseProduct i j = S.edgePhaseProduct i j :=
    (S.mapped_edge_product T a σ eq ij).trans (edge i j ij)
  have equiv : S.EquivalentVia T 1 := by
    by_contra diff
    exact (h.resolve_left same) T power (S.even_edge_degrees T a ns power agree diff)
  intro i j
  rw [← eq]
  exact ((S.equivalentVia_iff_triple T 1 a).mp equiv i j).symm

/-- Only the fourth roots of unity are needed in the base field,
subject to the sign condition. -/
theorem descent_with_iota {a : Label}
    (h : S.squaredMark a = S.orientedField ∨ S.NoEvenDiscrepancy a)
    (F : Subfield ℂ) (root : Complex.I ∈ F)
    (edge : ∀ i j, i ≠ j → S.edgePhaseProduct i j ∈ F) : S.orientedField ≤ F := by
  let p (x : Label × Label) := S.triple a x.1 x.2
  have power (x) : p x ^ 16 ∈ F := S.power_from_edges F edge _ _ _
  have check (σ : ℂ →+* ℂ) (fix : ∀ x ∈ F, σ x = x)
      (sg : ∀ x, σ (p x) = p x ∨ σ (p x) = -p x) : ∀ x, σ (p x) = p x :=
    fun x => S.signs_over_edges h σ (fun i j ij => fix _ (edge i j ij))
      (fun i j => sg (i,j)) x.1 x.2
  rw [← S.orientedMark_eq a, orientedMark]
  apply Subfield.closure_le.mpr
  rintro _ ⟨i,j,rfl⟩
  apply complex_descent F _ (phase_algebraic F _ (power (i,j)))
  exact fun σ fix => iota_power_descent F root p (fun _ => S.triple_nz _ _ _)
    power check σ fix (i,j)

/-- The oriented field viewed as an extension of the field generated
by edge products alone. -/
def edgeExtension : IntermediateField S.edgeProductField ℂ :=
  S.orientedField.toIntermediateField (fun x => S.edgeProductField_le x.property)

theorem edgeExtension_le_iota {a : Label}
    (h : S.squaredMark a = S.orientedField ∨ S.NoEvenDiscrepancy a) :
    S.edgeExtension ≤ adjoin S.edgeProductField ({Complex.I} : Set ℂ) := by
  let L := adjoin S.edgeProductField ({Complex.I} : Set ℂ)
  exact S.descent_with_iota h L.toSubfield (mem_adjoin_simple_self _ _)
    (fun _ _ ij => L.algebraMap_mem ⟨_,S.mem_edgeProductField ij⟩)

/-- The relative degree over the edge products alone is at most two,
under the same sign condition. -/
theorem edge_index_le_two {a : Label}
    (h : S.squaredMark a = S.orientedField ∨ S.NoEvenDiscrepancy a) :
    Module.Finite S.edgeProductField S.edgeExtension ∧
    Module.finrank S.edgeProductField S.edgeExtension ≤ 2 := by
  obtain ⟨L,mem,fin,bound⟩ := square_degree S.edgeProductField {Complex.I} (by
    intro z hz
    rw [mem_singleton.mp hz, Complex.I_sq]
    exact neg_mem (one_mem _))
  have sub : S.edgeExtension ≤ L := (S.edgeExtension_le_iota h).trans (adjoin_le_iff.mpr (by
    rintro z (rfl : z = Complex.I)
    exact mem _ (mem_singleton_self _)))
  let f := IntermediateField.inclusion sub
  haveI : Module.Finite S.edgeProductField L := fin
  refine ⟨Module.Finite.of_injective f.toLinearMap f.injective,
    (IntermediateField.finrank_le_of_le_right sub).trans ?_⟩
  simpa only [card_singleton,pow_one] using bound

end Sic4.SIC
