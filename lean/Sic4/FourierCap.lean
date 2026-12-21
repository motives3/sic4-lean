import Sic4.FourierExterior
import Sic4.FourierKernel

/-! Any eight external Fourier endpoints at a single bounded triple are impossible. -/
noncomputable section
namespace Sic4.FourierTail
open IsLocalRing Finset FourierKernel
variable {K : Type} [Field K] {V : ValuationSubring K} {R : Reciprocal K (1/5)}
    {p : Fin 3 ↪ Label} {e k : ResidueField V}

def Endpoint (R : Reciprocal K (1/5)) (p : Fin 3 ↪ Label) (w : Fin 3 → ResidueField V)
    (x : Label) : Prop :=
  ∀ i j, Reduces V (ratio R p i j x) (w i / w j)

open Classical in
def endpoints (R : Reciprocal K (1/5)) (p : Fin 3 ↪ Label) (e : ResidueField V) :=
  (outside p).filter (fun x => Endpoint R p (1 : Fin 3 → ResidueField V) x ∨
    Endpoint R p (mode e) x)

theorem mem_endpoints {x : Label} : x ∈ endpoints R p e ↔ x ∈ outside p ∧
    (Endpoint R p (1 : Fin 3 → ResidueField V) x ∨ Endpoint R p (mode e) x) := by
  classical
  exact mem_filter

def Interior (R : Reciprocal K (1/5)) (p : Fin 3 ↪ Label) (e k : ResidueField V) : Prop :=
  ∀ i j, Reduces V (R.gram (p i) (p j)) (H e k i j)

theorem Interior.tail_moment (m : Interior R p e k) (he : e^2+e+1=0) (hk : 15*k*(1-k)=4)
    {A B : Finset Label} (sub : A ∪ B ⊆ outside p) (dis : Disjoint A B)
    (a : ∀ x ∈ A, Endpoint R p (1 : Fin 3 → ResidueField V) x)
    (b : ∀ x ∈ B, Endpoint R p (mode e) x)
    (i j l h : Fin 3) :
    Reduces V (∑ x ∈ outside p \ (A ∪ B), ratio R p i j x * ratio R p l h x)
      (FourierScalars.c k A.card + FourierScalars.d k B.card *
       (mode e i / mode e j) * (mode e l / mode e h)) := by
  have full := reduce_exterior (H := H e k) m i j l h
  rw [neutral he hk] at full
  let f := fun x => ratio R p i j x * ratio R p l h x
  have ha : Reduces V (∑ x ∈ A, f x) (A.card * 1) := by
    refine reduces_constant (fun x hx => ?_)
    simpa only [Pi.one_apply,div_one,mul_one] using (a x hx i j).mul (a x hx l h)
  have hb := reduces_constant (s := B) (f := f) (fun x hx =>
    (b x hx i j).mul (b x hx l h))
  have red := full.sub (ha.add hb)
  change Reduces V ((∑ x ∈ outside p, f x) - ((∑ x ∈ A, f x) + (∑ x ∈ B, f x))) _ at red
  rw [← sum_union dis,← sum_sdiff_eq_sub sub] at red
  convert red using 1
  unfold FourierScalars.c FourierScalars.d
  ring

private theorem as_ratio {D : Finset Label} {f : D → K} {s : ResidueField V}
    (he : e^2+e+1=0)
    (t : Test (fun x : D => ratio R p 0 1 x) (fun x : D => ratio R p 1 2 x)
      (fun x : D => ratio R p 2 0 x) e f s) :
    ∃ i j, (∀ x : D, f x = ratio R p i j x) ∧ s = mode e i / mode e j := by
  cases t with
  | one =>
    refine ⟨0,0,fun x => ?_, (div_self (mode_ne he 0)).symm⟩
    exact (div_self (R.gram_ne _ _)).symm
  | xval => exact ⟨0,1,fun _ => rfl,(mode01 he).symm⟩
  | yval => exact ⟨1,2,fun _ => rfl,(mode12 he).symm⟩
  | zval => exact ⟨2,0,fun _ => rfl,(mode20 he).symm⟩
  | ix =>
    refine ⟨1,0,fun x => inv_div _ _,?_⟩
    conv_lhs => rw [← mode01 he, inv_div]
  | iy =>
    refine ⟨2,1,fun x => inv_div _ _,?_⟩
    conv_lhs => rw [← mode12 he, inv_div]
  | iz =>
    refine ⟨0,2,fun x => inv_div _ _,?_⟩
    conv_lhs => rw [← mode20 he, inv_div]

theorem Interior.no_eight [CharZero (ResidueField V)] (m : Interior R p e k)
    (he : e^2+e+1=0) (hk : 15*k*(1-k)=4)
    {A B : Finset Label} (sub : A ∪ B ⊆ outside p) (dis : Disjoint A B)
    (ha : A.card+B.card=8)
    (a : ∀ x ∈ A, Endpoint R p (1 : Fin 3 → ResidueField V) x)
    (b : ∀ x ∈ B, Endpoint R p (mode e) x) : False := by
  let D := outside p \ (A ∪ B)
  have hd : Fintype.card D = 5 := by
    rw [Fintype.card_coe,show D = outside p \ (A ∪ B) from rfl,card_sdiff_of_subset sub,
      card_union_of_disjoint dis,ha,outside_card]
  apply no_five hd he hk ha (fun i : D => ratio_product R p i)
  intro f g s t hf hg
  obtain ⟨i,j,hf',rfl⟩ := as_ratio he hf
  obtain ⟨l,h,hg',rfl⟩ := as_ratio he hg
  have z := m.tail_moment he hk sub dis a b i j l h
  rw [← sum_attach] at z
  simp only [hf',hg']
  exact z

/-- Among the thirteen exterior labels at most seven have a whole
profile equal to one of the two supported Fourier modes. -/
theorem Interior.endpoint_bound [CharZero (ResidueField V)] (m : Interior R p e k)
    (he : e^2+e+1=0) (hk : 15*k*(1-k)=4) : (endpoints R p e).card ≤ 7 := by
  classical
  by_contra ht
  obtain ⟨s,hs,n⟩ := exists_subset_card_eq (show 8 ≤ (endpoints R p e).card by omega)
  let A := s.filter (Endpoint R p (1 : Fin 3 → ResidueField V))
  have hv : A ⊆ s := filter_subset _ _
  have union : A ∪ (s \ A) = s := union_sdiff_of_subset hv
  have sub : A ∪ (s \ A) ⊆ outside p := by
    rw [union]
    exact fun _ hh => (mem_endpoints.mp (hs hh)).1
  have hdis : Disjoint A (s \ A) := disjoint_sdiff
  apply m.no_eight he hk sub hdis
  · rw [← card_union_of_disjoint hdis,union,n]
  · exact fun _ h => (mem_filter.mp h).2
  · intro x hx
    obtain ⟨mem,hn⟩ := mem_sdiff.mp hx
    exact (mem_endpoints.mp (hs mem)).2.resolve_left (fun e => hn (mem_filter.mpr ⟨mem,e⟩))

end Sic4.FourierTail
