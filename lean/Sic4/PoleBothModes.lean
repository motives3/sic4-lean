import Sic4.PoleAdjacent

/-! The two borders of a good triple give the two supported exterior
Fourier modes in a single choice of representatives. -/

namespace Sic4.PoleClass
open IsLocalRing FourierTail FourierKernel Finset

variable {K I J L : Type} [Field K] {V : ValuationSubring K}
    {R : Reciprocal K (1/5)} {δ : K} [Fintype I] [Fintype J] [Fintype L]
    {C : Part R V δ L}

/-- The total number of distinct exterior labels matching either border
of a good critical class is at most seven. -/
theorem Good.neighbor_bound (hc : Good C) (gnd : PoleReduction.Ground V) (nd : δ ≠ 0)
    (a : I ↪ Label) (b : J ↪ Label) (ab : ∀ i j, a i ≠ b j)
    (bc : ∀ j k, b j ≠ C.label k) (ca : ∀ k i, C.label k ≠ a i)
    (outgoing : ∀ i, ∃ v : ResidueField V, v ≠ 0 ∧
      ∀ k, Reduces V (δ * R.gram (C.label k) (a i)) (C.r k * v))
    (incoming : ∀ j, ∃ r : ResidueField V, r ≠ 0 ∧
      ∀ k, Reduces V (δ * R.gram (b j) (C.label k)) (r * C.v k)) :
    Fintype.card I + Fintype.card J ≤ 7 := by
  classical
  let q := (Fintype.equivFinOfCardEq hc.1).symm
  let p := q.toEmbedding.trans C.label
  let w := fun i => C.r (q i) * C.v (q i)
  have nw (i) : w i ≠ 0 := mul_ne_zero (C.rn _) (C.vn _)
  have base : ∃ (e : ResidueField V) (z : Fin 3 → K), (∀ i, z i ≠ 0) ∧
      (∀ i, Reduces V (z i) (C.r (q i))⁻¹) ∧
      (∀ i j : Fin 3, w j / w i = mode e i / mode e j) ∧
      ∀ B : Reciprocal K (1/5), (∀ i j, B.gram (p i) (p j) =
        z i * R.gram (p i) (p j) / z j) → (endpoints B p e).card ≤ 7 := by
    rcases gnd.cases with h|h
    · obtain ⟨e,k,z,he,hk,hz,rz,block⟩ := hc.outgoing q
      -- The difference between rows 2 and 0 fixes the reciprocal mode of w.
      have weight (i j : Fin 3) : w j / w i = mode e i / mode e j := by
        obtain ⟨_,D,red,_,_,border⟩ := hc
        have entry (s t : Fin 3) : D (q s) (q t) = H e k s t * C.r (q s) / C.r (q t) := by
          have h := ((rz s).mul (red (q s) (q t))).div (rz t) (inv_ne_zero (C.rn _))
          rw [← h.unique (block s t), div_inv_eq_mul]
          field_simp [C.rn]
        have eq : (H e k 2 i - H e k 0 i) * w j = (H e k 2 j - H e k 0 j) * w i := by
          have h := border (q 2) (q 0) (q i) (q j)
          rw [entry, entry, entry, entry] at h
          field_simp [C.rn] at h
          dsimp only [w]
          apply mul_left_cancel₀ (mul_ne_zero (C.rn (q 2)) (C.rn (q 0)))
          linear_combination h
        have diff (t : Fin 3) :
            H e k 2 t - H e k 0 t = (1-k) * (e-1) / mode e t := by
          change k + (1-k)*(e / mode e t) - (k + (1-k)*(1 / mode e t)) = _
          ring
        have ne : e ≠ 1 := by intro h; rw [h] at he; norm_num at he
        have nk : 1-k ≠ 0 := by intro h; rw [h] at hk; norm_num at hk
        rw [diff, diff, div_mul_eq_mul_div, div_mul_eq_mul_div] at eq
        have h := (div_eq_div_iff (mode_ne he i) (mode_ne he j)).mp eq
        apply (div_eq_div_iff (nw i) (mode_ne he j)).mpr
        apply mul_left_cancel₀ (mul_ne_zero nk (sub_ne_zero.mpr ne))
        linear_combination h
      refine ⟨e,z,hz,rz,weight,fun B hb => ?_⟩
      have m : Interior B p e k := fun i j => by rw [hb]; exact block i j
      exact m.endpoint_bound he hk
    · obtain ⟨a,z,ha,hz,rz,block⟩ := hc.ternaryOut q
      have mode_one : mode (1 : ResidueField V) = 1 := by
        funext i
        fin_cases i <;> simp [mode]
      refine ⟨1,z,hz,rz,?_,fun B hb => ?_⟩
      · intro i j
        have eq : w j = w i := C.ternaryWeight q j i
        rw [eq,div_self (nw i),mode_one,Pi.one_apply,Pi.one_apply,div_one]
      · have m (i j) : Reduces V (B.gram (p i) (p j)) (Ternary.H a i j) := by
          rw [hb]
          exact block i j
        simpa only [endpoints, mode_one, or_self, Ternary.hits] using Ternary.hit_bound ha m
  obtain ⟨e,z,hz,rz,weight,cap⟩ := base
  -- Leave every representative outside the triple unchanged.
  let g := Function.extend p z (fun _ => 1)
  have onTriple (i) : g (p i) = z i := p.injective.extend_apply _ _ i
  have offTriple {x : Label} (hx : x ∈ outside p) : g x = 1 :=
    Function.extend_apply' _ _ _ (fun ⟨i,hi⟩ => outside_ne hx i hi)
  have ng (x) : g x ≠ 0 := by
    by_cases h : ∃ i, p i = x
    · obtain ⟨i,rfl⟩ := h
      rw [onTriple]
      exact hz i
    · exact (Function.extend_apply' _ _ _ h).trans_ne one_ne_zero
  obtain ⟨B,hB⟩ := regauge R g ng
  have bd := cap B (fun i j => by rw [hB, onTriple, onTriple])
  have out {x : Label} (hn : ∀ t, C.label t ≠ x) : x ∈ outside p := by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro h
    obtain ⟨i,_,hi⟩ := mem_map.mp h
    exact hn (q i) hi
  have left (l : I) : a l ∈ endpoints B p e := by
    have hx := out (fun t => ca t l)
    obtain ⟨v,hv,red⟩ := outgoing l
    have h (i) : Reduces V (δ * B.gram (p i) (a l)) v := by
      rw [hB, offTriple hx, onTriple, div_one, mul_left_comm]
      have r := (rz i).mul (red (q i))
      rw [inv_mul_cancel_left₀ (C.rn _)] at r
      exact r
    refine mem_endpoints.mpr ⟨hx,.inl ?_⟩
    intro i j
    have r := (h i).div (h j) hv
    rw [mul_div_mul_left _ _ nd, div_self hv] at r
    simpa only [Pi.one_apply, div_one, ratio] using r
  have right (l : J) : b l ∈ endpoints B p e := by
    have hx := out (fun t => (bc l t).symm)
    obtain ⟨r,hr,red⟩ := incoming l
    have h (i) : Reduces V (δ * B.gram (b l) (p i)) (r * w i) := by
      rw [hB, offTriple hx, onTriple, one_mul, ← mul_div_assoc]
      have u := (red (q i)).div (rz i) (inv_ne_zero (C.rn _))
      rw [div_inv_eq_mul, mul_assoc, mul_comm (C.v _)] at u
      exact u
    refine mem_endpoints.mpr ⟨hx,.inr ?_⟩
    intro i j
    have rev : ratio B p i j (b l) = B.gram (b l) (p j) / B.gram (b l) (p i) := by
      refine (div_eq_div_iff (B.gram_ne _ _) (B.gram_ne _ _)).mpr ?_
      exact (B.angle _ _ (outside_ne hx i)).trans (B.angle _ _ (outside_ne hx j).symm).symm
    have u := (h j).div (h i) (mul_ne_zero hr (nw i))
    rw [mul_div_mul_left _ _ nd, mul_div_mul_left _ _ hr, weight, ← rev] at u
    exact u
  have dis : Disjoint (univ.map a) (univ.map b) := by
    refine disjoint_left.mpr fun x ha hb => ?_
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    obtain ⟨j,_,hj⟩ := mem_map.mp hb
    exact ab i j hj.symm
  have sub : univ.map a ∪ univ.map b ⊆ endpoints B p e := by
    intro x hx
    rcases mem_union.mp hx with ha|hb
    · obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      exact left i
    · obtain ⟨j,_,rfl⟩ := mem_map.mp hb
      exact right j
  simpa only [card_union_of_disjoint dis, card_map, card_univ] using
    (card_le_card sub).trans bd

end Sic4.PoleClass
