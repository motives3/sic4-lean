import Sic4.PoleCycles

/-! Maximum cycle means for divisible ordered groups. The group may be
non-Archimedean. We do not pass to real weights or take a supremum. -/
namespace Sic4.PoleCycles
open Finset
variable {ι Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Every variable path score is a finite maximum of affine functions
of the trial mean. The coefficient of the trial mean is minus its length. -/
private def Scores (f : Γ → Γ) : Prop :=
  ∃ S : Finset (Γ × ℕ), (∀ u ∈ S, 0 < u.2) ∧
    ∀ t, (∀ u ∈ S, u.1 - u.2 • t ≤ f t) ∧ ∃ u ∈ S, f t = u.1 - u.2 • t

private theorem score_edge (x : Γ) : Scores (fun t => x - t) := by
  refine ⟨{(x,1)}, ?_, ?_⟩ <;> simp

omit [IsOrderedAddMonoid Γ] in
private theorem score_max {f g : Γ → Γ} (hf : Scores f) (hg : Scores g) :
    Scores (fun t => max (f t) (g t)) := by
  obtain ⟨S,hs,h⟩ := hf
  obtain ⟨T,ht,k⟩ := hg
  refine ⟨S ∪ T,fun u hu => (mem_union.mp hu).elim (hs u) (ht u),fun t => ⟨?_,?_⟩⟩
  · intro u hu
    exact (mem_union.mp hu).elim (fun e => le_max_of_le_left ((h t).1 u e))
      (fun e => le_max_of_le_right ((k t).1 u e))
  · rcases le_total (g t) (f t) with e|e
    · obtain ⟨u,hu,hu'⟩ := (h t).2
      exact ⟨u,mem_union_left _ hu,(max_eq_left e).trans hu'⟩
    · obtain ⟨u,hu,hu'⟩ := (k t).2
      exact ⟨u,mem_union_right _ hu,(max_eq_right e).trans hu'⟩

private theorem score_add {f g : Γ → Γ} (hf : Scores f) (hg : Scores g) :
    Scores (fun t => f t + g t) := by
  obtain ⟨S,hs,h⟩ := hf
  obtain ⟨T,ht,k⟩ := hg
  let m := fun e : (Γ × ℕ) × (Γ × ℕ) => (e.1.1 + e.2.1, e.1.2 + e.2.2)
  refine ⟨(S ×ˢ T).image m,?_,fun t => ⟨?_,?_⟩⟩
  · intro u hu
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hu
    exact add_pos (hs a (mem_product.mp hab).1) (ht b (mem_product.mp hab).2)
  · intro u hu
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hu
    dsimp only [m]
    rw [add_smul, ← sub_add_sub_comm]
    exact add_le_add ((h t).1 a (mem_product.mp hab).1) ((k t).1 b (mem_product.mp hab).2)
  · obtain ⟨u,hu,hu'⟩ := (h t).2
    obtain ⟨v,hv,hv'⟩ := (k t).2
    refine ⟨m (u,v),mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩,?_⟩
    dsimp only [m]
    rw [hu',hv',add_smul,sub_add_sub_comm]

private theorem score_bound (div : ∀ n : ℕ, 0 < n → ∀ x : Γ, ∃ y, n • y = x)
    {f : Γ → Γ} (hf : Scores f) : ∃ r : Γ, ∀ t, f t ≤ 0 ↔ r ≤ t := by
  obtain ⟨S,hs,h⟩ := hf
  have hh (u : S) : ∃ r : Γ, u.val.2 • r = u.val.1 :=
    div _ (hs _ u.property) _
  choose r hr using hh
  obtain ⟨x,hx,_⟩ := (h 0).2
  letI : Nonempty S := ⟨⟨x,hx⟩⟩
  obtain ⟨u,_,hu⟩ := exists_max_image univ r univ_nonempty
  refine ⟨r u,fun t => ⟨fun e => ?_,fun e => ?_⟩⟩
  · rw [← nsmul_le_nsmul_iff_right (hs _ u.property).ne',hr]
    exact sub_nonpos.mp (((h t).1 _ u.property).trans e)
  · obtain ⟨v,hv,he⟩ := (h t).2
    let a : S := ⟨v,hv⟩
    rw [he,sub_nonpos,← show _ = v.1 from hr a]
    exact (nsmul_le_nsmul_iff_right (hs _ hv).ne').mpr ((hu a (mem_univ _)).trans e)

/-- Eliminate intermediate vertices, keeping nonempty walks on the
diagonal. Nonpositive diagonal entries certify the triangle inequalities. -/
private theorem score_closure (v : ι → ι → Γ) (s : Finset ι) :
    ∃ d : ι → ι → Γ → Γ, (∀ i j, Scores (d i j)) ∧
    (∀ i j t, Walk (fun x y => v x y - t) i j (d i j t)) ∧
    (∀ i j t, v i j - t ≤ d i j t) ∧
    ∀ t, (∀ i, d i i t ≤ 0) → ∀ k ∈ s, ∀ i j, d i k t + d k j t ≤ d i j t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun i j t => v i j - t,fun _ _ => score_edge _,
      fun i j _ => .edge i j,fun _ _ _ => le_rfl,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨d,hf,dw,dl,di⟩ := ih
    let e := fun i j t => max (d i j t) (d i a t + d a j t)
    refine ⟨e,fun i j => score_max (hf i j) (score_add (hf i a) (hf a j)),?_,
      fun i j t => (dl i j t).trans (le_max_left _ _),?_⟩
    · intro i j t
      dsimp only [e]
      rcases le_total (d i j t) (d i a t + d a j t) with h|h
      · rw [max_eq_right h]
        exact .join (dw i a t) (dw a j t)
      · rw [max_eq_left h]
        exact dw i j t
    intro t ht k hk i j
    have old := di t (fun i => (le_max_left _ _).trans (ht i))
    have loop (k) : d k a t + d a k t ≤ 0 := (le_max_right _ _).trans (ht k)
    rcases mem_insert.mp hk with rfl | hk
    · have h0 := (le_max_left _ _).trans (ht k)
      dsimp only [e]
      rw [max_eq_left (add_le_of_nonpos_right h0), max_eq_left (add_le_of_nonpos_left h0)]
      exact le_max_right _ _
    dsimp only [e]
    rw [← max_add_add_right, ← max_add_add_left, ← max_add_add_left]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact (old k hk i j).trans (le_max_left _ _)
    · rw [← add_assoc]
      exact (add_le_add_right (old k hk i a) _).trans (le_max_right _ _)
    · rw [add_assoc]
      exact (add_le_add_left (old k hk a j) _).trans (le_max_right _ _)
    · calc
        _ = d i a t + d a j t + (d k a t + d a k t) := by abel
        _ ≤ d i a t + d a j t := add_le_of_nonpos_right (loop k)
        _ ≤ _ := le_max_right _ _

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
private theorem scale_nat {w : ι → ι → Γ} {i j : ι} {x : Γ} (a : Walk w i j x) (n : ℕ) :
    Walk (fun i j => n • w i j) i j (n • x) := by
  induction a with
  | nil => rw [smul_zero]; exact .nil _
  | edge => exact .edge _ _
  | join _ _ hx hy => rw [smul_add]; exact .join hx hy

/-- Attainment of the maximum cycle mean in every divisible ordered abelian group. -/
theorem divisibleMaximum [Fintype ι] [Nonempty ι]
    (div : ∀ n : ℕ, 0 < n → ∀ x : Γ, ∃ y, n • y = x) (v : ι → ι → Γ) :
    ∃ ρ : Γ, Bounded (fun i j => v i j - ρ) ∧
      ∃ i j, Critical (fun i j => v i j - ρ) i j := by
  obtain ⟨d,hf,dw,dl,di⟩ := score_closure v univ
  choose r hr using fun i => score_bound div (hf i i)
  obtain ⟨u,_,hu⟩ := exists_max_image univ r univ_nonempty
  have dt := di (r u) (fun i => (hr i _).mpr (hu i (mem_univ i)))
  have ok : Bounded (fun i j => v i j - r u) := by
    refine bounded_of_potential (p := fun i => d u i (r u)) fun i j => ?_
    exact (add_le_add_left (dl i j _) _).trans (dt i (mem_univ i) u j)
  refine ⟨r u,ok,critical_of_least ok ?_⟩
  intro n hn δ hd
  obtain ⟨y,rfl⟩ := div n hn δ
  have hw := scale_nat (dw u u y) n
  simp only [nsmul_sub] at hw
  have h := hd hw
  rw [← smul_zero (M := ℕ) (A := Γ) n] at h
  exact (nsmul_le_nsmul_iff_right hn.ne').mpr
    ((hr u y).mp ((nsmul_le_nsmul_iff_right hn.ne').mp h))

end Sic4.PoleCycles
