import Sic4.ReplayQueryCache
import Sic4.AnchorDistinct

/-! # Relabeling distinct-anchor graph sums

We permute the ordered sample of three distinct labels and the
unrestricted auxiliary assignment separately. Reversal conjugates the
sum, leaving its real part unchanged.
-/
noncomputable section
namespace Sic4.Anchor.Replay.Queries
open Graph Finset
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private def entry (p : Triple) : Fin 3 → Label := ![p.a,p.b,p.c]

private theorem distinct (p : Triple) : Function.Injective (entry p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact False.elim (p.ab h)
    | exact False.elim (p.ac h)
    | exact False.elim (p.bc h)
    | exact False.elim (p.ab h.symm)
    | exact False.elim (p.ac h.symm)
    | exact False.elim (p.bc h.symm)

private def permute (f : Equiv.Perm (Fin 3)) (p : Triple) : Triple :=
  let inj := (distinct p).comp f.injective
  ⟨entry p (f 0),entry p (f 1),entry p (f 2),inj.ne (by decide),inj.ne (by decide),
    inj.ne (by decide)⟩

private theorem entry_permute (f : Equiv.Perm (Fin 3)) (p : Triple) (i : Fin 3) :
    entry (permute f p) i = entry p (f i) := by fin_cases i <;> rfl

private theorem restore (f : Equiv.Perm (Fin 3)) (p : Triple) :
    permute f.symm (permute f p) = p := by
  have h (i : Fin 3) : entry (permute f.symm (permute f p)) i = entry p i := by
    rw [entry_permute,entry_permute,Equiv.apply_symm_apply]
  exact Triple.ext (h 0) (h 1) (h 2)

private def reorder (f : Equiv.Perm (Fin 3)) : Equiv.Perm Samples :=
  let e : Equiv.Perm Triple :=
    ⟨permute f,permute f.symm,restore f,restore f.symm⟩
  sampleEquiv.trans (e.trans sampleEquiv.symm)

private theorem ordered (f : Equiv.Perm (Fin 3)) (s : Samples) (i : Fin 3) :
    entry (sample (reorder f s)) i = entry (sample s) (f i) := by
  change entry (sampleEquiv (sampleEquiv.symm (permute f (sample s)))) i = _
  rw [Equiv.apply_symm_apply,entry_permute]

variable {U W : Type} [Fintype U] [Fintype W]

private theorem distinct_map (S : SIC) (E : Arcs (Fin 3 ⊕ U))
    (f : Equiv.Perm (Fin 3)) (g : U ≃ W) :
    homDistinct S (E.map (Prod.map (Sum.map f g) (Sum.map f g))) = homDistinct S E := by
  unfold homDistinct
  refine Fintype.sum_equiv (reorder f) _ _ fun s => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr g.symm (Equiv.refl Label)) _ _ fun l => ?_
  rw [term_map]
  apply congrArg (fun a => term S a E)
  funext v
  cases v with
  | inl i => exact (ordered f s i).symm
  | inr i => rfl

private theorem distinct_reverse (S : SIC) (E : Arcs (Fin 3 ⊕ U)) :
    homDistinct S (E.map Prod.swap) = star (homDistinct S E) := by
  simp only [homDistinct, star_sum, term_reverse]

def value (S : SIC) (E : Arcs (Fin 3 ⊕ U)) :=
  (Real.sqrt 5)^(E.length % 2) * deltaDistinct S E

def oriented (r : Bool) (E : Arcs U) := if r then E.map Prod.swap else E

theorem value_oriented (S : SIC) (r : Bool) (E : Arcs (Fin 3 ⊕ U)) :
    value S (oriented r E) = value S E := by
  cases r
  · rfl
  simp only [value,oriented,if_true,List.length_map,deltaDistinct,distinct_reverse,
    Complex.star_def,Complex.sub_re,Complex.conj_re]

theorem value_map (S : SIC) (E : Arcs (Fin 3 ⊕ U))
    (f : Equiv.Perm (Fin 3)) (g : U ≃ W) :
    value S (E.map (Prod.map (Sum.map f g) (Sum.map f g))) = value S E := by
  simp only [value,List.length_map,deltaDistinct,distinct_map]

theorem value_perm (S : SIC) {E F : Arcs (Fin 3 ⊕ U)} (h : E.Perm F) :
    value S E = value S F := by
  have e (T : SIC) : homDistinct T E = homDistinct T F :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => term_perm T _ h
  rw [value,value,deltaDistinct,deltaDistinct,h.length_eq,e,e]

theorem value_eq (S : SIC) (q : Fin 11792) (r : Bool) (E : Arcs (Fin 3 ⊕ U))
    (f : Equiv.Perm (Fin 3)) (g : U ≃ Fin (aux q.val)) (len : E.length ≤ 24)
    (test : marked (label ∘ Sum.map f g) (oriented r E) = cached q.val) :
    value S E = value S (canonical q.val) := by
  rw [← value_oriented S r, ← value_map S _ f g]
  apply value_perm
  have inj := label_inj (canonical_size q)
  have both : Function.Injective (Prod.map (@label (aux q.val)) (@label (aux q.val))) := by
    intro x y he
    exact Prod.ext (inj (congrArg Prod.fst he)) (inj (congrArg Prod.snd he))
  apply (List.map_perm_map_iff both).mp
  apply Slots.perm_of_code
  · cases r <;> simpa [oriented] using len
  · simpa only [List.length_map] using canonical_len q
  rw [List.map_map]
  exact test.trans (cached_ok q).symm

end Sic4.Anchor.Replay.Queries
