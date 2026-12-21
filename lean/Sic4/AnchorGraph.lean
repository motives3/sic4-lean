import Sic4.FlowLocal
import Sic4.Example
import Mathlib.Data.Complex.BigOperators

/-! Directed multigraph sums on the unit Gram matrix. Vertex assignments
are arbitrary, so they allow all coincidences and isolated vertices. -/
noncomputable section
namespace Sic4.Anchor.Graph

open Finset
open scoped Classical

abbrev Arcs (V : Type) := List (V × V)

variable {V W : Type}

def term (S : SIC) (l : V → Label) (E : Arcs V) : ℂ :=
  (E.map (fun e => Flow.g S (l e.1) (l e.2))).prod

def hom [Fintype V] (S : SIC) (E : Arcs V) : ℂ :=
  ∑ l : V → Label, term S l E

def delta [Fintype V] (S : SIC) (E : Arcs V) : ℝ :=
  (5 : ℝ)^(E.length/2) * (hom S E - hom standard E).re

variable (S : SIC)

@[simp] theorem term_nil (l : V → Label) : term S l [] = 1 := rfl

@[simp] theorem term_cons (l : V → Label) (i j : V) (E : Arcs V) :
    term S l ((i,j)::E) = Flow.g S (l i) (l j) * term S l E := rfl

theorem term_append (l : V → Label) (E F : Arcs V) :
    term S l (E ++ F) = term S l E * term S l F := by
  simp only [term,List.map_append,List.prod_append]

theorem term_map (l : W → Label) (f : V → W) (E : Arcs V) :
    term S l (E.map (Prod.map f f)) = term S (l ∘ f) E := by
  rw [term, List.map_map]
  rfl

theorem term_perm (l : V → Label) {E F : Arcs V} (h : E.Perm F) :
    term S l E = term S l F :=
  (h.map _).prod_eq

theorem term_reverse (l : V → Label) (E : Arcs V) :
    term S l (E.map Prod.swap) = star (term S l E) := by
  induction E with
  | nil => simp
  | cons e E ih =>
    obtain ⟨i,j⟩ := e
    rw [List.map_cons,Prod.swap_prod_mk,term_cons,ih,term_cons,star_mul,Flow.reverse,mul_comm]

variable [Fintype V]

theorem hom_loop (i : V) (E : Arcs V) : hom S ((i,i)::E) = hom S E := by
  simp [hom]

theorem hom_perm {E F : Arcs V} (h : E.Perm F) : hom S E = hom S F :=
  sum_congr rfl fun l _ => term_perm S l h

theorem hom_relabel [Fintype W] (f : V ≃ W) (E : Arcs V) :
    hom S (E.map (Prod.map f f)) = hom S E := by
  refine Fintype.sum_equiv (Equiv.arrowCongr f.symm (Equiv.refl Label)) _ _ fun l => ?_
  exact term_map S l f E

theorem hom_reverse (E : Arcs V) : hom S (E.map Prod.swap) = star (hom S E) := by
  simp only [hom,star_sum,term_reverse]

theorem delta_reverse (E : Arcs V) : delta S (E.map Prod.swap) = delta S E := by
  simp only [delta,List.length_map,hom_reverse,Complex.star_def,Complex.sub_re,
    Complex.conj_re]

theorem delta_perm {E F : Arcs V} (h : E.Perm F) : delta S E = delta S F := by
  rw [delta,delta,h.length_eq,hom_perm S h,hom_perm standard h]

theorem delta_relabel [Fintype W] (f : V ≃ W) (E : Arcs V) :
    delta S (E.map (Prod.map f f)) = delta S E := by
  rw [delta,delta,List.length_map,hom_relabel,hom_relabel]

/-- A deleted loop has weight one before scaling. -/
theorem delta_loop (i : V) (E : Arcs V) :
    delta S ((i,i)::E) = (5 : ℝ)^((E.length+1)/2 - E.length/2) * delta S E := by
  rw [delta,delta,hom_loop,hom_loop,List.length_cons,← mul_assoc,← pow_add,
    Nat.sub_add_cancel (by omega : E.length / 2 ≤ (E.length+1)/2)]

/-- The five transversals in a determinant monomial. -/
def minor (r c : Fin 5 → V) (σ : Equiv.Perm (Fin 5)) : Arcs V :=
  List.ofFn fun i => (r (σ i), c i)

omit [Fintype V] in
theorem term_minor (l : V → Label) (r c : Fin 5 → V) (σ : Equiv.Perm (Fin 5)) :
    term S l (minor r c σ) = ∏ i, Flow.g S (l (r (σ i))) (l (c i)) := by
  simp only [term,minor,List.map_ofFn,List.prod_ofFn,Function.comp_apply]

/-- Every term of the alternating sum shares the factor for E. The
five row labels and five column labels need not be distinct. -/
theorem hom_minor (E : Arcs V) (r c : Fin 5 → V) :
    (∑ σ : Equiv.Perm (Fin 5),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * hom S (E ++ minor r c σ)) = 0 := by
  simp only [hom,term_append,term_minor,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun l _ =>
    Flow.five_minor_weighted S (l ∘ r) (l ∘ c) (term S l E)

theorem delta_minor (E : Arcs V) (r c : Fin 5 → V) :
    (∑ σ : Equiv.Perm (Fin 5),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * delta S (E ++ minor r c σ)) = 0 := by
  let w := (5 : ℝ)^((E.length+5)/2)
  calc
    _ = w * ((∑ σ : Equiv.Perm (Fin 5),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * hom S (E ++ minor r c σ)) -
        (∑ σ : Equiv.Perm (Fin 5),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * hom standard (E ++ minor r c σ))).re := by
      rw [← sum_sub_distrib,Complex.re_sum,mul_sum]
      apply sum_congr rfl
      intro σ _
      simp only [delta,minor,List.length_append,List.length_ofFn,Complex.sub_re,
        Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,w]
      ring
    _ = 0 := by rw [hom_minor,hom_minor,sub_self,Complex.zero_re,mul_zero]

/-- The same terms indexed by a column permutation. -/
def columnMinor (r c : Fin 5 → V) (σ : Equiv.Perm (Fin 5)) : Arcs V :=
  List.ofFn fun i => (r i, c (σ i))

theorem hom_columnMinor (E : Arcs V) (r c : Fin 5 → V) (σ : Equiv.Perm (Fin 5)) :
    hom S (E ++ columnMinor r c σ) = hom S (E ++ minor r c σ⁻¹) := by
  refine sum_congr rfl fun l _ => ?_
  rw [term_append,term_append,term_minor]
  congr 1
  simp only [term,columnMinor,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  rw [Equiv.Perm.inv_apply_self]

theorem delta_minor_columns (E : Arcs V) (r c : Fin 5 → V) :
    (∑ σ : Equiv.Perm (Fin 5),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * delta S (E ++ columnMinor r c σ)) = 0 := by
  refine Eq.trans ?_ (delta_minor S E r c)
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ => ?_
  change _ = ((Equiv.Perm.sign σ⁻¹ : ℤ) : ℝ) * delta S (E ++ minor r c σ⁻¹)
  have size : (columnMinor r c σ).length = (minor r c σ⁻¹).length := by
    simp [columnMinor,minor]
  rw [Equiv.Perm.sign_inv,delta,delta,hom_columnMinor,hom_columnMinor,List.length_append,
    List.length_append,size]

end Sic4.Anchor.Graph
