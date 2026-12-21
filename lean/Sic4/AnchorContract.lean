import Sic4.AnchorGraph

/-! Free summation over the label at one vertex. A deleted vertex is
represented by none. Its incidences are written before the edges on the
other vertices. Unrestricted label maps allow repeated endpoints. -/
noncomputable section
namespace Sic4.Anchor.Graph

open Finset
open scoped Classical

variable {V : Type}

/-- Retain all the old edges while adjoining a vertex. -/
def retain (E : Arcs V) : Arcs (Option V) := E.map (Prod.map some some)

def extend (l : V → Label) (x : Label) : Option V → Label
  | none => x
  | some i => l i

def merge (i : V) : Option V → V
  | none => i
  | some j => j

def join (i : V) (E : Arcs (Option V)) : Arcs V :=
  E.map (Prod.map (merge i) (merge i))

/-- Add m pairs of opposite arcs between the distinguished vertex and i. -/
def digons (i : V) (E : Arcs (Option V)) : ℕ → Arcs (Option V)
  | 0 => E
  | m + 1 => (none,some i) :: (some i,none) :: digons i E m

variable (S : SIC)

theorem term_retain (E : Arcs V) (l : V → Label) (x : Label) :
    term S (extend l x) (retain E) = term S l E := term_map S _ _ _

@[simp] theorem length_retain (E : Arcs V) : (retain E).length = E.length :=
  List.length_map _

@[simp] theorem length_join (i : V) (E : Arcs (Option V)) :
    (join i E).length = E.length := List.length_map _

@[simp] theorem length_digons (i : V) (E : Arcs (Option V)) (m : ℕ) :
    (digons i E m).length = E.length + 2 * m := by
  induction m with
  | zero => simp [digons]
  | succ m ih => simp only [digons, List.length_cons, ih]; omega

variable [Fintype V]

theorem hom_option (E : Arcs (Option V)) :
    hom S E = ∑ l : V → Label, ∑ x, term S (extend l x) E := by
  rw [hom, sum_comm (s := (univ : Finset (V → Label))), ← Fintype.sum_prod_type (fun p : Label × (V → Label) => term S (extend p.2 p.1) E)]
  let e : (Option V → Label) ≃ Label × (V → Label) :=
    Equiv.piOptionEquivProd (β := fun _ => Label)
  letI : DecidableEq (Option V) := fun a b => Classical.propDecidable (a=b)
  refine Fintype.sum_equiv e (fun l => term S l E)
    (fun p => term S (extend p.2 p.1) E) fun l => ?_
  have h : extend (e l).2 (e l).1 = l := by
    funext p
    cases p <;> rfl
  exact congrArg (fun y => term S y E) h.symm

theorem hom_isolate (E : Arcs V) : hom S (retain E) = 16 * hom S E := by
  rw [hom_option]
  simp only [term_retain,sum_const,card_univ,nsmul_eq_mul,Label,Fintype.card_fin,
    Nat.cast_ofNat,hom,mul_sum]

theorem hom_one_path (a b : V) (E : Arcs V) :
    hom S ((some a,none) :: (none,some b) :: retain E) =
      4 * hom S ((a,b) :: E) := by
  rw [hom_option,hom,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [term_cons,term_retain,extend,← mul_assoc,← sum_mul,Flow.one_path]

theorem hom_two_paths (a b c d : V) (E : Arcs V) :
    hom S ((some a,none) :: (none,some b) :: (some c,none) :: (none,some d) :: retain E) =
      (4 : ℂ)/5 * (hom S ((a,b)::(c,d)::E) + hom S ((a,d)::(c,b)::E)) := by
  rw [hom_option,hom,hom,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [term_cons,term_retain,extend]
  calc
    _ = (∑ x, (Flow.g S (l a) x * Flow.g S x (l b)) *
        (Flow.g S (l c) x * Flow.g S x (l d))) * term S l E := by
      rw [sum_mul]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by rw [Flow.two_paths]; ring

theorem delta_isolate (E : Arcs V) : delta S (retain E) = 16 * delta S E := by
  simp only [delta,length_retain,hom_isolate,← mul_sub]
  rw [Complex.mul_re]
  norm_num
  ring

theorem delta_one_path (a b : V) (E : Arcs V) :
    delta S ((some a,none) :: (none,some b) :: retain E) =
      (if (E.length + 2) % 2 = 0 then 20 else 4) * delta S ((a,b) :: E) := by
  simp only [delta, List.length_cons, length_retain, hom_one_path, ← mul_sub]
  rw [Complex.mul_re]
  norm_num
  split
  · rw [show (E.length + 1 + 1)/2 = (E.length + 1)/2 + 1 by omega, pow_succ]
    ring
  · rw [show (E.length + 1 + 1)/2 = (E.length + 1)/2 by omega]
    ring

theorem delta_two_paths (a b c d : V) (E : Arcs V) :
    delta S ((some a,none) :: (none,some b) :: (some c,none) :: (none,some d) :: retain E) =
      4 * (delta S ((a,b)::(c,d)::E) + delta S ((a,d)::(c,b)::E)) := by
  simp only [delta,List.length_cons,length_retain,hom_two_paths,← mul_sub]
  rw [show (E.length+1+1+1+1)/2 = (E.length+1+1)/2 + 1 by omega,pow_succ,
    Complex.mul_re]
  norm_num
  ring

omit [Fintype V] in
theorem term_digons (i : V) (E : Arcs (Option V)) (m : ℕ)
    (l : V → Label) (x : Label) :
    (5 : ℂ)^m * term S (extend l x) (digons i E m) =
      term S (extend l x) E +
        if x = l i then (5^m - 1) * term S l (join i E) else 0 := by
  have merged : term S l (join i E) = term S (extend l (l i)) E := by
    rw [join,term_map]
    have h : l ∘ merge i = extend l (l i) := by
      funext a
      cases a <;> rfl
    rw [h]
  rw [merged]
  induction m with
  | zero => simp [digons]
  | succ m ih =>
    rw [digons,term_cons,term_cons]
    by_cases eq : x = l i
    · subst x
      simp only [extend,Flow.diag,one_mul,if_true,pow_succ] at ih ⊢
      linear_combination 5 * ih
    · rw [if_neg eq] at ih ⊢
      have e : Flow.g S x (l i) * Flow.g S (l i) x = 1/5 := by
        rw [Flow.digon,if_neg eq,mul_zero,add_zero]
      change (5 : ℂ)^(m+1) * (Flow.g S x (l i) *
        (Flow.g S (l i) x * term S (extend l x) (digons i E m))) = _
      rw [← mul_assoc (Flow.g S x (l i)),e,pow_succ]
      linear_combination ih

theorem hom_digons (i : V) (E : Arcs (Option V)) (m : ℕ) :
    (5 : ℂ)^m * hom S (digons i E m) =
      hom S E + (5^m - 1) * hom S (join i E) := by
  rw [hom_option,hom_option,hom,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [mul_sum,term_digons,sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]

/-- Removing opposite arcs keeps the unrestricted assignment sum and
adds an identified-vertex term, including all labels equal to i's label. -/
theorem delta_digons (i : V) (E : Arcs (Option V)) (m : ℕ) :
    delta S (digons i E m) =
      delta S E + (5^m - 1) * delta S (join i E) := by
  have e : (5 : ℂ)^m * (hom S (digons i E m) - hom standard (digons i E m)) =
      (hom S E - hom standard E) +
      (5^m - 1) * (hom S (join i E) - hom standard (join i E)) := by
    rw [mul_sub,hom_digons,hom_digons]
    ring
  have u := congrArg Complex.re e
  rw [show (5 : ℂ)^m = ((5^m : ℝ) : ℂ) by push_cast; rfl,
    show (((5^m : ℝ) : ℂ) - 1) = ((5^m - 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.add_re, Complex.mul_re] at u
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at u
  simp only [delta,length_join,length_digons]
  rw [show (E.length + 2 * m)/2 = E.length/2 + m by omega, pow_add, mul_assoc,u]
  ring

end Sic4.Anchor.Graph
