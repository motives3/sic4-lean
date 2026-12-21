import Sic4.ReplayRootRead
import Sic4.ReplayMinorShape
import Sic4.ReplayMinorLinks
import Sic4.ReplayLinearRows
import Sic4.ReplayPositions
import Mathlib.Data.List.FinRange

/-! A rank-four identity for each retained five by five minor.
Only the column endpoints vary. Their permutation preserves balance,
so checking one ordering suffices for all signs of the expansion. -/
namespace Sic4.Anchor.Replay.Roots
open Slots Graph Elim Records

set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def count (k : ℕ) := (minorShape k >>> 14) % 4 % 3 + 5

instance (k) : NeZero (count k) := ⟨by unfold count; omega⟩

theorem count_le (k : ℕ) : count k ≤ 7 := by unfold count; omega

def seedGraph (k : ℕ) : Graph.Arcs (Fin (count k)) :=
  arcs (count k) (minorShape k >>> 51) ((minorShape k >>> 16) % 32)

def endpoints (k e : ℕ) (j : Fin 5) : Fin (count k) :=
  Fin.ofNat (count k) ((minorShape k >>> (e + 3*j.val)) % 8)

def graphAt (k : ℕ) (p : Fin 120) := seedGraph k ++
  columnMinor (endpoints k 21) (endpoints k 36) (order5 p)

theorem unchanged {V : Type} (E : Arcs V) (x y : Fin 5 → V)
    (h : Balanced (E ++ columnMinor x y 1)) (σ : Equiv.Perm (Fin 5)) :
    Balanced (E ++ columnMinor x y σ) := by
  simp only [Balanced,columnMinor,List.map_append,List.map_ofFn,Function.comp_def,
    Equiv.Perm.one_apply] at h ⊢
  exact h.trans (List.Perm.append_left _ (σ.ofFn_comp_perm y).symm)

def minorPtr (k : ℕ) (p : Fin 120) := minorLink (120*k+p.val)

variable (T : GraphTrace.Tape)

def minorRow (k : ℕ) (p : Fin 120) := (get T (minorPtr k p)).row

def signedTest (k i : ℕ) : Bool :=
  Radix.matchesRow 32
    (Radix.weighted (parity 5) (fun p => Radix.quick 32 (minorRow T k p)))
    (Radix.quick 32 (Linear.start i))

def aligned (k : ℕ) (p : Fin 120) : Prop :=
  (get T (minorPtr k p)).key =
    target (Equiv.refl _) (count_le k) (graphAt k p)

instance (k p) : Decidable (aligned T k p) := by unfold aligned; infer_instance

def verified (k i : ℕ) : Prop :=
  (seedGraph k).length + 5 ≤ 24 ∧
  Balanced (seedGraph k ++ columnMinor (endpoints k 21) (endpoints k 36) 1) ∧
  (∀ p, aligned T k p) ∧ signedTest T k i = true

instance (k i) : Decidable (verified T k i) := by unfold verified; infer_instance

def minor (k i : ℕ) (h : verified T k i) : Slots.Minor (get T) (Linear.start i) where
  base := ⟨count k,seedGraph k⟩
  u := endpoints k 21
  v := endpoints k 36
  length := h.1
  closed p := unchanged _ _ _ h.2.1 (order5 p)
  terms p := ⟨minorPtr k p,_,Equiv.refl _,count_le k,h.2.2.1 p⟩
  check := Radix.minor_sound 32 order5 (minorRow T k) (parity 5)
    (fun p => Radix.quick 32 (minorRow T k p)) order5_sign
    (fun _ => Radix.quick_eq _ _) (Radix.quick_eq 32 (Linear.start i)) h.2.2.2

def startCheck (i : ℕ) : Prop :=
  if position i = 0 then Linear.startCode i = 0 else verified T (position i-1) i

instance (i) : Decidable (startCheck T i) := by unfold startCheck; infer_instance

theorem start_sound (h : GraphTrace.Ready T 1090840) (i : ℕ) (p : startCheck T i) (S : SIC) :
    value (moments T.dict S) (Linear.start i) = 0 := by
  unfold startCheck at p
  split at p
  · rw [Linear.start,p]
    rfl
  · exact (minor T _ i p).vanish (get_good h S)

end Sic4.Anchor.Replay.Roots
