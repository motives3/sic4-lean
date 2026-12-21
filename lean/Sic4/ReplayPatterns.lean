import Sic4.ReplayTipTable
import Sic4.ReplayGraphFixed

/-! A minor is determined by a fixed monomial and one of the eighteen
endpoint patterns. Adding keys is exact under concatenation, including
when two edges coincide or one is a loop. -/
namespace Sic4.Anchor.Replay.Patterns
open Records Slots Elim Graph
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 800

def idx (k : ℕ) : Fin 18 := ⟨typeOf k,Nat.mod_lt _ (by decide)⟩

def base (k : ℕ) : Arcs (Fin (dim (idx k))) :=
  arcs _ (minorShape k >>> 51) ((minorShape k >>> 16) % 32)

def want (k : ℕ) (p : Fin 120) : Key :=
  ⟨code (pad (limit _) (base k)) + cache (idx k) p, (base k).length+5,7-dim (idx k)⟩

theorem want_eq (k : ℕ) (p : Fin 120) : want k p =
    target (Equiv.refl _) (limit (idx k)) (base k ++ tip (idx k) p) := by
  have eq := cache_ok (idx k) p
  simp only [want,eq,direct,target,key,pad,List.map_append,List.length_append,
    List.length_map,code_append]
  simp [tip,columnMinor]

def links (k : ℕ) (out : ℕ → Slots.Record) : Prop :=
  ∀ p : Fin 120, (out (Roots.minorPtr k p)).key = want k p

instance (k out) : Decidable (links k out) := by unfold links; infer_instance

def valid (k i : ℕ) (out : ℕ → Slots.Record) : Prop :=
  (base k).length + 5 ≤ 24 ∧
  Balanced (base k ++ columnMinor (ends (idx k) 2) (ends (idx k) 17) 1) ∧
  links k out ∧ Roots.signedTest GraphTrace.fixed k i = true

instance (k i out) : Decidable (valid k i out) := by unfold valid; infer_instance

def minor (k i : ℕ) (h : valid k i (Roots.get GraphTrace.fixed)) :
    Slots.Minor (Roots.get GraphTrace.fixed) (Linear.start i) where
  base := ⟨dim (idx k),base k⟩
  u := ends (idx k) 2
  v := ends (idx k) 17
  length := h.1
  closed p := Roots.unchanged _ _ _ h.2.1 (order5 p)
  terms p := ⟨Roots.minorPtr k p,_,Equiv.refl _,limit (idx k),(h.2.2.1 p).trans (want_eq k p)⟩
  check := Radix.minor_sound 32 order5 (Roots.minorRow GraphTrace.fixed k) (parity 5)
    (fun p => Radix.quick 32 (Roots.minorRow GraphTrace.fixed k p)) order5_sign
    (fun _ => Radix.quick_eq _ _) (Radix.quick_eq 32 (Linear.start i)) h.2.2.2

def test (out : ℕ → Slots.Record) (i : ℕ) : Prop :=
  if position i = 0 then Linear.startCode i = 0 else valid (position i-1) i out

instance (out i) : Decidable (test out i) := by unfold test; infer_instance

theorem sound (h : GraphTrace.Ready GraphTrace.fixed 1090840) (i : ℕ)
    (p : test (Roots.get GraphTrace.fixed) i) (S : SIC) :
    value (moments GraphTrace.fixed.dict S) (Linear.start i) = 0 := by
  unfold test at p
  split at p
  · rw [Linear.start,p]
    rfl
  · exact (minor _ i p).vanish (Roots.get_good h S)

end Sic4.Anchor.Replay.Patterns
