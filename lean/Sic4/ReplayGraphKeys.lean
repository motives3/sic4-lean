import Sic4.ReplayGraphTables

/-! Arithmetic key lookup with a verified permutation cache. -/
namespace Sic4.Anchor.Replay.GraphTrace
open Elim Slots

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option Elab.async false

/-- An arc occupying a six-bit lane. Both endpoints agree with
Elim.arcs, including their reduction modulo seven. -/
def vertex (w : ℕ) := w % 8 % 7

def plain : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, w => marksOf (vertex w) (vertex (w >>> 3)) + plain k (w >>> 6)

def mapped (z : ℕ) (r : Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, w =>
    let i := takePosition z (vertex w)
    let j := takePosition z (vertex (w >>> 3))
    (if r then marksOf j i else marksOf i j) + mapped z r k (w >>> 6)

theorem plain_eq (k w : ℕ) : plain k w = scan (Equiv.refl _) false k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [plain,scan,ih]
    rfl

theorem vertex_eq (f : Equiv.Perm V) (w : ℕ) :
    takePosition (positions f) (vertex w) = (f (Fin.ofNat 7 (w % 8))).val :=
  take_positions f (Fin.ofNat 7 (w % 8))

theorem mapped_eq (f : Equiv.Perm V) (r : Bool) (k w : ℕ) :
    mapped (positions f) r k w = scan f r k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [mapped,scan,ih]
    simp only [vertex_eq]

def fastKey (ptr w : ℕ) : Key :=
  let k := lengthOf w
  let c := if ptr >>> 21 = 0 then plain k w
    else mapped (inverse (ordinal ptr % 5040)) (reversed ptr) k w
  ⟨c,k,holes w⟩

theorem fastKey_eq (ptr w : ℕ) :
    fastKey ptr w = key (restore ptr (edges w)) (holes w) := by
  rw [← restoreKey_eq]
  unfold restoreKey fastKey
  split
  · simp only [rawKey,plain_eq]
  · simp only [inverse_eq,mapped_eq]

def fastOut (T : Tape) (ptr : ℕ) : Slots.Record :=
  let v := T.nodes (address ptr)
  ⟨fastKey ptr v,row T v⟩

theorem fastOut_eq (T : Tape) (ptr : ℕ) : fastOut T ptr = output T ptr := by
  simp only [fastOut,output,fastKey_eq]

def directEntry (T : Tape) (w : ℕ) : Slots.Record :=
  ⟨⟨plain (lengthOf w) w,lengthOf w,holes w⟩,row T w⟩

theorem directEntry_eq (T : Tape) (w : ℕ) : directEntry T w = entry T w := by
  simp only [directEntry,entry,plain_eq,← rawKey_eq,rawKey]

def cachedRead (T : Tape) (i w ptr : ℕ) : Slots.Record :=
  if opcode w = 5 then seed T ptr (arg w 0).val
  else if 0 < address ptr ∧ address ptr < i then fastOut T ptr else empty

theorem cachedRead_eq (T : Tape) (i w : ℕ) : cachedRead T i w = read T i w := by
  funext ptr
  simp only [cachedRead,read,fastOut_eq]

def cachedCheck (T : Tape) (i : ℕ) : Bool :=
  let w := T.nodes i
  legal i w && verify 32 (directEntry T w) (cachedRead T i w) (action w)

theorem cachedCheck_eq (T : Tape) : cachedCheck T = check T := by
  funext i
  simp only [cachedCheck,check,directEntry_eq,cachedRead_eq]

def cachedBatch (T : Tape) (first : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => cachedBatch T first m && cachedCheck T (first+m+1)

theorem verified_cached {T : Tape} {first count : ℕ} (h : cachedBatch T first count = true) :
    Range T first count := by
  apply verified
  suffices cachedBatch T first count = batch T first count by exact this.symm.trans h
  clear h
  induction count with
  | zero => rfl
  | succ k ih => rw [cachedBatch,ih,cachedCheck_eq,batch]

end Sic4.Anchor.Replay.GraphTrace
