import Sic4.ReplayQueryData
import Sic4.AnchorErrorsSlots

/-! # Verification of the adjacency code of every query

An arc carries the two endpoint marks and its directed-pair mark.
The order of the circuits therefore does not enter the certificate.
-/
namespace Sic4.Anchor.Replay.Queries
open Graph

set_option Elab.async false
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192

def label {n : ℕ} : Vert n → Fin 7
  | .inl i => ⟨i.val,by omega⟩
  | .inr i => Fin.ofNat 7 (3+i.val)

theorem label_inj {n : ℕ} (h : 3+n ≤ 7) : Function.Injective (@label n) := by
  have v (i : Fin n) : (label (.inr i)).val = 3+i.val :=
    Nat.mod_eq_of_lt (by omega)
  rintro (a|a) (b|b) e <;> replace e := congrArg Fin.val e
  · exact congrArg Sum.inl (Fin.ext e)
  · rw [v] at e
    change a.val = _ at e
    omega
  · rw [v] at e
    change _ = b.val at e
    omega
  · rw [v,v] at e
    exact congrArg Sum.inr (Fin.ext (by omega))

def marked {V : Type} (f : V → Fin 7) (E : Arcs V) :=
  Slots.code (E.map (Prod.map f f))

private def walkCode (n : ℕ) (u : Fin 7) : Fin 7 → ℕ → ℕ → ℕ
  | v, 0, _ => Slots.arc (v,u)
  | v, k+1, z =>
    Slots.arc (v,label (vertex n z)) + walkCode n u (label (vertex n z)) k (z >>> 3)

private def circuitCode (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, z => walkCode n (label (vertex n z)) (label (vertex n z)) k (z >>> 3)

private theorem walkCode_ok (n : ℕ) (u v : Vert n) (k z : ℕ) :
    marked label (close n u v k z) = walkCode n (label u) (label v) k z := by
  unfold marked
  induction k generalizing v z with
  | zero => simp [close,walkCode]
  | succ k ih =>
    rw [close, List.map_cons, Slots.code_cons, ih, walkCode]
    rfl

private theorem circuitCode_ok (n k z : ℕ) :
    marked label (circuit n k z) = circuitCode n k z := by
  cases k with
  | zero => rfl
  | succ k => rw [circuit,walkCode_ok,circuitCode]

private def checkWord (q : ℕ) : Bool :=
  let m := degree q - circuit₂ q
  circuitCode (aux q) m (word q >>> 13) +
    circuitCode (aux q) (circuit₂ q) (word q >>> (13 + 3*m)) == cached q

private def sectionOK (j : ℕ) : Prop :=
  ∀ i : Fin 128, checkWord (128*j+i.val) = true

private instance (j) : Decidable (sectionOK j) := by unfold sectionOK; infer_instance

private theorem cert0 : sectionOK 0 := by decide +kernel
private theorem cert1 : sectionOK 1 := by decide +kernel
private theorem cert2 : sectionOK 2 := by decide +kernel
private theorem cert3 : sectionOK 3 := by decide +kernel
private theorem cert4 : sectionOK 4 := by decide +kernel
private theorem cert5 : sectionOK 5 := by decide +kernel
private theorem cert6 : sectionOK 6 := by decide +kernel
private theorem cert7 : sectionOK 7 := by decide +kernel
private theorem cert8 : sectionOK 8 := by decide +kernel
private theorem cert9 : sectionOK 9 := by decide +kernel
private theorem cert10 : sectionOK 10 := by decide +kernel
private theorem cert11 : sectionOK 11 := by decide +kernel
private theorem cert12 : sectionOK 12 := by decide +kernel
private theorem cert13 : sectionOK 13 := by decide +kernel
private theorem cert14 : sectionOK 14 := by decide +kernel
private theorem cert15 : sectionOK 15 := by decide +kernel
private theorem cert16 : sectionOK 16 := by decide +kernel
private theorem cert17 : sectionOK 17 := by decide +kernel
private theorem cert18 : sectionOK 18 := by decide +kernel
private theorem cert19 : sectionOK 19 := by decide +kernel
private theorem cert20 : sectionOK 20 := by decide +kernel
private theorem cert21 : sectionOK 21 := by decide +kernel
private theorem cert22 : sectionOK 22 := by decide +kernel
private theorem cert23 : sectionOK 23 := by decide +kernel
private theorem cert24 : sectionOK 24 := by decide +kernel
private theorem cert25 : sectionOK 25 := by decide +kernel
private theorem cert26 : sectionOK 26 := by decide +kernel
private theorem cert27 : sectionOK 27 := by decide +kernel
private theorem cert28 : sectionOK 28 := by decide +kernel
private theorem cert29 : sectionOK 29 := by decide +kernel
private theorem cert30 : sectionOK 30 := by decide +kernel
private theorem cert31 : sectionOK 31 := by decide +kernel
private theorem cert32 : sectionOK 32 := by decide +kernel
private theorem cert33 : sectionOK 33 := by decide +kernel
private theorem cert34 : sectionOK 34 := by decide +kernel
private theorem cert35 : sectionOK 35 := by decide +kernel
private theorem cert36 : sectionOK 36 := by decide +kernel
private theorem cert37 : sectionOK 37 := by decide +kernel
private theorem cert38 : sectionOK 38 := by decide +kernel
private theorem cert39 : sectionOK 39 := by decide +kernel
private theorem cert40 : sectionOK 40 := by decide +kernel
private theorem cert41 : sectionOK 41 := by decide +kernel
private theorem cert42 : sectionOK 42 := by decide +kernel
private theorem cert43 : sectionOK 43 := by decide +kernel
private theorem cert44 : sectionOK 44 := by decide +kernel
private theorem cert45 : sectionOK 45 := by decide +kernel
private theorem cert46 : sectionOK 46 := by decide +kernel
private theorem cert47 : sectionOK 47 := by decide +kernel
private theorem cert48 : sectionOK 48 := by decide +kernel
private theorem cert49 : sectionOK 49 := by decide +kernel
private theorem cert50 : sectionOK 50 := by decide +kernel
private theorem cert51 : sectionOK 51 := by decide +kernel
private theorem cert52 : sectionOK 52 := by decide +kernel
private theorem cert53 : sectionOK 53 := by decide +kernel
private theorem cert54 : sectionOK 54 := by decide +kernel
private theorem cert55 : sectionOK 55 := by decide +kernel
private theorem cert56 : sectionOK 56 := by decide +kernel
private theorem cert57 : sectionOK 57 := by decide +kernel
private theorem cert58 : sectionOK 58 := by decide +kernel
private theorem cert59 : sectionOK 59 := by decide +kernel
private theorem cert60 : sectionOK 60 := by decide +kernel
private theorem cert61 : sectionOK 61 := by decide +kernel
private theorem cert62 : sectionOK 62 := by decide +kernel
private theorem cert63 : sectionOK 63 := by decide +kernel
private theorem cert64 : sectionOK 64 := by decide +kernel
private theorem cert65 : sectionOK 65 := by decide +kernel
private theorem cert66 : sectionOK 66 := by decide +kernel
private theorem cert67 : sectionOK 67 := by decide +kernel
private theorem cert68 : sectionOK 68 := by decide +kernel
private theorem cert69 : sectionOK 69 := by decide +kernel
private theorem cert70 : sectionOK 70 := by decide +kernel
private theorem cert71 : sectionOK 71 := by decide +kernel
private theorem cert72 : sectionOK 72 := by decide +kernel
private theorem cert73 : sectionOK 73 := by decide +kernel
private theorem cert74 : sectionOK 74 := by decide +kernel
private theorem cert75 : sectionOK 75 := by decide +kernel
private theorem cert76 : sectionOK 76 := by decide +kernel
private theorem cert77 : sectionOK 77 := by decide +kernel
private theorem cert78 : sectionOK 78 := by decide +kernel
private theorem cert79 : sectionOK 79 := by decide +kernel
private theorem cert80 : sectionOK 80 := by decide +kernel
private theorem cert81 : sectionOK 81 := by decide +kernel
private theorem cert82 : sectionOK 82 := by decide +kernel
private theorem cert83 : sectionOK 83 := by decide +kernel
private theorem cert84 : sectionOK 84 := by decide +kernel
private theorem cert85 : sectionOK 85 := by decide +kernel
private theorem cert86 : sectionOK 86 := by decide +kernel
private theorem cert87 : sectionOK 87 := by decide +kernel
private theorem cert88 : sectionOK 88 := by decide +kernel
private theorem cert89 : sectionOK 89 := by decide +kernel
private theorem cert90 : sectionOK 90 := by decide +kernel
private theorem cert91 : sectionOK 91 := by decide +kernel
private theorem cert92 : sectionOK 92 := by decide +kernel

private theorem good (q : Fin 11792) : checkWord q.val = true := by
  have all : ∀ j : Fin 93, sectionOK j.val := by
    intro j
    fin_cases j
    · exact cert0
    · exact cert1
    · exact cert2
    · exact cert3
    · exact cert4
    · exact cert5
    · exact cert6
    · exact cert7
    · exact cert8
    · exact cert9
    · exact cert10
    · exact cert11
    · exact cert12
    · exact cert13
    · exact cert14
    · exact cert15
    · exact cert16
    · exact cert17
    · exact cert18
    · exact cert19
    · exact cert20
    · exact cert21
    · exact cert22
    · exact cert23
    · exact cert24
    · exact cert25
    · exact cert26
    · exact cert27
    · exact cert28
    · exact cert29
    · exact cert30
    · exact cert31
    · exact cert32
    · exact cert33
    · exact cert34
    · exact cert35
    · exact cert36
    · exact cert37
    · exact cert38
    · exact cert39
    · exact cert40
    · exact cert41
    · exact cert42
    · exact cert43
    · exact cert44
    · exact cert45
    · exact cert46
    · exact cert47
    · exact cert48
    · exact cert49
    · exact cert50
    · exact cert51
    · exact cert52
    · exact cert53
    · exact cert54
    · exact cert55
    · exact cert56
    · exact cert57
    · exact cert58
    · exact cert59
    · exact cert60
    · exact cert61
    · exact cert62
    · exact cert63
    · exact cert64
    · exact cert65
    · exact cert66
    · exact cert67
    · exact cert68
    · exact cert69
    · exact cert70
    · exact cert71
    · exact cert72
    · exact cert73
    · exact cert74
    · exact cert75
    · exact cert76
    · exact cert77
    · exact cert78
    · exact cert79
    · exact cert80
    · exact cert81
    · exact cert82
    · exact cert83
    · exact cert84
    · exact cert85
    · exact cert86
    · exact cert87
    · exact cert88
    · exact cert89
    · exact cert90
    · exact cert91
    · exact cert92
  have h := all ⟨q.val / 128,by omega⟩ ⟨q.val % 128,by omega⟩
  simpa only [Nat.div_add_mod] using h

theorem cached_ok (q : Fin 11792) : marked label (canonical q.val) = cached q.val := by
  have e := good q
  simp only [checkWord, beq_iff_eq] at e
  simp only [canonical, marked, List.map_append, Slots.code_append]
  simpa only [← circuitCode_ok, marked] using e

end Sic4.Anchor.Replay.Queries
