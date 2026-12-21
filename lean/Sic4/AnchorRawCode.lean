import Sic4.AnchorChart
import Sic4.AnchorOriginalBlocks

/-! Evaluation of the twelve charged blocks on the unmodified reference
Gram matrix. Each edge carries its own factor of four. Unused factors
of four are supplied at the end to reach a common denominator. -/
namespace Sic4.Anchor.Wide
open Link.WalshCheck Weight Graph Finset
open scoped Classical

set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private def rawTag (i j : Label) : Fin 11 :=
  Fin.ofNat 11 ((0xa9401992432464310485040a30c8949883219025002a49066190c9120c402941224c320d2640886224c30a80a31123410c24906650540218692204630c890282a48cc43090419924501411a486118884988348cc40814a32082324641a4860054a4184420d263112352820208c8190c921869528011110648ca738d2549c65080001a4e519ca93a4a30040029d23494e31952700020394692a46728ce900001
    >>> (5*(16*i.val+j.val))) % 32)

private def rawCodes (k : Fin 11) : ℕ := ![
  0x4,
  0x1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f11c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c6d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2d3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4c0d2d2d2d2d2d2d2d2d2d2d2d2d2d2d2e74b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4e,
  0x3878787878787878787878787878787a1696969696969696969696969696969aed2d2d2d2d2d2d2d2d2d2d2d2d2d2d323c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ff4b4b4b4b4b4b4b4b4b4b4b4b4b4b4b9ad2d2d2d2d2d2d2d2d2d2d2d2d2d2d419a5a5a5a5a5a5a5a5a5a5a5a5a5a5a7078787878787878787878787878787886,
  0x5e1e1e1e1e1e1e1e1e1e1e1e1e1e1e20e969696969696969696969696969697121e1e1e1e1e1e1e1e1e1e1e1e1e1e1eac3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c9296969696969696969696969696969718f0f0f0f0f0f0f0f0f0f0f0f0f0f0f33a1e1e1e1e1e1e1e1e1e1e1e1e1e1e20f969696969696969696969696969696a7,
  0x6d2d2d2d2d2d2d2d2d2d2d2d2d2d2d309e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2892d2d2d2d2d2d2d2d2d2d2d2d2d2d2e125a5a5a5a5a5a5a5a5a5a5a5a5a5a5afde1e1e1e1e1e1e1e1e1e1e1e1e1e1e28169696969696969696969696969696c212d2d2d2d2d2d2d2d2d2d2d2d2d2d31a61e1e1e1e1e1e1e1e1e1e1e1e1e1e20a,
  0x74b4b4b4b4b4b4b4b4b4b4b4b4b4b4b861e1e1e1e1e1e1e1e1e1e1e1e1e1e1ed03c3c3c3c3c3c3c3c3c3c3c3c3c3c3d2da5a5a5a5a5a5a5a5a5a5a5a5a5a5a654f0f0f0f0f0f0f0f0f0f0f0f0f0f0f1b43c3c3c3c3c3c3c3c3c3c3c3c3c3c3f3478787878787878787878787878787d234b4b4b4b4b4b4b4b4b4b4b4b4b4b4e1,
  0x8b4b4b4b4b4b4b4b4b4b4b4b4b4b4b4f9e1e1e1e1e1e1e1e1e1e1e1e1e1e1e2afc3c3c3c3c3c3c3c3c3c3c3c3c3c3c4d25a5a5a5a5a5a5a5a5a5a5a5a5a5a5b0b0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fcbc3c3c3c3c3c3c3c3c3c3c3c3c3c3c74b87878787878787878787878787878cdcb4b4b4b4b4b4b4b4b4b4b4b4b4b4b78,
  0x92d2d2d2d2d2d2d2d2d2d2d2d2d2d2d761e1e1e1e1e1e1e1e1e1e1e1e1e1e1ef6d2d2d2d2d2d2d2d2d2d2d2d2d2d2d3eda5a5a5a5a5a5a5a5a5a5a5a5a5a5a6621e1e1e1e1e1e1e1e1e1e1e1e1e1e1efe96969696969696969696969696969a5ed2d2d2d2d2d2d2d2d2d2d2d2d2d2d859e1e1e1e1e1e1e1e1e1e1e1e1e1e1e4f,
  0xa1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e7169696969696969696969696969696a6de1e1e1e1e1e1e1e1e1e1e1e1e1e1e353c3c3c3c3c3c3c3c3c3c3c3c3c3c3c4cd69696969696969696969696969696a670f0f0f0f0f0f0f0f0f0f0f0f0f0f1345e1e1e1e1e1e1e1e1e1e1e1e1e1e1e90696969696969696969696969696969b2,
  0xc787878787878787878787878787878de969696969696969696969696969697d12d2d2d2d2d2d2d2d2d2d2d2d2d2d2edc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3d60b4b4b4b4b4b4b4b4b4b4b4b4b4b4b5e52d2d2d2d2d2d2d2d2d2d2d2d2d2d32665a5a5a5a5a5a5a5a5a5a5a5a5a5a62f878787878787878787878787878787d3,
  0x1000000000000000000000000000000080000000000000000000000000000001800000000000000000000000000000020000000000000000000000000000000160000000000000000000000000000001800000000000000000000000000000068000000000000000000000000000000a000000000000000000000000000000055] k

def codeRaw (i j : Label) : ℕ := rawCodes (rawTag i j)

theorem before_checked : ∀ i j, red (before i j) = (codeRaw i j : Z) ∧ wC (before i j) ≤ 128 := by
  decide +kernel

theorem before_code (i j : Label) :
    Code (4 * edge standard i j) (codeRaw i j) 128 :=
  ⟨before i j,exact_edge i j,(before_checked i j).1,(before_checked i j).2⟩

def rawPower (i j : Label) (m : ℤ) : ℕ :=
  (if 0 ≤ m then codeRaw i j else codeRaw j i)^m.natAbs % modulus

def rawSpokes (p : Triple) (s : Spoke) (k : Label) : ℕ :=
  rawPower p.a k s.x * rawPower p.b k s.y * rawPower p.c k s.z % modulus

def rawInside (p : Triple) : Filling → ℕ
  | .empty => 1
  | .single s => Finite.total (rawSpokes p s)
  | .pair s t n => Finite.total fun i => rawSpokes p s i *
      Finite.total (fun j => rawSpokes p t j * (codeRaw i j ^ n % modulus))

def rawBoundary (p : Triple) (x y z : ℤ) : ℕ :=
  rawPower p.a p.b x * rawPower p.a p.c y * rawPower p.b p.c z % modulus

def originalEval (d : Diagram) (y z : ℤ) (p : Triple) : ℕ :=
  rawInside p d.fill * rawBoundary p (towardB d - y) (towardC d - z) d.power *
    4^(11-(original d y z).length) % modulus

variable {V U : Type}

private theorem raw_bundle_code (l : V → Label) (i j : V) (m : ℤ) :
    Code (4^(bundle i j m).length * raw standard l (bundle i j m))
      (rawPower (l i) (l j) m) (128^(bundle i j m).length) := by
  simp only [bundle, raw, List.length_replicate, List.map_replicate, List.prod_replicate,
    rawPower, ← mul_pow]
  split <;> exact ((before_code _ _).pow _).cut

private theorem raw_append_code {l : V → Label} {E F : Arcs V} {a b : ℕ}
    (h : Code (4^E.length * raw standard l E) a (128^E.length))
    (k : Code (4^F.length * raw standard l F) b (128^F.length)) :
    Code (4^(E++F).length * raw standard l (E++F)) (a*b) (128^(E++F).length) := by
  rw [List.length_append,raw_append,pow_add,pow_add,mul_mul_mul_comm]
  exact h.mul k

private theorem raw_star_code (p : Triple) (l : U → Label) (i : U) (s : Spoke) :
    Code (4^(starArcs i s).length * raw standard (assign p l) (starArcs i s))
      (rawSpokes p s (l i)) (128^(starArcs i s).length) := by
  apply Code.cut
  exact raw_append_code (raw_append_code (raw_bundle_code _ _ _ _) (raw_bundle_code _ _ _ _))
    (raw_bundle_code _ _ _ _)

private theorem raw_rim_code (p : Triple) (l : U → Label) (x y z : ℤ) :
    Code (4^(rim U x y z).length * raw standard (assign p l) (rim U x y z))
      (rawBoundary p x y z) (128^(rim U x y z).length) := by
  apply Code.cut
  exact raw_append_code (raw_append_code (raw_bundle_code _ _ _ _) (raw_bundle_code _ _ _ _))
    (raw_bundle_code _ _ _ _)

private theorem pair_terms (p : Triple) (s t : Spoke) (n : ℕ) (l : Bool → Label) :
    Code (4^(body (.pair s t n)).length * raw standard (assign p l) (body (.pair s t n)))
      (rawSpokes p s (l false) * (rawSpokes p t (l true) * (codeRaw (l false) (l true)^n % modulus)))
      (128^(body (.pair s t n)).length) := by
  rw [body, List.append_assoc]
  refine raw_append_code (raw_star_code _ _ _ _) (raw_append_code (raw_star_code _ _ _ _) ?_)
  simp only [raw, List.map_replicate, List.prod_replicate, List.length_replicate, ← mul_pow]
  exact ((before_code (l false) (l true)).pow n).cut

private theorem mul_total (a : ℕ) (g : Label → ℕ) :
    a * Finite.total g = Finite.total (fun i => a * g i) := by
  simp only [Finite.total, mul_add]

private theorem raw_inside_code (p : Triple) (u : Filling) :
    Code (4^(body u).length * ∑ l, raw standard (assign p l) (body u))
      (rawInside p u) (256 * 128^(body u).length) := by
  cases u with
  | empty =>
    change Code (4^([] : Arcs (Fin 3 ⊕ Empty)).length *
      ∑ l : Empty → Label, raw standard (assign p l) []) 1
        (256 * 128^([] : Arcs (Fin 3 ⊕ Empty)).length)
    simp only [raw, List.map_nil, List.prod_nil, List.length_nil, pow_zero,one_mul,mul_one]
    rw [Fintype.sum_unique]
    exact Code.one.weaken (by decide)
  | single s =>
    let e := Equiv.funUnique Unit Label
    let B := body (.single s)
    have summ : (∑ l, raw standard (assign p l) B) =
        ∑ i : Label, raw standard (assign p (e.symm i)) B :=
      Fintype.sum_equiv e _ _ fun l => by rw [e.symm_apply_apply]
    rw [summ, mul_sum,rawInside]
    exact (Code.sum (fun i => raw_star_code p (e.symm i) () s)).weaken
      (mul_le_mul_of_nonneg_right (by decide : (16 : ℤ) ≤ 256) (by positivity))
  | pair s t n =>
    let e := Equiv.boolArrowEquivProd Label
    let B := body (.pair s t n)
    have summ : (∑ l, raw standard (assign p l) B) =
        ∑ i : Label, ∑ j : Label, raw standard (assign p (e.symm (i,j))) B := by
      rw [← Fintype.sum_prod_type
        (fun z : Label × Label => raw standard (assign p (e.symm z)) B)]
      exact Fintype.sum_equiv e _ _ fun l => by rw [e.symm_apply_apply]
    rw [summ, mul_sum,rawInside,show (256:ℤ) = 16*16 by decide, mul_assoc]
    refine Code.sum fun i => ?_
    rw [mul_sum, mul_total]
    exact Code.sum (fun j => pair_terms p s t n (e.symm (i,j)))

private theorem raw_whole_code (d : Diagram) (y z : ℤ) (p : Triple) :
    Code (4^(original d y z).length *
        ∑ l, raw standard (assign p l) (original d y z))
      (rawInside p d.fill * rawBoundary p (towardB d - y) (towardC d - z) d.power)
      (256 * 128^(original d y z).length) := by
  have h := raw_rim_code p (fun _ : Aux d.fill => (0 : Label))
    (towardB d - y) (towardC d - z) d.power
  rw [raw_rim] at h
  simp only [original,List.length_append,raw_append,raw_rim,← sum_mul]
  rw [pow_add,pow_add,mul_mul_mul_comm,← mul_assoc (256:ℤ)]
  exact (raw_inside_code p d.fill).mul h

/-- Each row uses at most eleven edges and at most 16² assignments.
The remaining denominator is cleared with extra factors of four. -/
theorem original_code {n : ℕ} (d : Rows n) (y z : ℤ) (i : Fin n) (j : BasisLabels)
    (h : valid (d i)) (len : (original (d i) y z).length ≤ 11) :
    Code (4^11 * Correction.restored d y z i j)
      (originalEval (d i) y z (orbitReps j)) (2^85) := by
  have proof := ((raw_whole_code (d i) y z (orbitReps j)).mul
    (Code.four.pow (11-(original (d i) y z).length))).cut
  rw [mul_assoc (256:ℤ),← pow_add,Nat.add_sub_of_le len,
    show (256:ℤ) * 128^11 = 2^85 by decide +kernel,
    mul_right_comm, ← pow_add,Nat.add_sub_of_le len] at proof
  rw [Correction.restored_entry _ _ _ _ _ h]
  exact proof

theorem reference_code (b : Fin 12) (i : Fin (Data.size b)) (j : BasisLabels) :
    Code (4^11 * Data.reference b i j)
      (originalEval (Data.block b i) (Data.chargeB b) (Data.chargeC b) (orbitReps j)) (2^85) :=
  original_code _ _ _ _ _ (Data.closed b i) (Data.original_size b i)

end Sic4.Anchor.Wide
