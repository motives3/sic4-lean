import Sic4.SignSingle
import Sic4.Marked

/-! Equality in the energy estimate forces orthogonality outside the
common two-dimensional space. The marked moments then force a label
of flip degree less than five. -/

noncomputable section
namespace Sic4.SIC.SignPair
open Matrix Finset
open scoped Classical Matrix ComplexOrder

private abbrev M16 := Matrix Label Label ℂ

private theorem tight (G : M16) (rank : G.rank ≤ 4) (diag : ∀ i, G i i = 1)
    (pair : ∀ i j, i ≠ j → G i j * G j i = 1/5) : G * G = (4 : ℂ) • G := by
  obtain ⟨R,e⟩ := Reciprocal.of_gram_rank_le G rank diag pair (by norm_num)
  rw [← e]
  ext i j
  exact R.gram_square R.forced_angle i j

/-- Four times the projection onto the span of the two common columns. -/
private def block (G : M16) (a b : Label) : M16 :=
  .of fun i j => G i a * (5/4 * (G a j - G a b * G b j)) +
    G i b * (5/4 * (G b j - G b a * G a j))

private theorem block_mul (G L : M16) (a b : Label)
    (ha : ∀ i, (L * G) i a = 4 * G i a) (hb : ∀ i, (L * G) i b = 4 * G i b) :
    L * block G a b = (4 : ℂ) • block G a b := by
  ext i j
  specialize ha i
  specialize hb i
  rw [Matrix.mul_apply] at ha hb
  simp only [Matrix.mul_apply, block, of_apply, Matrix.smul_apply, smul_eq_mul, mul_add,
    ← mul_assoc, sum_add_distrib, ← sum_mul]
  rw [ha,hb]

private theorem left_block (G L : M16) (a b : Label) (sq : L * L = (4 : ℂ) • L)
    (cols : ∀ i, G i a = L i a ∧ G i b = L i b) :
    L * block G a b = (4 : ℂ) • block G a b := by
  apply block_mul
  · intro i
    simp only [Matrix.mul_apply,fun k => (cols k).1]
    exact congrFun (congrFun sq i) a
  · intro i
    simp only [Matrix.mul_apply,fun k => (cols k).2]
    exact congrFun (congrFun sq i) b

private theorem block_square (G : M16) (a b : Label) (sq : G * G = (4 : ℂ) • G)
    (ga : G a a = 1) (gb : G b b = 1) (ab : G a b * G b a = 1/5) :
    block G a b * block G a b = (4 : ℂ) • block G a b := by
  have ba : G b a * G a b = 1/5 := by rw [mul_comm,ab]
  have col (i) : block G a b i a = G i a ∧ block G a b i b = G i b := by
    simp only [block,of_apply,ga,gb,ab,ba]
    constructor <;> ring
  have herm : block G a b * G = (4 : ℂ) • block G a b := by
    ext i j
    have row (l) : ∑ k, G l k * G k j = 4 * G l j := congrFun (congrFun sq l) j
    change (∑ k, block G a b i k * G k j) = 4 * block G a b i j
    calc
      _ = G i a * (5/4 * ((∑ k, G a k * G k j) - G a b * ∑ k, G b k * G k j)) +
          G i b * (5/4 * ((∑ k, G b k * G k j) - G b a * ∑ k, G a k * G k j)) := by
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro k _
        simp only [block,of_apply]
        ring
      _ = _ := by simp only [row,block,of_apply]; ring
  apply block_mul <;> intro i <;> rw [herm,smul_apply,smul_eq_mul]
  · rw [(col i).1]
  · rw [(col i).2]

private theorem block_trace (G : M16) (a b : Label) (sq : G * G = (4 : ℂ) • G)
    (ga : G a a = 1) (gb : G b b = 1) (ab : G a b * G b a = 1/5) :
    (block G a b).trace = 8 := by
  calc
    _ = 5/4 * ((G*G) a a + (G*G) b b - G a b * (G*G) b a - G b a * (G*G) a b) := by
      simp only [Matrix.trace,diag_apply,Matrix.mul_apply,mul_sum,← sum_add_distrib,
        ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      simp only [block,of_apply]
      ring
    _ = _ := by
      simp only [sq,smul_apply,smul_eq_mul,ga,gb]
      linear_combination -10 * ab

private theorem block_hermitian (G : M16) (a b : Label) (hg : Gᴴ = G) :
    (block G a b)ᴴ = block G a b := by
  have adj (i j) : star (G j i) = G i j := congrFun (congrFun hg i) j
  ext i j
  simp only [conjTranspose_apply,block,of_apply,star_add,star_sub,StarMul.star_mul,
    star_div₀,star_ofNat,adj]
  ring

private theorem residual (G B : M16) (hg : Gᴴ = G) (hb : Bᴴ = B)
    (gg : G * G = (4 : ℂ) • G) (bb : B * B = (4 : ℂ) • B)
    (gb : G * B = (4 : ℂ) • B) :
    (G - B)ᴴ = G - B ∧ (G - B) * (G - B) = (4 : ℂ) • (G - B) ∧
      B * G = (4 : ℂ) • B := by
  have bg := congrArg Matrix.conjTranspose gb
  rw [conjTranspose_mul,conjTranspose_ofNat_smul,hg,hb] at bg
  exact ⟨by rw [conjTranspose_sub,hg,hb], by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,gg,gb,bg,bb,sub_self,sub_zero,smul_sub],bg⟩

private theorem trace_zero (X : M16) (h : (Xᴴ * X).trace = 0) : X = 0 := by
  have real : (Xᴴ * X).trace.re = ∑ i, ∑ j, Complex.normSq (X j i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.coe_reAddGroupHom, map_sum]
    simp only [Complex.coe_reAddGroupHom, Complex.ofReal_re]
  rw [h,Complex.zero_re] at real
  have nz (i) : 0 ≤ ∑ j, Complex.normSq (X j i) :=
    sum_nonneg fun _ _ => Complex.normSq_nonneg _
  ext i j
  apply Complex.normSq_eq_zero.mp
  have ej := (sum_eq_zero_iff_of_nonneg (fun i _ => nz i)).mp real.symm j (mem_univ _)
  exact (sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (X i j))).mp ej i (mem_univ _)

private theorem perpendicular (X Y : M16) (hx : Xᴴ = X) (hy : Yᴴ = Y)
    (xx : X * X = (4 : ℂ) • X) (yy : Y * Y = (4 : ℂ) • Y)
    (tr : (X * Y).trace = 0) : X * Y = 0 := by
  apply trace_zero
  rw [conjTranspose_mul,hx,hy,Matrix.mul_assoc,← Matrix.mul_assoc X X Y,xx,
    Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_mul_comm Y,
    Matrix.mul_assoc,yy,Matrix.mul_smul,trace_smul,tr,smul_zero,smul_zero]

variable {S : SIC} {T : Matrix Label Label ℂ} {a b : Label} (h : SignPair S T a b)

include h in
private theorem target_hermitian (hg : S.signGramᴴ = S.signGram) : Tᴴ = T := by
  ext i j
  rw [conjTranspose_apply]
  have adj : star (S.signGram j i) = S.signGram i j := congrFun (congrFun hg i) j
  rcases h.sg i j with e | e
  · rw [h.reverse e,adj,e]
  · rcases h.sg j i with f | f
    · rw [f,adj,h.reverse f]
    · rw [f,star_neg,adj,e]

include h in
private theorem cross_diag (i : Label) :
    (S.signGram * T) i i = 4 - 2/5 * ((univ.filter fun j => S.signGram j i ≠ T j i).card : ℂ) := by
  have sq := tight S.signGram S.signGram_rank S.unit S.signGram_pair
  have hh : (S.signGram * S.signGram) i i = 4 := by
    rw [sq,smul_apply,smul_eq_mul,show S.signGram i i = 1 from S.unit i,mul_one]
  have term (j : Label) : S.signGram i j * T j i =
      S.signGram i j * S.signGram j i - (if S.signGram j i ≠ T j i then 2/5 else 0) := by
    split
    · rename_i e
      have ij : i ≠ j := by rintro rfl; exact e (h.diagonal i).symm
      rw [(h.sg j i).resolve_left (Ne.symm e),mul_neg,S.signGram_pair i j ij]
      norm_num
    · rename_i e
      rw [not_ne_iff.mp e,sub_zero]
  rw [← hh]
  simp only [Matrix.mul_apply,term,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  rw [mul_comm (2/5 : ℂ)]

include h in
private theorem saturated
    (eq : (∑ i, (univ.filter fun j => S.signGram j i ≠ T j i).card) = 80) :
    S.signGram * T = (4 : ℂ) • block S.signGram a b := by
  let G := S.signGram
  let B := block G a b
  have hg : Gᴴ = G := by
    ext i j
    change star (overlap (S.v j) (S.v i)) = overlap (S.v i) (S.v j)
    rw [overlap,overlap,← Matrix.star_dotProduct]
  have gg := tight G S.signGram_rank S.unit S.signGram_pair
  have tt := tight T h.rank h.diag h.pair
  have bb := block_square G a b gg (S.unit a) (S.unit b) (S.signGram_pair a b h.ne)
  have hb := block_hermitian G a b hg
  have gb := left_block G G a b gg (fun _ => ⟨rfl,rfl⟩)
  have tb := left_block G T a b tt h.cols
  obtain ⟨hx,xx,_⟩ := residual G B hg hb gg bb gb
  obtain ⟨hy,yy,bt⟩ := residual T B (h.target_hermitian hg) hb tt bb tb
  have tr : (G*T).trace = 32 := by
    simp only [G,Matrix.trace,diag_apply,h.cross_diag,sum_sub_distrib,
      ← mul_sum,← Nat.cast_sum,eq,sum_const,card_univ,Label,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have tB := block_trace G a b gg (S.unit a) (S.unit b) (S.signGram_pair a b h.ne)
  have prod : (G-B)*(T-B) = G*T - (4 : ℂ) • B := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,gb,bt,bb,sub_self,sub_zero]
  have e : ((G-B)*(T-B)).trace = 0 := by
    rw [prod,trace_sub,tr,trace_smul,smul_eq_mul,tB]
    norm_num
  exact sub_eq_zero.mp (prod.symm.trans (perpendicular _ _ hx hy xx yy e))

private theorem block_diag (i : Label) (ia : i ≠ a) (ib : i ≠ b) :
    4 * block S.signGram a b i i =
      2 - 5 * (S.triple a b i + star (S.triple a b i)) := by
  have tr : S.triple a b i = S.signGram a b * S.signGram b i * S.signGram i a := rfl
  have adj (x y) : star (S.signGram x y) = S.signGram y x := by
    change star (overlap (S.v x) (S.v y)) = overlap (S.v y) (S.v x)
    rw [overlap,overlap,← Matrix.star_dotProduct]
  simp only [block,of_apply,tr,StarMul.star_mul,adj]
  linear_combination 5 * S.signGram_pair i a ia + 5 * S.signGram_pair i b ib

private theorem real_part_bound (z : ℂ) (unit : Complex.normSq z = 1) (pos : 0 ≤ z.re) :
    z.re ^ 2 ≤ z.re := by
  rw [Complex.normSq_apply] at unit
  have le : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  exact sq_le pos le

private theorem nonnegative_phase (i : Label) (pos : 0 ≤ (S.triple a b i).re) :
    0 ≤ (S.markedPhase a b i).re := by
  have e : (S.markedPhase a b i).re = 5 * Real.sqrt 5 * (S.triple a b i).re := by
    norm_num [markedPhase,Complex.mul_re,Complex.mul_im]
  rw [e]
  exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 5)) pos

include h in
private theorem total_bound :
    (∑ i, (univ.filter fun j => S.signGram j i ≠ T j i).card) ≤ 80 := by
  have eq (i : Label) : (univ.filter fun j => S.signGram j i ≠ T j i) =
      (univ.filter fun j => (S.signGram - T) i j ≠ 0) := by
    apply filter_congr
    intro j _
    rw [Matrix.sub_apply,sub_ne_zero]
    exact not_congr ⟨fun e => (h.reverse e.symm).symm,fun e => (h.reverse e.symm).symm⟩
  have bound := S.flip_energy T h.rank h.diag h.pair h.sg
    (sign_pair_rank T h.rank h.ne h.rows h.cols)
  simpa only [eq] using bound

private theorem saturated_sign (z : ℂ) (d : ℕ) (five : 5 ≤ d)
    (e : 2 - 5 * (z + star z) = 4 - 2/5 * (d : ℂ)) : 0 ≤ z.re := by
  have re := congrArg Complex.re e
  norm_num [Complex.star_def,Complex.div_re,Complex.div_im,Complex.normSq_ofNat] at re
  have count : (5 : ℝ) ≤ d := by exact_mod_cast five
  linarith

private theorem small_sum_impossible (ab : a ≠ b)
    (step : ∀ i ∈ others a b, (S.markedPhase a b i).re ^ 2 ≤ (S.markedPhase a b i).re) :
    False := by
  have bad := sum_le_sum step
  unfold others at bad
  rw [S.marked_row_sq a b ab.symm,S.marked_row a b ab.symm] at bad
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

include h in
/-- The bound of eighty changed ordered entries is strict if each of
the other fourteen columns has at least five changes. -/
theorem strict_energy
    (five : ∀ i ∈ others a b, 5 ≤ (univ.filter fun j => S.signGram j i ≠ T j i).card) :
    (∑ i, (univ.filter fun j => S.signGram j i ≠ T j i).card) < 80 := by
  apply lt_of_le_of_ne h.total_bound
  intro high
  have exactBlock := h.saturated high
  apply small_sum_impossible (S := S) h.ne
  intro i hi
  have ia := (mem_erase.mp (mem_erase.mp hi).2).1
  have ib := (mem_erase.mp hi).1
  have e := h.cross_diag i
  rw [exactBlock,smul_apply,smul_eq_mul,block_diag i ia ib] at e
  exact real_part_bound _ (S.marked_unit a b i h.ne.symm ia ib)
    (nonnegative_phase i (saturated_sign _ _ (five i hi) e))

end Sic4.SIC.SignPair
