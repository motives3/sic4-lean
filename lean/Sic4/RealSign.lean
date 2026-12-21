import Sic4.MixedDef
import Sic4.ThirdQuartet
import Sic4.Equivalence

/-! Switching real signs on four anchors. The all-negative class is
impossible by positivity of the norm of the sum of the four vectors. -/

noncomputable section
namespace Sic4.SIC
open Matrix Finset

private def c4 : ℂ := (Real.sqrt 5 : ℂ)/5

private theorem c4_sq : c4^2 = 1/5 := by
  have h : (Real.sqrt 5 : ℂ)^2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)
  rw [c4, div_pow, h]
  norm_num

private theorem c4_star : star c4 = c4 := by simp [c4, Complex.star_def]

private theorem c4_ne_one : c4 ≠ 1 := by
  intro h
  have e := c4_sq
  rw [h] at e
  norm_num at e

private theorem neg_c4_ne_one : -c4 ≠ 1 := by
  intro h
  have e : (-c4)^2 = 1/5 := by rw [neg_sq, c4_sq]
  rw [h] at e
  norm_num at e

private def edge (S : SIC) (i j : Label) := overlap (S.v i) (S.v j)

variable {S : SIC} {a b c d : Label}

private theorem back {x : ℂ} (h : star x = x) (ab : S.edge a b = x) :
    S.edge b a = x := by
  unfold edge overlap at *
  rw [Matrix.star_dotProduct, ab, h]

private theorem pos_back (ab : S.edge a b = c4) : S.edge b a = c4 :=
  back c4_star ab

private theorem neg_back (ab : S.edge a b = -c4) : S.edge b a = -c4 :=
  back (by rw [star_neg, c4_star]) ab

private theorem neq_of_edge {x : ℂ} (ne : x ≠ 1) (ab : S.edge a b = x) : a ≠ b := by
  rintro rfl
  exact ne (ab.symm.trans (S.unit _))

private theorem arranged {x y : ℂ} (sx : star x = x) (sy : star y = y)
    (nx : x ≠ 1) (ny : y ≠ 1)
    (ab : S.edge a b = x) (ac : S.edge a c = y) (ad : S.edge a d = y)
    (bc : S.edge b c = y) (bd : S.edge b d = y) (cd : S.edge c d = y) :
    ∃ f : Fin 4 → Label, Function.Injective f ∧
      ∀ i j, i ≠ j → S.edge (f i) (f j) = if i < 2 ∧ j < 2 then x else y := by
  let f : Fin 4 → Label := ![a,b,c,d]
  have edges (i j : Fin 4) (ne : i ≠ j) :
      S.edge (f i) (f j) = if i < 2 ∧ j < 2 then x else y := by
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact ab
    · exact ac
    · exact ad
    · exact back sx ab
    · exact (ne rfl).elim
    · exact bc
    · exact bd
    · exact back sy ac
    · exact back sy bc
    · exact (ne rfl).elim
    · exact cd
    · exact back sy ad
    · exact back sy bd
    · exact back sy cd
    · exact (ne rfl).elim
  refine ⟨f, ?_, edges⟩
  intro i j e
  by_contra ne
  exact neq_of_edge (by split <;> assumption) (edges i j ne) e

theorem no_negative_quartet (S : SIC) (f : Fin 4 → Label)
    (h : ∀ i j, i ≠ j → overlap (S.v (f i)) (S.v (f j)) = -(Real.sqrt 5 : ℂ)/5) :
    False := by
  let x := ∑ i, S.v (f i)
  have gram (i j : Fin 4) : overlap (S.v (f i)) (S.v (f j)) =
      (if i = j then 1+c4 else 0) - c4 := by
    split
    · subst j
      rw [S.unit, add_sub_cancel_right]
    · rename_i ne
      rw [h i j ne, zero_sub, c4, neg_div]
  have row (i : Fin 4) : overlap (S.v (f i)) x = 1 - 3*c4 := by
    unfold x overlap
    rw [dotProduct_sum]
    change (∑ j, overlap (S.v (f i)) (S.v (f j))) = _
    simp only [gram, sum_sub_distrib, sum_ite_eq, mem_univ, if_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have norm : overlap x x = 4*(1-3*c4) := by
    calc
      _ = ∑ i, overlap (S.v (f i)) x := by
        unfold overlap
        conv => lhs; lhs; unfold x
        rw [star_sum, sum_dotProduct]
      _ = _ := by simp [row]; ring
  have nn : 0 ≤ (overlap x x).re := by
    simp only [overlap, dotProduct, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.coe_reAddGroupHom, map_sum]
    simp only [Complex.coe_reAddGroupHom, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [norm] at nn
  norm_num [c4] at nn
  nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (5:ℝ) ≥ 0)]

private theorem split_sign (S : SIC) (f : Fin 4 → Label) (hf : Function.Injective f)
    (hg : ∀ i j, i ≠ j → overlap (S.v (f i)) (S.v (f j))^2 = 1/5)
    (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    let T := S.dephaseAt (f 0)
    T.edge (f i) (f j) = c4 ∨ T.edge (f i) (f j) = -c4 := by
  intro T
  have fi : T.edge (f 0) (f i) = c4 := S.dephase_row _ _ (hf.ne hi)
  have fj : T.edge (f 0) (f j) = c4 := S.dephase_row _ _ (hf.ne hj)
  have eq : S.triple (f 0) (f i) (f j) = T.triple (f 0) (f i) (f j) :=
    (S.equivalentVia_iff_triple T 1 (f 0)).mp (S.dephase_equivalent _) _ _
  change _ = T.edge _ _ * T.edge _ _ * T.edge _ _ at eq
  rw [fi, pos_back fj] at eq
  have hs := congrArg (fun z : ℂ => z^2) eq
  dsimp only [triple] at hs
  rw [mul_pow, mul_pow, hg 0 i hi.symm, hg i j hij, hg j 0 hj,
    mul_pow, mul_pow, c4_sq] at hs
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [c4_sq]
  linear_combination -25*hs


private def flipRay (S : SIC) (a : Label) : SIC where
  v i := if i = a then -S.v i else S.v i
  unit i := by
    split
    · rw [overlap, star_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      exact S.unit i
    · exact S.unit i
  angle i j ne := by
    have e := S.angle i j ne
    unfold overlap at *
    split_ifs <;> simpa only [star_neg, neg_dotProduct, dotProduct_neg, neg_neg,
      Complex.normSq_neg] using e

private theorem flip_equivalent (S : SIC) (a : Label) : S.EquivalentVia (S.flipRay a) 1 := by
  refine ⟨1, by simp, fun i => ?_⟩
  by_cases e : i = a
  · exact ⟨-1, by simp, by simp [flipRay,e]⟩
  · exact ⟨1, by simp, by simp [flipRay,e]⟩

private theorem flip_edge (S : SIC) (a b : Label) (ne : b ≠ a) :
    (S.flipRay a).edge a b = -S.edge a b := by
  simp only [edge, flipRay, if_true, if_neg ne, overlap, star_neg, neg_dotProduct]

private theorem same_edge (S : SIC) (a b c : Label) (nb : b ≠ a) (nc : c ≠ a) :
    (S.flipRay a).edge b c = S.edge b c := by
  simp only [edge, flipRay, if_neg nb, if_neg nc]

private def reduced (S : SIC) : Prop :=
  ∃ T : SIC, S.EquivalentVia T 1 ∧ (T.PositiveQuartet ∨ T.MixedQuartet)

private theorem all_positive (ab : S.edge a b = c4) (ac : S.edge a c = c4)
    (ad : S.edge a d = c4) (bc : S.edge b c = c4) (bd : S.edge b d = c4)
    (cd : S.edge c d = c4) : S.reduced := by
  obtain ⟨f, hf, g⟩ := arranged c4_star c4_star c4_ne_one c4_ne_one ab ac ad bc bd cd
  exact ⟨S, EquivalentVia.refl _, Or.inl ⟨f, hf, fun i j ne => by
    simpa only [ite_self] using g i j ne⟩⟩

private theorem one_negative (ab : S.edge a b = c4) (ac : S.edge a c = c4)
    (ad : S.edge a d = c4) (bc : S.edge b c = -c4) (bd : S.edge b d = c4)
    (cd : S.edge c d = c4) : S.reduced := by
  obtain ⟨f, hf, g⟩ := arranged (by rw [star_neg, c4_star]) c4_star neg_c4_ne_one c4_ne_one
    bc (pos_back ab) bd (pos_back ac) cd ad
  refine ⟨S, EquivalentVia.refl _, Or.inr ⟨f, hf, ?_⟩⟩
  intro i j ne
  simpa only [edge, c4, neg_div] using g i j ne

private theorem two_negative (ab : S.edge a b = c4) (ac : S.edge a c = c4)
    (ad : S.edge a d = c4) (bc : S.edge b c = -c4) (bd : S.edge b d = -c4)
    (cd : S.edge c d = c4) : S.reduced := by
  have a' : a ≠ b := neq_of_edge c4_ne_one ab
  have c' : c ≠ b := (neq_of_edge neg_c4_ne_one bc).symm
  have d' : d ≠ b := (neq_of_edge neg_c4_ne_one bd).symm
  have ba' := (S.flip_edge b a a').trans (congrArg Neg.neg (pos_back ab))
  have bc' := (S.flip_edge b c c').trans ((congrArg Neg.neg bc).trans (neg_neg _))
  have bd' := (S.flip_edge b d d').trans ((congrArg Neg.neg bd).trans (neg_neg _))
  obtain ⟨T, eq, h⟩ := one_negative (pos_back bc') ((S.same_edge b c a c' a').trans (pos_back ac))
    ((S.same_edge b c d c' d').trans cd) ba' bd' ((S.same_edge b a d a' d').trans ad)
  exact ⟨T, by simpa using (S.flip_equivalent b).trans eq, h⟩

private theorem three_negative (ab : S.edge a b = c4) (ac : S.edge a c = c4)
    (ad : S.edge a d = c4) (bc : S.edge b c = -c4) (bd : S.edge b d = -c4)
    (cd : S.edge c d = -c4) : False := by
  have b' := (neq_of_edge c4_ne_one ab).symm
  have c' := (neq_of_edge c4_ne_one ac).symm
  have d' := (neq_of_edge c4_ne_one ad).symm
  have neg : star (-c4) = -c4 := by rw [star_neg, c4_star]
  obtain ⟨f, _, g⟩ := arranged neg neg neg_c4_ne_one neg_c4_ne_one
    ((S.flip_edge a b b').trans (congrArg Neg.neg ab))
    ((S.flip_edge a c c').trans (congrArg Neg.neg ac))
    ((S.flip_edge a d d').trans (congrArg Neg.neg ad))
    ((S.same_edge a b c b' c').trans bc)
    ((S.same_edge a b d b' d').trans bd)
    ((S.same_edge a c d c' d').trans cd)
  exact (S.flipRay a).no_negative_quartet f fun i j ne => by
    simpa only [edge, c4, neg_div, ite_self] using g i j ne

/-- Switching classes of real anchor Gram matrices. Dephasing leaves
three signs. Two negative signs share a vertex, and switching that
vertex leaves just one negative edge. -/
theorem real_sign_cases (S : SIC) (b : Fin 4 → Label) (hb : Function.Injective b)
    (hg : ∀ i j, i ≠ j → overlap (S.v (b i)) (S.v (b j)) ^ 2 = 1/5) :
    ∃ T : SIC, S.EquivalentVia T 1 ∧ (T.PositiveQuartet ∨ T.MixedQuartet) := by
  let T := S.dephaseAt (b 0)
  have f (i : Fin 4) (hi : i ≠ 0) : T.edge (b 0) (b i) = c4 :=
    S.dephase_row _ _ (hb.ne hi)
  have ab := f 1 (by decide)
  have ac := f 2 (by decide)
  have ad := f 3 (by decide)
  suffices h : T.reduced by
    obtain ⟨R, eq, cls⟩ := h
    exact ⟨R, by simpa using (S.dephase_equivalent (b 0)).trans eq, cls⟩
  have e := S.split_sign b hb hg
  rcases e 1 2 (by decide) (by decide) (by decide) with bc | bc <;>
    rcases e 1 3 (by decide) (by decide) (by decide) with bd | bd <;>
    rcases e 2 3 (by decide) (by decide) (by decide) with cd | cd
  · exact all_positive ab ac ad bc bd cd
  · exact one_negative ac ad ab cd (pos_back bc) (pos_back bd)
  · exact one_negative ab ad ac bd bc (pos_back cd)
  · exact two_negative ad ab ac (neg_back bd) (neg_back cd) bc
  · exact one_negative ab ac ad bc bd cd
  · exact two_negative ac ab ad (neg_back bc) cd bd
  · exact two_negative ab ac ad bc bd cd
  · exact (three_negative ab ac ad bc bd cd).elim

/-- When mixed quartets are excluded, dephasing at the first anchor
makes the Gram entries positive on the original four labels. -/
theorem real_sign_prescribed (S : SIC) (b : Fin 4 → Label) (hb : Function.Injective b)
    (hg : ∀ i j, i ≠ j → overlap (S.v (b i)) (S.v (b j)) ^ 2 = 1/5)
    (nomix : ∀ R : SIC, ¬ R.MixedQuartet) :
    let T := S.dephaseAt (b 0)
    ∀ i j, i ≠ j → overlap (T.v (b i)) (T.v (b j)) = (Real.sqrt 5 : ℂ)/5 := by
  have single {R : SIC} {u v w z : Label}
      (uv : R.edge u v = -c4) (uw : R.edge u w = c4) (uz : R.edge u z = c4)
      (vw : R.edge v w = c4) (vz : R.edge v z = c4) (wz : R.edge w z = c4) : False := by
    obtain ⟨p, hp, e⟩ := arranged (by rw [star_neg, c4_star]) c4_star
      neg_c4_ne_one c4_ne_one uv uw uz vw vz wz
    exact nomix R ⟨p, hp, fun i j ne => by
      simpa only [edge, c4, neg_div] using e i j ne⟩
  have double {R : SIC} {u v w z : Label}
      (uv : R.edge u v = c4) (uw : R.edge u w = c4) (uz : R.edge u z = c4)
      (vw : R.edge v w = -c4) (vz : R.edge v z = -c4) (wz : R.edge w z = c4) : False := by
    have un := neq_of_edge c4_ne_one uv
    have wn := (neq_of_edge neg_c4_ne_one vw).symm
    have zn := (neq_of_edge neg_c4_ne_one vz).symm
    exact single ((R.flip_edge v u un).trans (congrArg Neg.neg (pos_back uv)))
      ((R.flip_edge v w wn).trans ((congrArg Neg.neg vw).trans (neg_neg _)))
      ((R.flip_edge v z zn).trans ((congrArg Neg.neg vz).trans (neg_neg _)))
      ((R.same_edge v u w un wn).trans uw) ((R.same_edge v u z un zn).trans uz)
      ((R.same_edge v w z wn zn).trans wz)
  intro T
  have f (i : Fin 4) (hi : i ≠ 0) : T.edge (b 0) (b i) = c4 :=
    S.dephase_row _ _ (hb.ne hi)
  have ab := f 1 (by decide)
  have ac := f 2 (by decide)
  have ad := f 3 (by decide)
  have e := S.split_sign b hb hg
  rcases e 1 2 (by decide) (by decide) (by decide) with bc | bc <;>
    rcases e 1 3 (by decide) (by decide) (by decide) with bd | bd <;>
    rcases e 2 3 (by decide) (by decide) (by decide) with cd | cd
  · intro i j ne
    change T.edge (b i) (b j) = c4
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact ab | exact ac | exact ad | exact bc | exact bd | exact cd
      | exact pos_back ab | exact pos_back ac | exact pos_back ad
      | exact pos_back bc | exact pos_back bd | exact pos_back cd
  · exact (single cd (pos_back ac) (pos_back bc) (pos_back ad) (pos_back bd) ab).elim
  · exact (single bd (pos_back ab) bc (pos_back ad) (pos_back cd) ac).elim
  · exact (double ad ab ac (neg_back bd) (neg_back cd) bc).elim
  · exact (single bc (pos_back ab) bd (pos_back ac) cd ad).elim
  · exact (double ac ab ad (neg_back bc) cd bd).elim
  · exact (double ab ac ad bc bd cd).elim
  · exact (three_negative ab ac ad bc bd cd).elim

end Sic4.SIC
