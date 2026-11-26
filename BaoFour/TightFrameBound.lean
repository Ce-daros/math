import Mathlib

/-! The sharp scalar bound for the centred tight frame family of six unit vectors. -/

namespace BaoFour

private noncomputable def lowerMain (e g : ℝ) : ℝ := (3 - e) * g / 3 + 3 * e ^ 2 / 4

private noncomputable def lowerOther (t : ℝ) : ℝ := 2 - t + 2 * t ^ 2 / 5

private noncomputable def lowerOffset (e : ℝ) : ℝ := 2 + 2 * (e - e ^ 2) / 5

private noncomputable def lowerSlope (e : ℝ) : ℝ := -1 + 2 * e / 5

private noncomputable def weight (t : ℝ) : ℝ := (1 - t) * (1 + 3 * t)

private noncomputable def pairNumerator (e j k : ℝ) : ℝ :=
  let w0 := 1 - 3 * (e - e ^ 2)
  let w1 := 2 - 3 * e
  let p2 := e ^ 2 + 2 * (e - e ^ 2)
  let p3 := e * p2 + (e - e ^ 2) * e
  let p4 := e * p3 + (e - e ^ 2) * p2
  j ^ 3 * (2 * w0 + e * w1) + 3 * j ^ 2 * k * (w0 * e + w1 * p2) +
    3 * j * k ^ 2 * (w0 * p2 + w1 * p3) + k ^ 3 * (w0 * p3 + w1 * p4)

/-- Bernstein coefficients multiplied by the corresponding binomial coefficients
on `[0,1/3]`. The constant coefficient is zero. -/
private noncomputable def bernsteinCertificate (e g : ℝ) : ℝ :=
  (250105696 / 15 + 48132864 / 5 * g) * (3 * e) * (1 - 3 * e) ^ 23 +
  (9189326408 / 25 + 5305460112 / 25 * g) * (3 * e) ^ 2 * (1 - 3 * e) ^ 22 +
  (13053033797276 / 3375 + 2512057541464 / 1125 * g) * (3 * e) ^ 3 * (1 - 3 * e) ^ 21 +
  (3924820048790806 / 151875 + 271919510987197 / 18225 * g) * (3 * e) ^ 4 * (1 - 3 * e) ^ 20 +
  (37384006730892427 / 303750 + 485632495467236812 / 6834375 * g) * (3 * e) ^ 5 * (1 - 3 * e) ^ 19 +
  (218717559230414052059 / 492075000 +
    105230535268845092561 / 410062500 * g) *
    (3 * e) ^ 6 * (1 - 3 * e) ^ 18 +
  (93322240519579353719759 / 73811250000 +
    1122492102739541647522 / 1537734375 * g) *
    (3 * e) ^ 7 * (1 - 3 * e) ^ 17 +
  (6431077191047726392931959 / 2214337500000 +
    1485193665248623636006411 / 885735000000 * g) *
    (3 * e) ^ 8 * (1 - 3 * e) ^ 16 +
  (364029088353974877754503139 / 66430125000000 +
    1891550636783242280506776973 / 597871125000000 * g) *
    (3 * e) ^ 9 * (1 - 3 * e) ^ 15 +
  (1427006060835400175085965669 / 166075312500000 +
    44489646162171592427339372789 / 8968066875000000 * g) *
    (3 * e) ^ 10 * (1 - 3 * e) ^ 14 +
  (74959313501944269790726267141 / 6643012500000000 +
    1168500059264105928100373746297 / 179361337500000000 * g) *
    (3 * e) ^ 11 * (1 - 3 * e) ^ 13 +
  (7454786726186602022258485251913 / 597871125000000000 +
    46483449871452526026322063154623 / 6457008150000000000 * g) *
    (3 * e) ^ 12 * (1 - 3 * e) ^ 12 +
  (20837753267794505634226066148101 / 1793613375000000000 +
    7218409495076160890659977740939 / 1076168025000000000 * g) *
    (3 * e) ^ 13 * (1 - 3 * e) ^ 11 +
  (117829225818411531933787787591071 / 12914016300000000000 +
    102043103120467861437148648479991 / 19371024450000000000 * g) *
    (3 * e) ^ 14 * (1 - 3 * e) ^ 10 +
  (6222679967518157084636121278479 / 1033121304000000000 +
    606262381120814217416284051179821 / 174339220050000000000 * g) *
    (3 * e) ^ 15 * (1 - 3 * e) ^ 9 +
  (1545333163742367063767665985845709 / 464904586800000000000 +
    1784397039521782361670884937693589 / 929809173600000000000 * g) *
    (3 * e) ^ 16 * (1 - 3 * e) ^ 8 +
  (7068316262413749243695917799505607 / 4649045868000000000000 +
    163235772131775561526092397085219 / 185961834720000000000 * g) *
    (3 * e) ^ 17 * (1 - 3 * e) ^ 7 +
  (23813927539686380576903354393498327 / 41841412812000000000000 +
    916598499540511797378122057393363 / 2789427520800000000000 * g) *
    (3 * e) ^ 18 * (1 - 3 * e) ^ 6 +
  (1910587574196240293019980905364323 / 11157710083200000000000 +
    3309234754039886009897337868912739 / 33473130249600000000000 * g) *
    (3 * e) ^ 19 * (1 - 3 * e) ^ 5 +
  (539955466975079675953405202064977 / 13389252099840000000000 +
    623486868823688268877901079652697 / 26778504199680000000000 * g) *
    (3 * e) ^ 20 * (1 - 3 * e) ^ 4 +
  (3188797134036711622378335985691 / 446308403328000000000 +
    49708427874238887041096624317267 / 12050326889856000000000 * g) *
    (3 * e) ^ 21 * (1 - 3 * e) ^ 3 +
  (29889466631496395885046525089 / 33473130249600000000 +
    828321196845790064759515639177 / 1606710251980800000000 * g) *
    (3 * e) ^ 22 * (1 - 3 * e) ^ 2 +
  (5616094480277630243936896987 / 80335512599040000000 +
    1215920121000542686278507721 / 30125817224640000000 * g) *
    (3 * e) ^ 23 * (1 - 3 * e) +
  (296684510651104491242745961 / 115683138142617600000 +
    570969605172758409431212849 / 385610460475392000000 * g) *
    (3 * e) ^ 24

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
-- The degree 24 identity certifies the Bernstein coefficients exactly.
private lemma numerator_eq_certificate {e g : ℝ} (hg2 : g ^ 2 = 3) :
    let A := lowerMain e g
    let k := lowerSlope e
    let J := A + lowerOffset e
    let H := 2 * lowerOffset e + k * e
    let D := g + A + H
    let P := J ^ 2 + J * k * e + k ^ 2 * (e ^ 2 - e)
    let N := pairNumerator e J k
    4 * D ^ 3 * H ^ 3 * P ^ 3 - (2 + g) ^ 3 *
      (16 * H ^ 3 * P ^ 3 + e * (4 - 3 * e) * D ^ 3 * P ^ 3 + N * D ^ 3 * H ^ 3) =
      bernsteinCertificate e g := by
  have hg3 : g ^ 3 = 3 * g := by linear_combination g * hg2
  have hg4 : g ^ 4 = 9 := by linear_combination (g ^ 2 + 3) * hg2
  have hg5 : g ^ 5 = 9 * g := by linear_combination g * hg4
  have hg6 : g ^ 6 = 27 := by linear_combination g ^ 2 * hg4 + 9 * hg2
  have hg7 : g ^ 7 = 27 * g := by linear_combination g * hg6
  have hg8 : g ^ 8 = 81 := by linear_combination g ^ 2 * hg6 + 27 * hg2
  have hg9 : g ^ 9 = 81 * g := by linear_combination g * hg8
  have hg10 : g ^ 10 = 243 := by linear_combination g ^ 2 * hg8 + 81 * hg2
  have hg11 : g ^ 11 = 243 * g := by linear_combination g * hg10
  have hg12 : g ^ 12 = 729 := by linear_combination g ^ 2 * hg10 + 243 * hg2
  dsimp [lowerMain, lowerSlope, lowerOffset, pairNumerator, bernsteinCertificate]
  ring_nf
  simp only [hg12, hg11, hg10, hg9, hg8, hg7, hg6, hg5, hg4, hg3, hg2]
  ring

private lemma certificate_nonneg {e g : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1 / 3) (hg : 0 ≤ g) :
    0 ≤ bernsteinCertificate e g := by
  have hc : 0 ≤ 1 - 3 * e := by linarith only [he1]
  unfold bernsteinCertificate
  positivity

private lemma certificate_pos {e g : ℝ} (he : 0 < e) (he1 : e ≤ 1 / 3) (hg : 0 ≤ g) :
    0 < bernsteinCertificate e g := by
  have hc : 0 ≤ 1 - 3 * e := by linarith only [he1]
  unfold bernsteinCertificate
  positivity

/-- The face area expression for the union of two centred orthonormal triples. -/
noncomputable def tightFrameFace (t : ℝ) : ℝ := Real.sqrt (3 * t ^ 2 - 4 * t + 4)

private lemma lower_main_le_face {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1 / 3) :
    0 < lowerMain e (Real.sqrt 3) ∧
      lowerMain e (Real.sqrt 3) ≤ tightFrameFace (1 - e) := by
  let g := Real.sqrt 3
  have hg : 0 < g := by dsimp [g]; positivity
  have hg2 : g ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hg1 : 1 ≤ g := by nlinarith only [hg, hg2]
  have hgUpper : g ≤ 16 / 9 := by nlinarith only [hg, hg2]
  have h3e : 0 < 3 - e := by linarith only [he1]
  have hpos : 0 < lowerMain e g := by unfold lowerMain; positivity
  have hlin : 0 ≤ g / 2 - 9 * e / 16 := by linarith only [hg1, he1]
  have hconst : 0 ≤ 8 / 3 - 3 * g / 2 := by linarith only [hgUpper]
  have hsos : 0 ≤ e ^ 2 * ((8 / 3 - 3 * g / 2) + e * (g / 2 - 9 * e / 16)) := by
    positivity
  have hid : (3 * (1 - e) ^ 2 - 4 * (1 - e) + 4) - lowerMain e g ^ 2 =
      e ^ 2 * ((8 / 3 - 3 * g / 2) + e * (g / 2 - 9 * e / 16)) := by
    unfold lowerMain
    linear_combination -(3 - e) ^ 2 / 9 * hg2
  have hsq : lowerMain e g ^ 2 ≤ 3 * (1 - e) ^ 2 - 4 * (1 - e) + 4 := by
    linarith only [hid, hsos]
  exact ⟨hpos, (Real.le_sqrt hpos.le (le_trans (sq_nonneg _) hsq)).2 hsq⟩

private lemma lower_other_le_face {t : ℝ} (ht0 : -(1 / 3) ≤ t) (ht1 : t ≤ 1) :
    0 < lowerOther t ∧ lowerOther t ≤ tightFrameFace t := by
  have hlin : 0 < 2 - t := by linarith only [ht1]
  have hpos : 0 < lowerOther t := by unfold lowerOther; positivity
  have hmul : 0 ≤ (t + 1 / 3) * (1 - t) :=
    mul_nonneg (by linarith only [ht0]) (sub_nonneg.mpr ht1)
  have hpoly : 0 ≤ 5 + 10 * t - 2 * t ^ 2 := by nlinarith only [hmul, ht0]
  have hsos : 0 ≤ 2 / 25 * t ^ 2 * (5 + 10 * t - 2 * t ^ 2) := by positivity
  have hid : (3 * t ^ 2 - 4 * t + 4) - lowerOther t ^ 2 =
       2 / 25 * t ^ 2 * (5 + 10 * t - 2 * t ^ 2) := by
    unfold lowerOther
    ring
  have hsq : lowerOther t ^ 2 ≤ 3 * t ^ 2 - 4 * t + 4 := by linarith only [hid, hsos]
  exact ⟨hpos, (Real.le_sqrt hpos.le (le_trans (sq_nonneg _) hsq)).2 hsq⟩

private lemma weight_nonneg {t : ℝ} (ht0 : -(1 / 3) ≤ t) (ht1 : t ≤ 1) :
    0 ≤ weight t :=
  mul_nonneg (sub_nonneg.mpr ht1) (by linarith only [ht0])

private lemma lower_other_eq_linear {e b c : ℝ} (hs : b + c = e) (hp : b * c = e ^ 2 - e) :
    lowerOther b = lowerOffset e + lowerSlope e * b := by
  unfold lowerOther lowerOffset lowerSlope
  linear_combination 2 / 5 * (b * hs - hp)

private lemma pairNumerator_eq {e b c j k : ℝ} (hs : b + c = e) (hp : b * c = e ^ 2 - e) :
    weight b * (j + k * b) ^ 3 + weight c * (j + k * c) ^ 3 = pairNumerator e j k := by
  have hb : b ^ 2 = e * b + (e - e ^ 2) := by linear_combination b * hs - hp
  have hc : c ^ 2 = e * c + (e - e ^ 2) := by linear_combination c * hs - hp
  let w0 := 1 - 3 * (e - e ^ 2)
  let w1 := 2 - 3 * e
  let p2 := e ^ 2 + 2 * (e - e ^ 2)
  let p3 := e * p2 + (e - e ^ 2) * e
  let p4 := e * p3 + (e - e ^ 2) * p2
  have hwb : weight b = w0 + w1 * b := by
    dsimp [weight, w0, w1]
    linear_combination -3 * hb
  have hwc : weight c = w0 + w1 * c := by
    dsimp [weight, w0, w1]
    linear_combination -3 * hc
  have hp2 : b ^ 2 + c ^ 2 = p2 := by
    dsimp [p2]
    linear_combination hb + hc + e * hs
  have hp3 : b ^ 3 + c ^ 3 = p3 := by
    dsimp only [p3]
    linear_combination b * hb + c * hc + e * hp2 + (e - e ^ 2) * hs
  have hp4 : b ^ 4 + c ^ 4 = p4 := by
    dsimp only [p4]
    linear_combination b ^ 2 * hb + c ^ 2 * hc + e * hp3 + (e - e ^ 2) * hp2
  rw [hwb, hwc]
  change _ = j ^ 3 * (2 * w0 + e * w1) + 3 * j ^ 2 * k * (w0 * e + w1 * p2) +
    3 * j * k ^ 2 * (w0 * p2 + w1 * p3) + k ^ 3 * (w0 * p3 + w1 * p4)
  linear_combination (j ^ 3 * w1 + 3 * j ^ 2 * k * w0) * hs +
    (3 * j ^ 2 * k * w1 + 3 * j * k ^ 2 * w0) * hp2 +
    (3 * j * k ^ 2 * w1 + k ^ 3 * w0) * hp3 + k ^ 3 * w1 * hp4

set_option maxHeartbeats 1000000 in
-- Clearing the three denominator products creates larger polynomial expressions.
private lemma tightFrameLower_bound {e b c : ℝ}
    (he : 0 ≤ e) (he1 : e ≤ 1 / 3) (hs : b + c = e) (hp : b * c = e ^ 2 - e)
    (hb : 0 < lowerOther b) (hc : 0 < lowerOther c) :
    let g := Real.sqrt 3
    let A := lowerMain e g
    let B := lowerOther b
    let C := lowerOther c
    let score := 16 / (g + A + (B + C)) ^ 3 + weight (1 - e) / (B + C) ^ 3 +
      (weight b / (A + C) ^ 3 + weight c / (A + B) ^ 3)
    score ≤ 4 / (2 + g) ^ 3 ∧ (score = 4 / (2 + g) ^ 3 → e = 0) := by
  let g := Real.sqrt 3
  let A := lowerMain e g
  let B := lowerOther b
  let C := lowerOther c
  let L := lowerOffset e
  let k := lowerSlope e
  let J := A + L
  let H := 2 * L + k * e
  let D := g + A + H
  let P := J ^ 2 + J * k * e + k ^ 2 * (e ^ 2 - e)
  let N := pairNumerator e J k
  let W := e * (4 - 3 * e)
  have hg : 0 < g := by dsimp [g]; positivity
  have hg2 : g ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hA : 0 < A := (lower_main_le_face he he1).1
  have hs' : c + b = e := by rw [add_comm]; exact hs
  have hp' : c * b = e ^ 2 - e := by rw [mul_comm]; exact hp
  have hAB : A + B = J + k * b := by
    change A + lowerOther b = A + L + k * b
    rw [lower_other_eq_linear hs hp]; ring
  have hAC : A + C = J + k * c := by
    change A + lowerOther c = A + L + k * c
    rw [lower_other_eq_linear hs' hp']
    ring
  have hH : B + C = H := by
    dsimp only [B, C]
    rw [lower_other_eq_linear hs hp, lower_other_eq_linear hs' hp']
    change L + k * b + (L + k * c) = 2 * L + k * e
    linear_combination k * hs
  have hP : (A + B) * (A + C) = P := by
    rw [hAB, hAC]
    linear_combination J * k * hs + k ^ 2 * hp
  have hW : weight (1 - e) = W := by dsimp [weight, W]; ring
  have hN : weight b * (A + B) ^ 3 + weight c * (A + C) ^ 3 = N := by
    rw [hAB, hAC]
    exact pairNumerator_eq hs hp
  have hABpos : 0 < A + B := add_pos hA hb
  have hACpos : 0 < A + C := add_pos hA hc
  have hHpos : 0 < H := hH ▸ add_pos hb hc
  have hDpos : 0 < D := add_pos (add_pos hg hA) hHpos
  have hPpos : 0 < P := hP ▸ mul_pos hABpos hACpos
  have hKpos : 0 < (2 + g) ^ 3 := by positivity
  have hmerge : weight b / (A + C) ^ 3 + weight c / (A + B) ^ 3 = N / P ^ 3 := by
    rw [← hN, ← hP, mul_pow]
    field_simp [hABpos.ne', hACpos.ne']
  let M := 16 * H ^ 3 * P ^ 3 + W * D ^ 3 * P ^ 3 + N * D ^ 3 * H ^ 3
  have hclear : 16 / D ^ 3 + W / H ^ 3 + N / P ^ 3 =
      M / (D ^ 3 * H ^ 3 * P ^ 3) := by
    unfold M
    field_simp [hDpos.ne', hHpos.ne', hPpos.ne']
  have hcertificate : 4 * (D ^ 3 * H ^ 3 * P ^ 3) - (2 + g) ^ 3 * M =
      bernsteinCertificate e g := by
    rw [show 4 * (D ^ 3 * H ^ 3 * P ^ 3) = 4 * D ^ 3 * H ^ 3 * P ^ 3 by ring]
    exact numerator_eq_certificate hg2
  let score := 16 / (g + A + (B + C)) ^ 3 + weight (1 - e) / (B + C) ^ 3 +
      (weight b / (A + C) ^ 3 + weight c / (A + B) ^ 3)
  change score ≤ 4 / (2 + g) ^ 3 ∧ (score = 4 / (2 + g) ^ 3 → e = 0)
  have hscore : score = M / (D ^ 3 * H ^ 3 * P ^ 3) := by
    unfold score
    rw [hH, hW, hmerge]
    exact hclear
  rw [hscore]
  have hden : 0 < D ^ 3 * H ^ 3 * P ^ 3 := by positivity
  change M / (D ^ 3 * H ^ 3 * P ^ 3) ≤ 4 / (2 + g) ^ 3 ∧
      (M / (D ^ 3 * H ^ 3 * P ^ 3) = 4 / (2 + g) ^ 3 → e = 0)
  constructor
  · apply (div_le_div_iff₀ hden hKpos).2
    have hnon := certificate_nonneg he he1 hg.le
    rw [← hcertificate] at hnon
    linarith only [hnon]
  · intro heq
    by_contra hne
    have hpos := certificate_pos (lt_of_le_of_ne he (Ne.symm hne)) he1 hg.le
    have hcross := (div_eq_div_iff hden.ne' hKpos.ne').1 heq
    linarith only [hpos, hcross, hcertificate]

/-- The score expression for two orthonormal triples whose cyclic cross dot products
are `-a`, `-b`, and `-c`. -/
noncomputable def tightFrameScoreFormula (a b c : ℝ) : ℝ :=
  let A := tightFrameFace a
  let B := tightFrameFace b
  let C := tightFrameFace c
  (3 / 2) * (16 / (Real.sqrt 3 + A + (B + C)) ^ 3 + weight a / (B + C) ^ 3 +
    (weight b / (A + C) ^ 3 + weight c / (A + B) ^ 3))

private lemma tight_coord_range {a b c : ℝ} (hs : a + b + c = 1)
    (hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1) : -(1 / 3) ≤ a ∧ a ≤ 1 := by
  have habs : a ^ 2 ≤ 1 := by nlinarith only [hsq, sq_nonneg b, sq_nonneg c]
  have ha1 : a ≤ 1 := by nlinarith only [habs, sq_nonneg (a - 1)]
  have hbc : b + c = 1 - a := by linarith only [hs]
  have hbcsq := congrArg (fun x : ℝ => x ^ 2) hbc
  have hpoly : (3 * a + 1) * (a - 1) ≤ 0 := by
    nlinarith only [hsq, hbcsq, sq_nonneg (b - c)]
  refine ⟨?_, ha1⟩
  by_contra! h
  have hpos : 0 < (3 * a + 1) * (a - 1) :=
    mul_pos_of_neg_of_neg (by linarith only [h]) (by linarith only [h])
  exact (not_lt_of_ge hpoly) hpos

/-- The tight frame scalar score attains the octahedral bound only at `(1,0,0)`
when the first coordinate is chosen as the largest. -/
theorem tightFrameScoreFormula_le {a b c : ℝ}
    (hs : a + b + c = 1) (hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hab : b ≤ a) (hac : c ≤ a) :
    tightFrameScoreFormula a b c ≤ 6 / (2 + Real.sqrt 3) ^ 3 ∧
      (tightFrameScoreFormula a b c = 6 / (2 + Real.sqrt 3) ^ 3 →
        a = 1 ∧ b = 0 ∧ c = 0) := by
  obtain ⟨ha0, ha1⟩ := tight_coord_range hs hsq
  obtain ⟨hb0, hb1⟩ := tight_coord_range (a := b) (b := a) (c := c)
    (by linarith only [hs]) (by linarith only [hsq])
  obtain ⟨hc0, hc1⟩ := tight_coord_range (a := c) (b := a) (c := b)
    (by linarith only [hs]) (by linarith only [hsq])
  let e := 1 - a
  have he : 0 ≤ e := sub_nonneg.mpr ha1
  have hes : b + c = e := by dsimp [e]; linarith only [hs]
  have hep : b * c = e ^ 2 - e := by
    have hsumSq : (b + c) ^ 2 = e ^ 2 := by rw [hes]
    dsimp [e] at hsumSq ⊢
    nlinarith only [hsq, hsumSq]
  have hcap : a * (3 * a - 2) = (a - b) * (a - c) := by
    dsimp [e] at hes hep
    linear_combination a * hes - hep
  have haPos : 0 < a := by linarith only [hs, hab, hac]
  have hanon : 0 ≤ a * (3 * a - 2) := by
    rw [hcap]
    exact mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hac)
  have haGe : 0 ≤ 3 * a - 2 := nonneg_of_mul_nonneg_right hanon haPos
  have he1 : e ≤ 1 / 3 := by dsimp [e]; linarith only [haGe]
  let g := Real.sqrt 3
  let A := tightFrameFace a
  let B := tightFrameFace b
  let C := tightFrameFace c
  let A' := lowerMain e g
  let B' := lowerOther b
  let C' := lowerOther c
  have haEq : 1 - e = a := by dsimp [e]; ring
  have hMain := lower_main_le_face he he1
  rw [haEq] at hMain
  obtain ⟨hApos, hA⟩ := hMain
  obtain ⟨hBpos, hB⟩ := lower_other_le_face hb0 hb1
  obtain ⟨hCpos, hC⟩ := lower_other_le_face hc0 hc1
  let score := 16 / (g + A + (B + C)) ^ 3 + weight a / (B + C) ^ 3 +
    (weight b / (A + C) ^ 3 + weight c / (A + B) ^ 3)
  let score' := 16 / (g + A' + (B' + C')) ^ 3 + weight a / (B' + C') ^ 3 +
    (weight b / (A' + C') ^ 3 + weight c / (A' + B') ^ 3)
  have hApos' : 0 < A' := hApos
  have hBpos' : 0 < B' := hBpos
  have hCpos' : 0 < C' := hCpos
  have hg : 0 < g := by dsimp [g]; positivity
  have hmain : A' ≤ A := hA
  have hotherB : B' ≤ B := hB
  have hotherC : C' ≤ C := hC
  have invCube_le {t X Y : ℝ} (ht : 0 ≤ t) (hX : 0 < X) (hXY : X ≤ Y) :
      t / Y ^ 3 ≤ t / X ^ 3 :=
    div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_left₀ hX.le hXY 3)
  have hcomp : score ≤ score' :=
    add_le_add (add_le_add
      (invCube_le (by norm_num) (by positivity)
        (add_le_add (add_le_add (le_refl g) hmain) (add_le_add hotherB hotherC)))
      (invCube_le (weight_nonneg ha0 ha1) (by positivity) (add_le_add hotherB hotherC)))
      (add_le_add
        (invCube_le (weight_nonneg hb0 hb1) (by positivity) (add_le_add hmain hotherC))
        (invCube_le (weight_nonneg hc0 hc1) (by positivity) (add_le_add hmain hotherB)))
  have hcert := tightFrameLower_bound he he1 hes hep hBpos hCpos
  dsimp only at hcert
  rw [haEq] at hcert
  change score' ≤ 4 / (2 + g) ^ 3 ∧ (score' = 4 / (2 + g) ^ 3 → e = 0) at hcert
  have hscale : (6 : ℝ) / (2 + g) ^ 3 = (3 / 2) * (4 / (2 + g) ^ 3) := by ring
  change (3 / 2) * score ≤ 6 / (2 + g) ^ 3 ∧
    ((3 / 2) * score = 6 / (2 + g) ^ 3 → a = 1 ∧ b = 0 ∧ c = 0)
  rw [hscale]
  refine ⟨mul_le_mul_of_nonneg_left (hcomp.trans hcert.1) (by norm_num), ?_⟩
  intro heq
  have hescore : score' = 4 / (2 + g) ^ 3 := by linarith only [heq, hcomp, hcert.1]
  have hezero := hcert.2 hescore
  have haEq' : a = 1 := by dsimp [e] at hezero; linarith only [hezero]
  rw [haEq'] at hsq
  exact ⟨haEq', by nlinarith only [hsq, sq_nonneg c], by nlinarith only [hsq, sq_nonneg b]⟩

end BaoFour
