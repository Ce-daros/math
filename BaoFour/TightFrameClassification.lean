import BaoFour.TightFrameComplement
import BaoFour.TightFramePhases

/-! Labeling the vectors of a centered six-point unit tight frame by its
two equilateral triples in the planar complement. -/

namespace BaoFour

open scoped BigOperators ComplexConjugate

private theorem perm_positions {α : Type*} {l m : List α} (h : l.Perm m) :
    ∃ e : Fin l.length ≃ Fin m.length, ∀ i, l.get i = m.get (e i) := by
  induction h with
  | nil =>
    exact ⟨Equiv.refl _, fun _ ↦ rfl⟩
  | @cons a l m h ih =>
    obtain ⟨e, he⟩ := ih
    let f := (finSuccEquiv l.length).trans
      ((Equiv.optionCongr e).trans (finSuccEquiv m.length).symm)
    refine ⟨f, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [f, finSuccEquiv_zero, finSuccEquiv_symm_none]
    · simpa [f, finSuccEquiv_succ, finSuccEquiv_symm_some, List.get_cons_succ] using he j
  | swap a b l =>
    refine ⟨Equiv.swap 0 1, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i
    · simp
    · change (b :: a :: l).get 1 = (a :: b :: l).get (Equiv.swap 0 1 1)
      simp
    · have hzero : k.succ.succ ≠ (0 : Fin (l.length + 1 + 1)) := Fin.succ_ne_zero _
      have hone : k.succ.succ ≠ (1 : Fin (l.length + 1 + 1)) := by
        intro h
        have hh := congrArg Fin.val h
        simp at hh
      rw [Equiv.swap_apply_of_ne_of_ne hzero hone]
      rfl
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

private theorem exists_relabel_of_multiset_eq {α : Type*} {f g : Fin 6 → α}
    (h : ((List.ofFn f : List α) : Multiset α) = List.ofFn g) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ i, f (σ i) = g i := by
  obtain ⟨e, he⟩ := perm_positions (Multiset.coe_eq_coe.mp h).symm
  let s₁ := finCongr (List.length_ofFn (f := g)).symm
  let s₂ := finCongr (List.length_ofFn (f := f))
  refine ⟨s₁.trans (e.trans s₂), fun i ↦ ?_⟩
  have hget := he (s₁ i)
  rw [List.get_ofFn, List.get_ofFn] at hget
  exact hget.symm

/-- The Gram matrix of a centered six-point unit tight frame is recovered
from the two triples using the same primitive cube root in both blocks. -/
theorem tightFrame_gram_phases (x : Fin 6 → Vec3)
    (hu : ∀ i, (x i).normSq = 1)
    (hs : firstMoment (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 0)
    (hA : secondMoment (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
      (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    ∃ (σ : Equiv.Perm (Fin 6)) (a b ω : ℂ),
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ IsPrimitiveRoot ω 3 ∧
      ∀ (i j : Fin 6),
        let z : Fin 6 → ℂ := ![a, a * ω, a * ω ^ 2, b, b * ω, b * ω ^ 2]
        (x (σ i)).dot (x (σ j)) =
          2 * (if i = j then 1 else 0) - 1 / 3 - 2 / 3 * (z i * conj (z j)).re := by
  obtain ⟨z, hzunit, hzsum, hzsq, hzgram⟩ := exists_tightFrame_phases x hu hs hA
  obtain ⟨a, b, ω, ha, hb, hω, hlist⟩ := six_unit_phases_split z hzunit hzsum hzsq
  let p : Fin 6 → ℂ := ![a, a * ω, a * ω ^ 2, b, b * ω, b * ω ^ 2]
  have hp : List.ofFn p = [a, a * ω, a * ω ^ 2, b, b * ω, b * ω ^ 2] := by
    simp [p, List.ofFn_succ]
  rw [← hp] at hlist
  obtain ⟨σ, hσ⟩ := exists_relabel_of_multiset_eq hlist
  refine ⟨σ, a, b, ω, ha, hb, hω, fun i j ↦ ?_⟩
  change (x (σ i)).dot (x (σ j)) =
    2 * (if i = j then 1 else 0) - 1 / 3 - 2 / 3 * (p i * conj (p j)).re
  simpa only [hσ, σ.apply_eq_iff_eq] using hzgram (σ i) (σ j)

private lemma phase_pow_mod {ω : ℂ} (hω : ω ^ 3 = 1) (n : ℕ) :
    ω ^ n = ω ^ (n % 3) := by
  conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, hω, one_pow, mul_one]

private lemma phase_conj_pow {ω : ℂ} (hω : conj ω = ω ^ 2) (hpow : ω ^ 3 = 1)
    (a b : ℂ) (i j : ℕ) :
    (a * ω ^ i) * conj (b * ω ^ j) = (a * conj b) * ω ^ ((i + 2 * j) % 3) := by
  rw [map_mul, map_pow, hω, ← pow_mul, ← phase_pow_mod hpow, pow_add]
  ring

/-- Centered six-point unit tight frames have two orthonormal triples with
a cyclic cross block after relabeling. -/
theorem tightFrame_cyclic_gram (x : Fin 6 → Vec3)
    (hu : ∀ i, (x i).normSq = 1)
    (hs : firstMoment (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 0)
    (hA : secondMoment (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
      (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    ∃ (σ : Equiv.Perm (Fin 6)) (a b c : ℝ),
      a + b + c = 1 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧
      (fun i j ↦ (x (σ i)).dot (x (σ j))) =
        !![1, 0, 0, -a, -b, -c;
          0, 1, 0, -c, -a, -b;
          0, 0, 1, -b, -c, -a;
          -a, -c, -b, 1, 0, 0;
          -b, -a, -c, 0, 1, 0;
          -c, -b, -a, 0, 0, 1] := by
  obtain ⟨σ, u, v, ω, hu1, hv1, hω, hdot⟩ := tightFrame_gram_phases x hu hs hA
  have hω3 := hω.pow_eq_one
  have hnorm_pow : ‖ω‖ ^ 3 = (1 : ℝ) ^ 3 := by
    simpa [norm_pow] using congrArg norm hω3
  have hnormω : ‖ω‖ = 1 := (pow_left_inj₀ (norm_nonneg _) (by norm_num) (by decide)).mp hnorm_pow
  have hconj : conj ω = ω ^ 2 := by
    rw [← Complex.inv_eq_conj hnormω]
    apply inv_eq_of_mul_eq_one_right
    linear_combination hω3
  have hsω : ω ^ 2 + ω + 1 = 0 := by
    have h : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hω.ne_one (by decide)))
  have hωre₂ : (ω ^ 2).re = ω.re := by rw [← hconj, Complex.conj_re]
  have hωim₂ : (ω ^ 2).im = -ω.im := by rw [← hconj, Complex.conj_im]
  have hωre : ω.re = -1 / 2 := by
    have h := congrArg Complex.re hsω
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re, hωre₂] at h
    linarith only [h]
  have hωim_sq : ω.im ^ 2 = 3 / 4 := by
    have h := Complex.normSq_eq_norm_sq ω
    rw [hnormω, Complex.normSq_apply, hωre] at h
    nlinarith only [h]
  let m := u * conj v
  let a := 1 / 3 + 2 / 3 * m.re
  let b := 1 / 3 + 2 / 3 * (m * ω ^ 2).re
  let c := 1 / 3 + 2 / 3 * (m * ω).re
  have hm_norm : ‖m‖ = 1 := by simp [m, norm_mul, hu1, hv1]
  have hm_sq : m.re ^ 2 + m.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq m
    rw [hm_norm, Complex.normSq_apply] at h
    nlinarith only [h]
  refine ⟨σ, a, b, c, ?_, ?_, ?_⟩
  · simp only [a, b, c, Complex.mul_re, hωre₂, hωim₂, hωre]
    ring
  · simp only [a, b, c, Complex.mul_re, hωre₂, hωim₂, hωre]
    linear_combination (2 / 3) * hm_sq + (8 / 9 * m.im ^ 2) * hωim_sq
  let phase : Fin 6 → ℂ := ![u, u * ω, u * ω ^ 2, v, v * ω, v * ω ^ 2]
  let base : Fin 6 → ℂ := ![u, u, u, v, v, v]
  let exponent : Fin 6 → ℕ := ![0, 1, 2, 0, 1, 2]
  have hphase (i : Fin 6) : phase i = base i * ω ^ (exponent i) := by
    fin_cases i <;> simp [phase, base, exponent]
  have hu_conj : u * conj u = 1 := by rw [Complex.mul_conj', hu1]; norm_num
  have hv_conj : v * conj v = 1 := by rw [Complex.mul_conj', hv1]; norm_num
  have hreverse : v * conj u = conj m := by
    simp only [m, map_mul, Complex.conj_conj]
    ac_rfl
  have hnr0 : (conj m).re = m.re := Complex.conj_re m
  have hnr1 : (conj m * ω).re = (m * ω ^ 2).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, hωre₂, hωim₂]
    ring
  have hnr2 : (conj m * ω ^ 2).re = (m * ω).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, hωre₂, hωim₂]
    ring
  have hentry (i j : Fin 6) :
      (x (σ i)).dot (x (σ j)) =
        2 * (if i = j then 1 else 0) - 1 / 3 - 2 / 3 *
          ((base i * conj (base j)) * ω ^ ((exponent i + 2 * exponent j) % 3)).re := by
    have h : (x (σ i)).dot (x (σ j)) =
          2 * (if i = j then 1 else 0) - 1 / 3 - 2 / 3 * (phase i * conj (phase j)).re :=
      hdot i j
    rw [hphase i, hphase j, phase_conj_pow hconj hω3] at h
    exact h
  ext i j
  change (x (σ i)).dot (x (σ j)) = _
  rw [hentry]
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [base, exponent, hu_conj, hv_conj, hreverse, hnr0, hnr1, hnr2, hωre, hωre₂,
      ← show u * conj v = m from rfl]
  all_goals
    simp only [a, b, c, m, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      hωre₂, hωim₂, hωre]
    ring

end BaoFour
