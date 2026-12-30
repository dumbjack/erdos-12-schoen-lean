/-
Copyright 2026 Hong Haomiao (dumbjack).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Filter Set

namespace Erdos12

/--
A set `A` is "good" if it is infinite and there are no distinct `a,b,c` in `A`
such that `a ∣ (b+c)` and `b > a`, `c > a`.
-/
abbrev IsGood (A : Set ℕ) : Prop := A.Infinite ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ∣ b + c → a < b →
  a < c → b = c

section Helpers

open Complex Real

/-- Exponential sum associated to a finite set `S` of natural numbers. -/
private noncomputable def expSum (S : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))

/-- Centered exponential sum with integer shift `M`. -/
private noncomputable def centeredSum (S : Finset ℕ) (M : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))

/-- Derivative of the centered exponential sum. -/
private noncomputable def centeredSumDeriv (S : Finset ℕ) (M : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))

private lemma norm_centeredSum_eq (S : Finset ℕ) (M : ℕ) (t : ℝ) :
    ‖centeredSum S M t‖ = ‖expSum S t‖ := by
  have hfactor : centeredSum S M t =
      Complex.exp (-(2 * Real.pi * Complex.I * (M : ℂ) * (t : ℂ))) * expSum S t := by
    rw [centeredSum, expSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfactor, norm_mul]
  have h1 : ‖Complex.exp (-(2 * Real.pi * Complex.I * (M : ℂ) * (t : ℂ)))‖ = 1 := by
    have heq : -(2 * Real.pi * Complex.I * (M : ℂ) * (t : ℂ)) =
        ((-(2 * Real.pi * (M : ℝ) * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [h1, one_mul]

private lemma exp_two_pi_I_int (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  have heq : 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [heq, Complex.exp_int_mul_two_pi_mul_I]

private lemma centeredSum_periodic (S : Finset ℕ) (M : ℕ) :
    Function.Periodic (centeredSum S M) 1 := by
  intro t
  simp only [centeredSum]
  apply Finset.sum_congr rfl
  intro n _
  have hsplit : 2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * ((t + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ) +
      2 * Real.pi * Complex.I * (((n : ℤ) - (M : ℤ) : ℤ) : ℂ) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, exp_two_pi_I_int, mul_one]

private lemma centeredSumDeriv_periodic (S : Finset ℕ) (M : ℕ) :
    Function.Periodic (centeredSumDeriv S M) 1 := by
  intro t
  simp only [centeredSumDeriv]
  apply Finset.sum_congr rfl
  intro n _
  have hsplit : 2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * ((t + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ) +
      2 * Real.pi * Complex.I * (((n : ℤ) - (M : ℤ) : ℤ) : ℂ) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, exp_two_pi_I_int, mul_one]

private lemma hasDerivAt_centeredSum (S : Finset ℕ) (M : ℕ) (t : ℝ) :
    HasDerivAt (centeredSum S M) (centeredSumDeriv S M t) t := by
  unfold centeredSum centeredSumDeriv
  exact HasDerivAt.fun_sum (u := S)
    (A := fun n (x : ℝ) =>
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (x : ℂ)))
    (A' := fun n => (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ)))
    (x := t)
    (fun n _ => by
      set c : ℂ := 2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ)
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      simpa [mul_comm] using h1.cexp)

private lemma continuous_centeredSum (S : Finset ℕ) (M : ℕ) :
    Continuous (centeredSum S M) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_centeredSum S M t).continuousAt

private lemma continuous_centeredSumDeriv (S : Finset ℕ) (M : ℕ) :
    Continuous (centeredSumDeriv S M) := by
  unfold centeredSumDeriv
  fun_prop

private lemma hasDerivAt_norm_sq_centeredSum (S : Finset ℕ) (M : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => ‖centeredSum S M x‖ ^ 2)
      (2 * ((centeredSum S M t).re * (centeredSumDeriv S M t).re +
        (centeredSum S M t).im * (centeredSumDeriv S M t).im)) t := by
  have hf := hasDerivAt_centeredSum S M t
  have hre : HasDerivAt (fun x => (centeredSum S M x).re) (centeredSumDeriv S M t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun x => (centeredSum S M x).im) (centeredSumDeriv S M t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsq : (fun x : ℝ => ‖centeredSum S M x‖ ^ 2) =
      fun x => (centeredSum S M x).re ^ 2 + (centeredSum S M x).im ^ 2 := by
    ext x
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hsq]
  have hd := (hre.pow 2).add (him.pow 2)
  convert hd using 1
  ring

private lemma abs_deriv_norm_sq_le (z w : ℂ) :
    |2 * (z.re * w.re + z.im * w.im)| ≤ 2 * ‖z‖ * ‖w‖ := by
  rw [abs_le]
  have hcs : (z.re * w.re + z.im * w.im) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
  have hnn : 0 ≤ ‖z‖ * ‖w‖ := mul_nonneg (norm_nonneg z) (norm_nonneg w)
  have h1 : |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
    nlinarith [sq_abs (z.re * w.re + z.im * w.im), abs_nonneg (z.re * w.re + z.im * w.im)]
  rw [abs_le] at h1
  constructor <;> linarith

/-- Gallagher's 1D Sobolev bound on `[x - δ/2, x + δ/2]` using pointwise AM-GM. -/
private lemma gallagher_point_bound (S : Finset ℕ) (M : ℕ) {δ lam : ℝ}
    (hδ : 0 < δ) (hlam : 0 < lam) (x : ℝ) :
    ‖centeredSum S M x‖ ^ 2 ≤
      ∫ t in (x - δ / 2)..(x + δ / 2),
        ((1 / δ + lam) * ‖centeredSum S M t‖ ^ 2 + (1 / lam) * ‖centeredSumDeriv S M t‖ ^ 2) := by
  set g : ℝ → ℝ := fun t => ‖centeredSum S M t‖ ^ 2
  set g' : ℝ → ℝ := fun t =>
    2 * ((centeredSum S M t).re * (centeredSumDeriv S M t).re +
      (centeredSum S M t).im * (centeredSumDeriv S M t).im)
  set h : ℝ → ℝ := fun t =>
    lam * ‖centeredSum S M t‖ ^ 2 + (1 / lam) * ‖centeredSumDeriv S M t‖ ^ 2
  have hg_cont : Continuous g := (continuous_centeredSum S M).norm.pow 2
  have hh_cont : Continuous h :=
    (hg_cont.const_mul lam).add (((continuous_centeredSumDeriv S M).norm.pow 2).const_mul (1 / lam))
  have hg'_cont : Continuous g' := by
    have h1 := continuous_centeredSum S M
    have h2 := continuous_centeredSumDeriv S M
    fun_prop
  have hh_nonneg : ∀ u, 0 ≤ h u := fun u => by
    dsimp [h]
    positivity
  have habs_le : ∀ u, |g' u| ≤ h u := fun u => by
    have h1 := abs_deriv_norm_sq_le (centeredSum S M u) (centeredSumDeriv S M u)
    have hamgm : 2 * ‖centeredSum S M u‖ * ‖centeredSumDeriv S M u‖ ≤ h u := by
      dsimp [h]
      have hsq : 0 ≤ (Real.sqrt lam * ‖centeredSum S M u‖ -
          ‖centeredSumDeriv S M u‖ / Real.sqrt lam) ^ 2 := sq_nonneg _
      have hsl : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
      have hsl_ne : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
      have h1' : (Real.sqrt lam * ‖centeredSum S M u‖ -
          ‖centeredSumDeriv S M u‖ / Real.sqrt lam) ^ 2 =
          lam * ‖centeredSum S M u‖ ^ 2 + (1 / lam) * ‖centeredSumDeriv S M u‖ ^ 2 -
          2 * ‖centeredSum S M u‖ * ‖centeredSumDeriv S M u‖ := by
        field_simp [hsl_ne]
        rw [hsl]
        ring
      linarith
    exact h1.trans hamgm
  have hpoint : ∀ t ∈ Set.Icc (x - δ / 2) (x + δ / 2),
      g x ≤ g t + ∫ u in (x - δ / 2)..(x + δ / 2), h u := by
    intro t ht
    have hftc : ∫ u in t..x, g' u = g x - g t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ => hasDerivAt_norm_sq_centeredSum S M u)
        (hg'_cont.intervalIntegrable _ _)
    have hdiff : g x - g t ≤ ∫ u in (x - δ / 2)..(x + δ / 2), h u := by
      rw [← hftc]
      rcases le_total t x with htx | hxt
      · calc ∫ u in t..x, g' u
            ≤ ∫ u in t..x, h u :=
              intervalIntegral.integral_mono_on htx (hg'_cont.intervalIntegrable _ _)
                (hh_cont.intervalIntegrable _ _) (fun u _ => (le_abs_self _).trans (habs_le u))
          _ ≤ ∫ u in (x - δ / 2)..(x + δ / 2), h u := by
              have h1 : ∫ u in (x - δ / 2)..t, h u ≥ 0 :=
                intervalIntegral.integral_nonneg ht.1 (fun u _ => hh_nonneg u)
              have h2 : ∫ u in x..(x + δ / 2), h u ≥ 0 :=
                intervalIntegral.integral_nonneg (by linarith) (fun u _ => hh_nonneg u)
              have hadd1 := intervalIntegral.integral_add_adjacent_intervals
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - δ / 2) t)
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) t x)
              have hadd2 := intervalIntegral.integral_add_adjacent_intervals
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - δ / 2) x)
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) x (x + δ / 2))
              linarith
      · rw [intervalIntegral.integral_symm]
        calc -(∫ u in x..t, g' u)
            = ∫ u in x..t, (-g' u) := (intervalIntegral.integral_neg).symm
          _ ≤ ∫ u in x..t, h u :=
              intervalIntegral.integral_mono_on hxt (hg'_cont.neg.intervalIntegrable _ _)
                (hh_cont.intervalIntegrable _ _) (fun u _ => (neg_le_abs _).trans (habs_le u))
          _ ≤ ∫ u in (x - δ / 2)..(x + δ / 2), h u := by
              have h1 : ∫ u in (x - δ / 2)..x, h u ≥ 0 :=
                intervalIntegral.integral_nonneg (by linarith) (fun u _ => hh_nonneg u)
              have h2 : ∫ u in t..(x + δ / 2), h u ≥ 0 :=
                intervalIntegral.integral_nonneg ht.2 (fun u _ => hh_nonneg u)
              have hadd1 := intervalIntegral.integral_add_adjacent_intervals
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - δ / 2) x)
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) x t)
              have hadd2 := intervalIntegral.integral_add_adjacent_intervals
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - δ / 2) t)
                (hh_cont.intervalIntegrable (μ := MeasureTheory.volume) t (x + δ / 2))
              linarith
    linarith
  set I_h : ℝ := ∫ u in (x - δ / 2)..(x + δ / 2), h u
  have hab : x - δ / 2 ≤ x + δ / 2 := by linarith
  have hint_const : ∫ _t in (x - δ / 2)..(x + δ / 2), g x = δ * g x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hint_rhs : ∫ t in (x - δ / 2)..(x + δ / 2), (g t + I_h) =
      (∫ t in (x - δ / 2)..(x + δ / 2), g t) + δ * I_h := by
    rw [intervalIntegral.integral_add (hg_cont.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hmono : δ * g x ≤ (∫ t in (x - δ / 2)..(x + δ / 2), g t) + δ * I_h := by
    rw [← hint_const, ← hint_rhs]
    exact intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _)
      ((hg_cont.add continuous_const).intervalIntegrable _ _) hpoint
  have hdiv : g x ≤ (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), g t) + I_h := by
    have h1 := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hδ.le)
    have hδ_ne : δ ≠ 0 := hδ.ne'
    have h2 : δ⁻¹ * (δ * g x) = g x := by field_simp [hδ_ne]
    have h3 : δ⁻¹ * ((∫ t in (x - δ / 2)..(x + δ / 2), g t) + δ * I_h) =
        (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), g t) + I_h := by
      field_simp [hδ_ne]
    linarith
  have hcombine : (1 / δ) * (∫ t in (x - δ / 2)..(x + δ / 2), g t) + I_h =
      ∫ t in (x - δ / 2)..(x + δ / 2),
        ((1 / δ + lam) * ‖centeredSum S M t‖ ^ 2 + (1 / lam) * ‖centeredSumDeriv S M t‖ ^ 2) := by
    dsimp [I_h]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((hg_cont.const_mul (1 / δ)).intervalIntegrable _ _) (hh_cont.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [g, h]
    ring
  linarith

/-- Integral of `exp (2πi k t)` over `[0, 1]` vanishes for nonzero integer `k`. -/
private lemma integral_exp_two_pi_I_int (k : ℤ) (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) = 0 := by
  set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
  have hc : c ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hk'
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
        (Complex.exp (c * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        (Complex.exp (c * (t : ℂ)) * c) t := h1.cexp
    simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
  have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show c = 2 * Real.pi * Complex.I * (k : ℂ) from rfl, exp_two_pi_I_int k, sub_self]

/-- Parseval identity on `[0, 1]` for a trigonometric polynomial with integer frequencies. -/
private lemma parseval_unit_interval (S : Finset ℕ) (M : ℕ) (a : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..1,
      ‖∑ n ∈ S, a n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 =
      ∑ n ∈ S, ‖a n‖ ^ 2 := by
  have hexpand : ∀ t : ℝ,
      (‖∑ n ∈ S, a n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))‖ ^ 2 : ℝ) =
      (∑ n ∈ S, ∑ m ∈ S, a n * starRingEnd ℂ (a m) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ))).re := by
    intro t
    set u : ℕ → ℂ := fun n =>
      a n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))
    have h1 : (‖∑ n ∈ S, u n‖ ^ 2 : ℝ) = ((∑ n ∈ S, u n) * starRingEnd ℂ (∑ m ∈ S, u m)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [h1, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro n _
    apply Finset.sum_congr rfl; intro m _
    simp only [u, map_mul]
    have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (((m : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
    rw [hconj]
    calc a n * Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
          (starRingEnd ℂ (a m) * Complex.exp (-(2 * Real.pi * Complex.I * (((m : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ))))
        = a n * starRingEnd ℂ (a m) *
          (Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ)) *
           Complex.exp (-(2 * Real.pi * Complex.I * (((m : ℝ) - (M : ℝ) : ℝ) : ℂ) * (t : ℂ)))) := by ring
      _ = a n * starRingEnd ℂ (a m) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast; ring
  simp_rw [hexpand]
  have hre_int :
      (∫ t in (0 : ℝ)..1, (∑ n ∈ S, ∑ m ∈ S, a n * starRingEnd ℂ (a m) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ))).re) =
      (∫ t in (0 : ℝ)..1, (∑ n ∈ S, ∑ m ∈ S, a n * starRingEnd ℂ (a m) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)))).re := by
    have hcont : Continuous (fun t : ℝ => ∑ n ∈ S, ∑ m ∈ S, a n * starRingEnd ℂ (a m) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ))) := by
      fun_prop
    exact Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1)
  have hint_sum : ∀ (s : Finset ℕ) (F : ℕ → ℝ → ℂ),
      (∀ i ∈ s, Continuous (F i)) →
      ∫ t in (0 : ℝ)..1, ∑ i ∈ s, F i t = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, F i t := by
    intro s F hFc
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hcont_s : Continuous (fun t => ∑ j ∈ s, F j t) := by
        have hF' : ∀ j ∈ s, Continuous (F j) := fun j hj => hFc j (Finset.mem_insert_of_mem hj)
        fun_prop
      rw [intervalIntegral.integral_add
        ((hFc i (Finset.mem_insert_self i s)).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
        (hcont_s.intervalIntegrable (μ := MeasureTheory.volume) 0 1),
        ih (fun j hj => hFc j (Finset.mem_insert_of_mem hj))]
  rw [hre_int]
  have houter := hint_sum S
    (fun (n : ℕ) (t : ℝ) => ∑ m ∈ S, a n * starRingEnd ℂ (a m) *
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)))
    (fun n _ => by fun_prop)
  rw [houter, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hinner := hint_sum S
    (fun (m : ℕ) (t : ℝ) => a n * starRingEnd ℂ (a m) *
      Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)))
    (fun m _ => by fun_prop)
  rw [hinner, Complex.re_sum, Finset.sum_eq_single n]
  · simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      intervalIntegral.integral_const, sub_zero, one_smul]
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  · intro m _ hmn
    rw [intervalIntegral.integral_const_mul, integral_exp_two_pi_I_int ((n : ℤ) - (m : ℤ))
      (sub_ne_zero.mpr (by exact_mod_cast hmn.symm)), mul_zero, Complex.zero_re]
  · intro h; exact absurd hn h

/-- Summing integrals of a nonnegative continuous function over ordered non-overlapping subintervals. -/
private lemma sum_integral_disjoint_list {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_nn : ∀ t, 0 ≤ F t) (δ : ℝ) :
    ∀ (L : List ℝ) (A B : ℝ), A ≤ B →
      (∀ x ∈ L, A ≤ x - δ / 2 ∧ x + δ / 2 ≤ B) →
      L.Pairwise (fun x y => x + δ / 2 ≤ y - δ / 2) →
      (L.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), F t)).sum ≤ ∫ t in A..B, F t := by
  intro L
  induction L with
  | nil =>
    intro A B hAB _ _
    simp only [List.map_nil, List.sum_nil]
    exact intervalIntegral.integral_nonneg hAB (fun t _ => hF_nn t)
  | cons x xs ih =>
    intro A B _ hmem hpair
    rw [List.pairwise_cons] at hpair
    have hx := hmem x (List.mem_cons_self ..)
    have hxs_mem : ∀ y ∈ xs, x + δ / 2 ≤ y - δ / 2 ∧ y + δ / 2 ≤ B := fun y hy =>
      ⟨hpair.1 y hy, (hmem y (List.mem_cons_of_mem x hy)).2⟩
    have htail := ih (x + δ / 2) B hx.2 hxs_mem hpair.2
    have hleft_nn : 0 ≤ ∫ t in A..(x - δ / 2), F t :=
      intervalIntegral.integral_nonneg hx.1 (fun t _ => hF_nn t)
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) A (x - δ / 2))
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (x - δ / 2) (x + δ / 2))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) A (x + δ / 2))
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (x + δ / 2) B)
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- Summing `‖expSum S x‖ ^ 2` over a finite set of `δ`-separated points in `[0, 1)`. -/
private lemma large_sieve_inequality (S : Finset ℕ) (N : ℕ) (hN : 1 ≤ N)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) (pts : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hpts_range : ∀ x ∈ pts, 0 ≤ x ∧ x < 1)
    (hpts_sep : ∀ x ∈ pts, ∀ y ∈ pts, x ≠ y → ∀ m : ℤ, δ ≤ |x - y - (m : ℝ)|) :
    ∑ x ∈ pts, ‖expSum S x‖ ^ 2 ≤ (1 / δ + 4 * Real.pi * (N : ℝ)) * (S.card : ℝ) := by
  set M : ℕ := N / 2
  set lam : ℝ := 2 * Real.pi * (N : ℝ)
  have hlam : 0 < lam := by
    have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  set F : ℝ → ℝ := fun t =>
    (1 / δ + lam) * ‖centeredSum S M t‖ ^ 2 + (1 / lam) * ‖centeredSumDeriv S M t‖ ^ 2
  have hF_cont : Continuous F :=
    (((continuous_centeredSum S M).norm.pow 2).const_mul (1 / δ + lam)).add
      (((continuous_centeredSumDeriv S M).norm.pow 2).const_mul (1 / lam))
  have hF_nn : ∀ t, 0 ≤ F t := fun t => by dsimp [F]; positivity
  have hF_per : Function.Periodic F 1 := fun t => by
    dsimp [F]
    rw [centeredSum_periodic S M t, centeredSumDeriv_periodic S M t]
  -- Bound the sum by ∫_0^1 F t dt
  have hsum_le_int : ∑ x ∈ pts, ‖expSum S x‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, F t := by
    have hstep1 : ∑ x ∈ pts, ‖expSum S x‖ ^ 2 ≤
        ∑ x ∈ pts, ∫ t in (x - δ / 2)..(x + δ / 2), F t := by
      apply Finset.sum_le_sum
      intro x _
      rw [← norm_centeredSum_eq S M x]
      exact gallagher_point_bound S M hδ hlam x
    -- Sort pts into a strictly increasing list L
    set L : List ℝ := pts.sort (· ≤ ·)
    have hL_nodup : L.Nodup := pts.sort_nodup (· ≤ ·)
    have hL_sorted : L.Pairwise (· ≤ ·) := pts.pairwise_sort (· ≤ ·)
    have hL_mem : ∀ x, x ∈ L ↔ x ∈ pts := fun x => pts.mem_sort (· ≤ ·)
    have hsum_eq : ∑ x ∈ pts, ∫ t in (x - δ / 2)..(x + δ / 2), F t =
        (L.map (fun x => ∫ t in (x - δ / 2)..(x + δ / 2), F t)).sum := by
      have h1 : (L.toFinset) = pts := by
        ext x; simp [hL_mem]
      rw [← h1, List.sum_toFinset _ hL_nodup]
    rw [hsum_eq] at hstep1
    cases hL : L with
    | nil =>
      rw [hL] at hstep1
      simp only [List.map_nil, List.sum_nil] at hstep1
      exact hstep1.trans (intervalIntegral.integral_nonneg zero_le_one (fun t _ => hF_nn t))
    | cons x₀ xs =>
      have hx₀_mem : x₀ ∈ pts := (hL_mem x₀).mp (by rw [hL]; exact List.mem_cons_self ..)
      have hL_sep : L.Pairwise (fun x y => x + δ / 2 ≤ y - δ / 2) := by
        have hlt : L.Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem] at hL_sorted ⊢
          intro i j hi hj hij
          have hle := hL_sorted i j hi hj hij
          have hne : L[i] ≠ L[j] := fun heq => by
            have := (List.Nodup.getElem_inj_iff hL_nodup).mp heq
            omega
          exact lt_of_le_of_ne hle hne
        exact hlt.imp_of_mem fun {x y} hx hy hxy => by
          have hsep := hpts_sep x ((hL_mem x).mp hx) y ((hL_mem y).mp hy) (ne_of_lt hxy) 0
          simp only [Int.cast_zero, sub_zero] at hsep
          rw [abs_of_neg (sub_neg.mpr hxy)] at hsep
          linarith
      have hbounds : ∀ y ∈ L, x₀ - δ / 2 ≤ y - δ / 2 ∧ y + δ / 2 ≤ x₀ - δ / 2 + 1 := by
        intro y hy
        have hy_pts : y ∈ pts := (hL_mem y).mp hy
        by_cases hyx : y = x₀
        · subst hyx
          constructor <;> linarith
        · have hy_in_xs : y ∈ xs := by
            rw [hL] at hy
            exact (List.mem_cons.mp hy).resolve_left hyx
          have hx₀_le_y : x₀ ≤ y := by
            rw [hL, List.pairwise_cons] at hL_sorted
            exact hL_sorted.1 y hy_in_xs
          have hsep1 := hpts_sep y hy_pts x₀ hx₀_mem hyx 1
          simp only [Int.cast_one] at hsep1
          have hrange_x₀ := hpts_range x₀ hx₀_mem
          have hrange_y := hpts_range y hy_pts
          have hneg : y - x₀ - 1 < 0 := by linarith
          rw [abs_of_neg hneg] at hsep1
          constructor <;> linarith
      have hdisj := sum_integral_disjoint_list hF_cont hF_nn δ L (x₀ - δ / 2) (x₀ - δ / 2 + 1)
        (by linarith) hbounds hL_sep
      have hper_eq : ∫ t in (x₀ - δ / 2)..(x₀ - δ / 2 + 1), F t = ∫ t in (0 : ℝ)..1, F t := by
        have h1 := hF_per.intervalIntegral_add_eq (x₀ - δ / 2) 0
        simpa using h1
      linarith
  -- Compute ∫_0^1 F t dt via Parseval
  have hint_f : ∫ t in (0 : ℝ)..1, ‖centeredSum S M t‖ ^ 2 = (S.card : ℝ) := by
    have h := parseval_unit_interval S M (fun _ => 1)
    simpa [centeredSum] using h
  have hint_f' : ∫ t in (0 : ℝ)..1, ‖centeredSumDeriv S M t‖ ^ 2 ≤
      (2 * Real.pi * (N : ℝ)) ^ 2 * (S.card : ℝ) := by
    have h := parseval_unit_interval S M
      (fun n => 2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ))
    have heq : ∫ t in (0 : ℝ)..1, ‖centeredSumDeriv S M t‖ ^ 2 =
        ∑ n ∈ S, ‖(2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ))‖ ^ 2 := by
      simpa [centeredSumDeriv] using h
    rw [heq]
    calc ∑ n ∈ S, ‖(2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ))‖ ^ 2
        ≤ ∑ _n ∈ S, (2 * Real.pi * (N : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum
          intro n hn
          have hn_bounds := hS n hn
          have hnorm : ‖(2 * Real.pi * Complex.I * (((n : ℝ) - (M : ℝ) : ℝ) : ℂ))‖ =
              2 * Real.pi * |(n : ℝ) - (M : ℝ)| := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
          rw [hnorm]
          have hM_le : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N 2
          have habs : |(n : ℝ) - (M : ℝ)| ≤ (N : ℝ) := by
            rw [abs_le]
            have h1 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have h2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_bounds.2
            have h3 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
            constructor <;> linarith
          have hmul : 2 * Real.pi * |(n : ℝ) - (M : ℝ)| ≤ 2 * Real.pi * (N : ℝ) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
          have hnn1 : 0 ≤ 2 * Real.pi * |(n : ℝ) - (M : ℝ)| := by positivity
          nlinarith
      _ = (2 * Real.pi * (N : ℝ)) ^ 2 * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hint_F : ∫ t in (0 : ℝ)..1, F t ≤ (1 / δ + 4 * Real.pi * (N : ℝ)) * (S.card : ℝ) := by
    dsimp [F]
    have hc1 : Continuous (fun t : ℝ => (1 / δ + lam) * ‖centeredSum S M t‖ ^ 2) :=
      ((continuous_centeredSum S M).norm.pow 2).const_mul _
    have hc2 : Continuous (fun t : ℝ => (1 / lam) * ‖centeredSumDeriv S M t‖ ^ 2) :=
      ((continuous_centeredSumDeriv S M).norm.pow 2).const_mul _
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint_f]
    have h1 : (1 / lam) * ∫ t in (0 : ℝ)..1, ‖centeredSumDeriv S M t‖ ^ 2 ≤
        (1 / lam) * ((2 * Real.pi * (N : ℝ)) ^ 2 * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hint_f' (by positivity)
    have h2 : (1 / lam) * ((2 * Real.pi * (N : ℝ)) ^ 2 * (S.card : ℝ)) =
        (2 * Real.pi * (N : ℝ)) * (S.card : ℝ) := by
      have hlam_ne : lam ≠ 0 := hlam.ne'
      dsimp [lam] at hlam_ne ⊢
      field_simp [hlam_ne]
    dsimp [lam] at h1 ⊢
    linarith
  exact hsum_le_int.trans hint_F

/-- Orthogonality of `q`-th roots of unity: `∑_{r=0}^{q-1} exp(2πi k r / q)` equals `q` if `q ∣ k` and `0` otherwise. -/
private lemma sum_roots_of_unity (q : ℕ) (hq : 0 < q) (k : ℤ) :
    ∑ r ∈ Finset.range q,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((r : ℝ) / (q : ℝ) : ℂ)) =
      if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ))
  have hterm : ∀ r : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((r : ℝ) / (q : ℝ) : ℂ)) = ζ ^ r := by
    intro r
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨m, hm⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have heq : 2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ) =
          2 * Real.pi * Complex.I * (m : ℂ) := by
        rw [hm]; push_cast; field_simp [hq_ne]
      rw [heq, exp_two_pi_I_int m]
    simp [hζ1]
  · have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      rw [Complex.exp_eq_one_iff] at hζ1
      obtain ⟨m, hm⟩ := hζ1
      have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hkm : (k : ℂ) = (q : ℂ) * (m : ℂ) := by
        have h1 : (2 * Real.pi * Complex.I : ℂ) * ((k : ℂ) / (q : ℂ)) =
            (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by
          calc (2 * Real.pi * Complex.I : ℂ) * ((k : ℂ) / (q : ℂ))
              = 2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ) := by ring
            _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
            _ = (2 * Real.pi * Complex.I : ℂ) * (m : ℂ) := by ring
        have h2 : (k : ℂ) / (q : ℂ) = (m : ℂ) := mul_left_cancel₀ hpiI h1
        rw [mul_comm]
        exact (div_eq_iff hq_ne).mp h2
      have hkm_int : k = (q : ℤ) * m := by exact_mod_cast hkm
      exact hdvd ⟨m, hkm_int⟩
    have hζq : ζ ^ q = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have heq : (q : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ)) =
          2 * Real.pi * Complex.I * (k : ℂ) := by field_simp [hq_ne]
      rw [heq, exp_two_pi_I_int k]
    rw [geom_sum_eq hζ_ne, hζq, sub_self, zero_div]

/-- Discrete Parseval identity modulo `q` for `expSum S`. -/
private lemma discrete_parseval_mod (S : Finset ℕ) (q : ℕ) (hq : 0 < q) :
    ∑ r ∈ Finset.range q, ‖expSum S ((r : ℝ) / (q : ℝ))‖ ^ 2 =
      (q : ℝ) * ∑ h ∈ Finset.range q, ((S.filter (fun n => n % q = h)).card : ℝ) ^ 2 := by
  have hexpand : ∀ r : ℕ,
      (‖expSum S ((r : ℝ) / (q : ℝ))‖ ^ 2 : ℝ) =
      (∑ n ∈ S, ∑ m ∈ S,
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) *
          ((r : ℝ) / (q : ℝ) : ℂ))).re := by
    intro r
    have h1 : (‖expSum S ((r : ℝ) / (q : ℝ))‖ ^ 2 : ℝ) =
        (expSum S ((r : ℝ) / (q : ℝ)) * starRingEnd ℂ (expSum S ((r : ℝ) / (q : ℝ)))).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [h1, expSum, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro n _
    apply Finset.sum_congr rfl; intro m _
    have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((r : ℝ) / (q : ℝ) : ℝ) : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (((r : ℝ) / (q : ℝ) : ℝ) : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, map_natCast, Complex.conj_I, map_ofNat]
      ring
    rw [hconj, ← Complex.exp_add]
    congr 1
    push_cast; ring
  simp_rw [hexpand]
  rw [← Complex.re_sum]
  have hswap :
      ∑ r ∈ Finset.range q, ∑ n ∈ S, ∑ m ∈ S,
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) *
          ((r : ℝ) / (q : ℝ) : ℂ)) =
      ∑ n ∈ S, ∑ m ∈ S, ∑ r ∈ Finset.range q,
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) *
          ((r : ℝ) / (q : ℝ) : ℂ)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro n _
    rw [Finset.sum_comm]
  rw [hswap]
  simp_rw [sum_roots_of_unity q hq]
  have hdvd_iff : ∀ n m : ℕ, ((q : ℤ) ∣ (n : ℤ) - (m : ℤ)) ↔ n % q = m % q := by
    intro n m
    rw [show (n : ℤ) - (m : ℤ) = -((m : ℤ) - (n : ℤ)) by ring, dvd_neg,
      ← Int.modEq_iff_dvd, Int.natCast_modEq_iff, Nat.ModEq, eq_comm]
  have hcount :
      (∑ n ∈ S, ∑ m ∈ S, if (q : ℤ) ∣ (n : ℤ) - (m : ℤ) then (q : ℂ) else 0).re =
      (q : ℝ) * ∑ h ∈ Finset.range q, ((S.filter (fun n => n % q = h)).card : ℝ) ^ 2 := by
    simp_rw [hdvd_iff]
    rw [Complex.re_sum]
    have hre : ∀ n ∈ S, (∑ m ∈ S, if n % q = m % q then (q : ℂ) else 0).re =
        (q : ℝ) * ((S.filter (fun m => m % q = n % q)).card : ℝ) := by
      intro n _
      rw [Complex.re_sum]
      have hite : ∀ m ∈ S, (if n % q = m % q then (q : ℂ) else 0).re =
          if m % q = n % q then (q : ℝ) else 0 := by
        intro m _
        by_cases h : m % q = n % q
        · simp [h]
        · simp [h, Ne.symm h]
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hre, ← Finset.mul_sum]
    congr 1
    have hpart : S = (Finset.range q).biUnion (fun h => S.filter (fun n => n % q = h)) := by
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hn; exact ⟨n % q, Nat.mod_lt n hq, hn, rfl⟩
      · rintro ⟨_, _, hn, _⟩; exact hn
    have hsum_part : ∑ n ∈ S, ((S.filter (fun m => m % q = n % q)).card : ℝ) =
        ∑ n ∈ (Finset.range q).biUnion (fun h => S.filter (fun n => n % q = h)),
          ((S.filter (fun m => m % q = n % q)).card : ℝ) := by
      rw [← hpart]
    rw [hsum_part, Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro h _
      have hconst : ∀ n ∈ S.filter (fun n => n % q = h),
          ((S.filter (fun m => m % q = n % q)).card : ℝ) =
          ((S.filter (fun m => m % q = h)).card : ℝ) := by
        intro n hn
        have hn' : n % q = h := (Finset.mem_filter.mp hn).2
        simp [hn']
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, sq]
    · intro h₁ _ h₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      exact hne ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
  exact hcount

/-- If `S` uses at most `q / 2` residue classes modulo `q`, then the nonzero harmonic energy is at least `|S|^2`. -/
private lemma nonzero_harmonics_ge_sq (S : Finset ℕ) (q : ℕ) (hq : 2 ≤ q)
    (hres : 2 * ((Finset.range q).filter (fun h => ∃ n ∈ S, n % q = h)).card ≤ q) :
    (S.card : ℝ) ^ 2 ≤
      ∑ r ∈ Finset.Ico 1 q, ‖expSum S ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
  have hq_pos : 0 < q := by omega
  set T : Finset ℕ := (Finset.range q).filter (fun h => ∃ n ∈ S, n % q = h)
  -- Partition sum: S.card = ∑ h ∈ T, (S.filter (· % q = h)).card
  have hsum_card : (S.card : ℝ) = ∑ h ∈ T, ((S.filter (fun n => n % q = h)).card : ℝ) := by
    have hnat : S.card = ∑ h ∈ T, (S.filter (fun n => n % q = h)).card := by
      have hpart : S = T.biUnion (fun h => S.filter (fun n => n % q = h)) := by
        ext n
        simp only [T, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
        constructor
        · intro hn; exact ⟨n % q, ⟨Nat.mod_lt n hq_pos, n, hn, rfl⟩, hn, rfl⟩
        · rintro ⟨_, _, hn, _⟩; exact hn
      conv_lhs => rw [hpart]
      rw [Finset.card_biUnion]
      intro h₁ _ h₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      exact hne ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
    exact_mod_cast hnat
  -- Cauchy-Schwarz: S.card^2 ≤ T.card * ∑ h ∈ T, count(h)^2
  have hcs : (S.card : ℝ) ^ 2 ≤
      (T.card : ℝ) * ∑ h ∈ T, ((S.filter (fun n => n % q = h)).card : ℝ) ^ 2 := by
    rw [hsum_card]
    exact sq_sum_le_card_mul_sum_sq
  have hT_sub : ∑ h ∈ T, ((S.filter (fun n => n % q = h)).card : ℝ) ^ 2 ≤
      ∑ h ∈ Finset.range q, ((S.filter (fun n => n % q = h)).card : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have h2T : 2 * (T.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hres
  have h2sq : 2 * (S.card : ℝ) ^ 2 ≤
      (q : ℝ) * ∑ h ∈ Finset.range q, ((S.filter (fun n => n % q = h)).card : ℝ) ^ 2 := by
    have hnn : 0 ≤ ∑ h ∈ Finset.range q, ((S.filter (fun n => n % q = h)).card : ℝ) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith
  have hparseval := discrete_parseval_mod S q hq_pos
  have hsplit : ∑ r ∈ Finset.range q, ‖expSum S ((r : ℝ) / (q : ℝ))‖ ^ 2 =
      ‖expSum S ((0 : ℝ) / (q : ℝ))‖ ^ 2 +
      ∑ r ∈ Finset.Ico 1 q, ‖expSum S ((r : ℝ) / (q : ℝ))‖ ^ 2 := by
    have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp
  have hzero : ‖expSum S ((0 : ℝ) / (q : ℝ))‖ ^ 2 = (S.card : ℝ) ^ 2 := by
    simp [expSum]
  linarith

/-- Modular residue-avoidance for `IsGood` + pairwise coprime: elements of `S ⊆ A ∩ (a, ∞)` occupy at most `a/2` residues mod `a`. -/
private lemma good_coprime_residues_le_half {A : Set ℕ} (hA : IsGood A)
    (hA' : A.Pairwise Nat.Coprime) {a : ℕ} (ha : a ∈ A) (ha2 : 2 ≤ a)
    (S : Finset ℕ) (hS_sub : ∀ n ∈ S, n ∈ A ∧ a < n) :
    2 * ((Finset.range a).filter (fun h => ∃ n ∈ S, n % a = h)).card ≤ a := by
  set T : Finset ℕ := (Finset.range a).filter (fun h => ∃ n ∈ S, n % a = h)
  -- 0 ∉ T
  have h0_not_mem : 0 ∉ T := by
    intro h0
    obtain ⟨_, n, hnS, hmod⟩ := Finset.mem_filter.mp h0
    obtain ⟨hnA, han⟩ := hS_sub n hnS
    have hcop : Nat.Coprime a n := hA' ha hnA (ne_of_lt han)
    have hdvd : a ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have h1 : a ∣ Nat.gcd a n := Nat.dvd_gcd dvd_rfl hdvd
    rw [hcop.gcd_eq_one] at h1
    have := Nat.le_of_dvd one_pos h1
    omega
  -- If h ∈ T, then (a - h) ∉ T (unless 2 * h = a, which we handle separately)
  have hdisj_pair : ∀ h ∈ T, a - h ∈ T → 2 * h = a := by
    intro h hh hcomp
    obtain ⟨h_lt, b, hbS, hb_mod⟩ := Finset.mem_filter.mp hh
    have h_lt' : h < a := Finset.mem_range.mp h_lt
    obtain ⟨_, c, hcS, hc_mod⟩ := Finset.mem_filter.mp hcomp
    obtain ⟨hbA, hab⟩ := hS_sub b hbS
    obtain ⟨hcA, hac⟩ := hS_sub c hcS
    have h_pos : 0 < h := by
      by_contra h0
      have : h = 0 := by omega
      subst this; exact h0_not_mem hh
    have hdvd : a ∣ b + c := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hb_mod, hc_mod]
      have : h + (a - h) = a := by omega
      rw [this, Nat.mod_self]
    have hbc : b = c := hA.2 a ha b hbA c hcA hdvd hab hac
    subst hbc
    rw [hb_mod] at hc_mod
    omega
  -- Map T \ {a/2} disjointly into (Finset.range a) \ T via h ↦ a - h, and 0 ∉ T!
  -- Actually even cleaner: T ⊆ Ico 1 a, and the map f(h) = a - h maps T into Ico 1 a.
  -- T ∩ (T.image (a - ·)) has size ≤ 1 (at most {a/2} when Even a).
  set T' : Finset ℕ := T.image (fun h => a - h)
  have hT_sub : T ⊆ Finset.Ico 1 a := by
    intro h hh
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
    have hne0 : h ≠ 0 := fun h0 => h0_not_mem (h0 ▸ hh)
    exact Finset.mem_Ico.mpr ⟨by omega, hlt⟩
  have hT'_sub : T' ⊆ Finset.Ico 1 a := by
    intro y hy
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
    have hh_ico := Finset.mem_Ico.mp (hT_sub hh)
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hT'_card : T'.card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    dsimp only at hxy
    have hx' := Finset.mem_Ico.mp (hT_sub hx)
    have hy' := Finset.mem_Ico.mp (hT_sub hy)
    omega
  have hinter_card : (T ∩ T').card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    obtain ⟨hxT, hxT'⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyT, hyT'⟩ := Finset.mem_inter.mp hy
    obtain ⟨u, huT, hux⟩ := Finset.mem_image.mp hxT'
    obtain ⟨v, hvT, hvy⟩ := Finset.mem_image.mp hyT'
    have hx_ico := Finset.mem_Ico.mp (hT_sub hxT)
    have hu_ico := Finset.mem_Ico.mp (hT_sub huT)
    have hy_ico := Finset.mem_Ico.mp (hT_sub hyT)
    have hv_ico := Finset.mem_Ico.mp (hT_sub hvT)
    have hxu : a - x = u := by omega
    have hyv : a - y = v := by omega
    have h2x := hdisj_pair x hxT (hxu ▸ huT)
    have h2y := hdisj_pair y hyT (hyv ▸ hvT)
    omega
  have hunion_sub : T ∪ T' ⊆ Finset.Ico 1 a := Finset.union_subset hT_sub hT'_sub
  have hunion_card : (T ∪ T').card ≤ a - 1 := by
    calc (T ∪ T').card ≤ (Finset.Ico 1 a).card := Finset.card_le_card hunion_sub
      _ = a - 1 := Nat.card_Ico 1 a
  have hinc := Finset.card_union_add_card_inter T T'
  omega

/-- Farey separation and disjointness for pairwise coprime moduli `q ∈ 𝒬` with `2 ≤ q ≤ Q`. -/
private lemma coprime_farey_sep (S 𝒬 : Finset ℕ) (Q : ℕ) (hQ : 2 ≤ Q)
    (h𝒬_bounds : ∀ q ∈ 𝒬, 2 ≤ q ∧ q ≤ Q)
    (h𝒬_cop : (𝒬 : Set ℕ).Pairwise Nat.Coprime) :
    let pts : Finset ℝ :=
      𝒬.biUnion (fun q => (Finset.Ico 1 q).image (fun r : ℕ => (r : ℝ) / (q : ℝ)))
    (∀ x ∈ pts, 0 ≤ x ∧ x < 1) ∧
    (∀ x ∈ pts, ∀ y ∈ pts, x ≠ y → ∀ m : ℤ, (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |x - y - (m : ℝ)|) ∧
    (∑ q ∈ 𝒬, ∑ r ∈ Finset.Ico 1 q, ‖expSum S ((r : ℝ) / (q : ℝ))‖ ^ 2 =
      ∑ x ∈ pts, ‖expSum S x‖ ^ 2) := by
  intro pts
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  -- Helper: if r1/q1 = r2/q2 with q1, q2 ∈ 𝒬 and 1 ≤ r_i < q_i, then q1 = q2 and r1 = r2.
  have hrat_inj : ∀ q₁ ∈ 𝒬, ∀ r₁ ∈ Finset.Ico 1 q₁, ∀ q₂ ∈ 𝒬, ∀ r₂ ∈ Finset.Ico 1 q₂,
      (r₁ : ℝ) / (q₁ : ℝ) = (r₂ : ℝ) / (q₂ : ℝ) → q₁ = q₂ ∧ r₁ = r₂ := by
    intro q₁ hq₁ r₁ hr₁ q₂ hq₂ r₂ hr₂ heq
    have hq₁_pos : 0 < q₁ := by have := (h𝒬_bounds q₁ hq₁).1; omega
    have hq₂_pos : 0 < q₂ := by have := (h𝒬_bounds q₂ hq₂).1; omega
    have hr₁' := Finset.mem_Ico.mp hr₁
    have hr₂' := Finset.mem_Ico.mp hr₂
    have hcross_real : (r₁ : ℝ) * (q₂ : ℝ) = (r₂ : ℝ) * (q₁ : ℝ) := by
      have h1 : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₁_pos.ne'
      have h2 : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂_pos.ne'
      field_simp [h1, h2] at heq
      linarith
    have hcross : r₁ * q₂ = r₂ * q₁ := by exact_mod_cast hcross_real
    by_cases hqeq : q₁ = q₂
    · subst hqeq
      have : r₁ = r₂ := Nat.eq_of_mul_eq_mul_right hq₁_pos hcross
      exact ⟨rfl, this⟩
    · have hcop : Nat.Coprime q₁ q₂ := h𝒬_cop hq₁ hq₂ hqeq
      have hdvd : q₁ ∣ r₁ * q₂ := ⟨r₂, by linarith⟩
      have hdvd1 : q₁ ∣ r₁ := hcop.dvd_of_dvd_mul_right hdvd
      have hle := Nat.le_of_dvd (by omega : 0 < r₁) hdvd1
      omega
  refine ⟨?_, ?_, ?_⟩
  · -- Range [0, 1)
    intro x hx
    obtain ⟨q, hq, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx'
    have hr' := Finset.mem_Ico.mp hr
    have hq_pos : (0 : ℝ) < (q : ℝ) := by have := (h𝒬_bounds q hq).1; exact_mod_cast (by omega : 0 < q)
    constructor
    · positivity
    · rw [div_lt_one hq_pos]
      exact_mod_cast hr'.2
  · -- Farey separation ≥ 1 / Q^2
    intro x hx y hy hxy m
    obtain ⟨q₁, hq₁, hx'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨q₂, hq₂, hy'⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hy'
    have hq₁_b := h𝒬_bounds q₁ hq₁
    have hq₂_b := h𝒬_bounds q₂ hq₂
    have hr₁' := Finset.mem_Ico.mp hr₁
    have hr₂' := Finset.mem_Ico.mp hr₂
    have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : 0 < q₁)
    have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : 0 < q₂)
    -- Numerator as integer: num = r₁ * q₂ - r₂ * q₁ - m * q₁ * q₂
    set num : ℤ := (r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ) - m * (q₁ : ℤ) * (q₂ : ℤ)
    have hnum_ne : num ≠ 0 := by
      intro h0
      by_cases hqeq : q₁ = q₂
      · subst hqeq
        have hdiv : (q₁ : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) := by
          refine ⟨m, ?_⟩
          have : ((r₁ : ℤ) - (r₂ : ℤ) - m * (q₁ : ℤ)) * (q₁ : ℤ) = 0 := by
            dsimp [num] at h0; linarith
          have hq₁_z : (q₁ : ℤ) ≠ 0 := by omega
          have h2 : (r₁ : ℤ) - (r₂ : ℤ) - m * (q₁ : ℤ) = 0 :=
            (mul_eq_zero.mp this).resolve_right hq₁_z
          linarith
        -- Wait: |r₁ - r₂| < q₁, so q₁ ∣ (r₁ - r₂) implies r₁ = r₂, contradicting hxy!
        obtain ⟨k, hk⟩ := hdiv
        have hreq : r₁ = r₂ := by
          by_cases hk0 : k = 0
          · subst hk0; omega
          · have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
            have hq1_le : (q₁ : ℤ) ≤ |(r₁ : ℤ) - (r₂ : ℤ)| := by
              rw [hk, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (q₁ : ℤ))]
              nlinarith
            have hlt : |(r₁ : ℤ) - (r₂ : ℤ)| < (q₁ : ℤ) := by
              rw [abs_lt]; constructor <;> omega
            omega
        subst hreq
        exact hxy rfl
      · have hcop : Nat.Coprime q₁ q₂ := h𝒬_cop hq₁ hq₂ hqeq
        have hdvd_z : (q₁ : ℤ) ∣ (r₁ : ℤ) * (q₂ : ℤ) := by
          refine ⟨(r₂ : ℤ) + m * (q₂ : ℤ), ?_⟩
          dsimp [num] at h0; linarith
        have hdvd_n : q₁ ∣ r₁ * q₂ := by exact_mod_cast hdvd_z
        have hdvd1 : q₁ ∣ r₁ := hcop.dvd_of_dvd_mul_right hdvd_n
        have hle := Nat.le_of_dvd (by omega : 0 < r₁) hdvd1
        omega
    have hnum_abs : (1 : ℝ) ≤ |(num : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
      exact_mod_cast h1
    have hfrac : (r₁ : ℝ) / (q₁ : ℝ) - (r₂ : ℝ) / (q₂ : ℝ) - (m : ℝ) =
        (num : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
      dsimp [num]
      push_cast
      field_simp [hq₁_pos.ne', hq₂_pos.ne']
    rw [hfrac, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
    have hprod_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have h1 : (q₁ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₁_b.2
      have h2 : (q₂ : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hq₂_b.2
      nlinarith
    calc (1 : ℝ) / (Q : ℝ) ^ 2
        ≤ (1 : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hq₁_pos hq₂_pos) hprod_le
      _ ≤ |(num : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) :=
          div_le_div_of_nonneg_right hnum_abs (mul_pos hq₁_pos hq₂_pos).le
  · -- Sum equality (disjointness of biUnion and injectivity of image)
    symm
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.sum_image]
      intro r₁ hr₁ r₂ hr₂ heq
      exact (hrat_inj q hq r₁ hr₁ q hq r₂ hr₂ heq).2
    · intro q₁ hq₁ q₂ hq₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨r₂, hr₂, heq⟩ := Finset.mem_image.mp hx₂
      exact hne (hrat_inj q₁ hq₁ r₁ hr₁ q₂ hq₂ r₂ hr₂ heq.symm).1

/--
Combined pairwise-coprime large sieve bound for `S ⊆ Icc 1 N` and pairwise coprime moduli `𝒬 ⊆ Icc 2 Q`
where `S` occupies at most `q/2` residue classes mod each `q ∈ 𝒬`.
-/
private lemma pairwise_coprime_sieve_bound (S 𝒬 : Finset ℕ) (N Q : ℕ)
    (hN : 1 ≤ N) (hQ : 2 ≤ Q)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N)
    (h𝒬_bounds : ∀ q ∈ 𝒬, 2 ≤ q ∧ q ≤ Q)
    (h𝒬_cop : (𝒬 : Set ℕ).Pairwise Nat.Coprime)
    (hres : ∀ q ∈ 𝒬, 2 * ((Finset.range q).filter (fun h => ∃ n ∈ S, n % q = h)).card ≤ q) :
    (𝒬.card : ℝ) * (S.card : ℝ) ^ 2 ≤ ((Q : ℝ) ^ 2 + 4 * Real.pi * (N : ℝ)) * (S.card : ℝ) := by
  obtain ⟨hrange, hsep, hsum_eq⟩ := coprime_farey_sep S 𝒬 Q hQ h𝒬_bounds h𝒬_cop
  set pts : Finset ℝ :=
    𝒬.biUnion (fun q => (Finset.Ico 1 q).image (fun r : ℕ => (r : ℝ) / (q : ℝ)))
  have hlower : (𝒬.card : ℝ) * (S.card : ℝ) ^ 2 ≤ ∑ x ∈ pts, ‖expSum S x‖ ^ 2 := by
    rw [← hsum_eq]
    calc (𝒬.card : ℝ) * (S.card : ℝ) ^ 2
        = ∑ _q ∈ 𝒬, (S.card : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ 𝒬, ∑ r ∈ Finset.Ico 1 q, ‖expSum S ((r : ℝ) / (q : ℝ))‖ ^ 2 :=
          Finset.sum_le_sum fun q hq => nonzero_harmonics_ge_sq S q (h𝒬_bounds q hq).1 (hres q hq)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hδ_pos : (0 : ℝ) < (1 : ℝ) / (Q : ℝ) ^ 2 := by positivity
  have hδ_le1 : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
    nlinarith
  have hupper := large_sieve_inequality S N hN hS pts hδ_pos hδ_le1 hrange hsep
  have hinv : (1 : ℝ) / ((1 : ℝ) / (Q : ℝ) ^ 2) = (Q : ℝ) ^ 2 := by
    field_simp [hQ_pos.ne']
  rw [hinv] at hupper
  exact hlower.trans hupper

end Helpers

/--
Let $A$ be a set of natural numbers with the property that there are no distinct $a,b,c \in A$ such
that $a \mid (b+c)$ and $b,c > a$. If all elements in $A$ are pairwise coprime then
$$\lvert A\cap\{1,\ldots,N\}\rvert \ll N^{2/3}$$
for infinitely many $N$.
-/
theorem erdos_12.variants.schoen (A : Set ℕ) (hA : IsGood A) (hA' : A.Pairwise Nat.Coprime) :
    ∃ C > (0 : ℝ), {N : ℕ | (A ∩ Icc 1 N).ncard ≤ C * (N : ℝ) ^ (2 / 3 : ℝ)}.Infinite := by
  refine ⟨100, by norm_num, ?_⟩
  by_contra hfin
  rw [Set.not_infinite] at hfin
  -- Since the set of good N is finite, there exists N₀ such that for all N ≥ N₀,
  -- (A ∩ Icc 1 N).ncard > 100 * N^(2/3).
  have hbdd : BddAbove {N : ℕ | ((A ∩ Icc 1 N).ncard : ℝ) ≤ 100 * (N : ℝ) ^ (2 / 3 : ℝ)} :=
    hfin.bddAbove
  obtain ⟨M₀, hM₀⟩ := hbdd
  set Q : ℕ := max (M₀ + 1) 1000
  have hQ_ge : M₀ < Q := lt_of_lt_of_le (Nat.lt_succ_self M₀) (le_max_left _ _)
  have hQ_1000 : 1000 ≤ Q := le_max_right _ _
  set N : ℕ := Q ^ 2
  have hN_gt : M₀ < N := by dsimp [N]; nlinarith
  have hcount_Q : 100 * (Q : ℝ) ^ (2 / 3 : ℝ) < ((A ∩ Icc 1 Q).ncard : ℝ) := by
    by_contra hle
    push Not at hle
    have hmem : Q ∈ {N : ℕ | ((A ∩ Icc 1 N).ncard : ℝ) ≤ 100 * (N : ℝ) ^ (2 / 3 : ℝ)} := hle
    have := hM₀ hmem
    omega
  have hcount_N : 100 * (N : ℝ) ^ (2 / 3 : ℝ) < ((A ∩ Icc 1 N).ncard : ℝ) := by
    by_contra hle
    push Not at hle
    have hmem : N ∈ {N : ℕ | ((A ∩ Icc 1 N).ncard : ℝ) ≤ 100 * (N : ℝ) ^ (2 / 3 : ℝ)} := hle
    have := hM₀ hmem
    omega
  -- Convert finite sets A ∩ Icc 2 Q and A ∩ Ioc Q N to Finsets
  classical
  set 𝒬 : Finset ℕ := (Finset.Icc 2 Q).filter (· ∈ A)
  set S : Finset ℕ := (Finset.Ioc Q N).filter (· ∈ A)
  have h𝒬_card_ge : (A ∩ Icc 1 Q).ncard ≤ 𝒬.card + 1 := by
    have hsub : A ∩ Icc 1 Q ⊆ (𝒬 : Set ℕ) ∪ {1} := by
      intro x ⟨hxA, hx1, hxQ⟩
      by_cases h1 : x = 1
      · exact Or.inr h1
      · left
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, hxQ⟩, hxA⟩
    have hfin_rhs : ((𝒬 : Set ℕ) ∪ {1}).Finite := (𝒬.finite_toSet).union (Set.finite_singleton 1)
    calc (A ∩ Icc 1 Q).ncard
        ≤ ((𝒬 : Set ℕ) ∪ {1}).ncard := Set.ncard_le_ncard hsub hfin_rhs
      _ ≤ (𝒬 : Set ℕ).ncard + ({1} : Set ℕ).ncard :=
          Set.ncard_union_le (𝒬 : Set ℕ) {1}
      _ = 𝒬.card + 1 := by rw [Set.ncard_coe_finset, Set.ncard_singleton]
  have hS_card_ge : (A ∩ Icc 1 N).ncard ≤ S.card + Q := by
    have hsub : A ∩ Icc 1 N ⊆ (S : Set ℕ) ∪ (Finset.Icc 1 Q : Set ℕ) := by
      intro x ⟨hxA, hx1, hxN⟩
      by_cases hxQ : x ≤ Q
      · right
        rw [Finset.mem_coe, Finset.mem_Icc]
        exact ⟨hx1, hxQ⟩
      · left
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨by omega, hxN⟩, hxA⟩
    have hfin_rhs : ((S : Set ℕ) ∪ (Finset.Icc 1 Q : Set ℕ)).Finite :=
      S.finite_toSet.union (Finset.Icc 1 Q).finite_toSet
    calc (A ∩ Icc 1 N).ncard
        ≤ ((S : Set ℕ) ∪ (Finset.Icc 1 Q : Set ℕ)).ncard := Set.ncard_le_ncard hsub hfin_rhs
      _ ≤ (S : Set ℕ).ncard + (Finset.Icc 1 Q : Set ℕ).ncard :=
          Set.ncard_union_le _ _
      _ = S.card + Q := by rw [Set.ncard_coe_finset, Set.ncard_coe_finset, Nat.card_Icc]; omega
  -- Apply pairwise_coprime_sieve_bound
  have hsieve := pairwise_coprime_sieve_bound S 𝒬 N Q (by nlinarith) (by omega)
    (fun n hn => by
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1)
      exact ⟨by omega, h1.2⟩)
    (fun q hq => Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1)
    (fun q₁ hq₁ q₂ hq₂ hne =>
      hA' (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2 hne)
    (fun q hq => by
      have hq_mem := Finset.mem_filter.mp hq
      have hq_icc := Finset.mem_Icc.mp hq_mem.1
      exact good_coprime_residues_le_half hA hA' hq_mem.2 hq_icc.1 S
        (fun n hn => by
          have hn_mem := Finset.mem_filter.mp hn
          have hn_ioc := Finset.mem_Ioc.mp hn_mem.1
          exact ⟨hn_mem.2, by omega⟩))
  -- Lower bounds on 𝒬.card and S.card
  have hQ_real : (1000 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_1000
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hQ_rpow_ge : (100 : ℝ) ≤ (Q : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : (1000 : ℝ) ^ (2 / 3 : ℝ) ≤ (Q : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hQ_real (by norm_num)
    have h2 : (100 : ℝ) = (1000 : ℝ) ^ (2 / 3 : ℝ) := by
      have h10 : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    linarith
  have h𝒬_lb : 90 * (Q : ℝ) ^ (2 / 3 : ℝ) ≤ (𝒬.card : ℝ) := by
    have hcast : ((A ∩ Icc 1 Q).ncard : ℝ) ≤ (𝒬.card : ℝ) + 1 := by exact_mod_cast h𝒬_card_ge
    linarith
  have hN_rpow : (N : ℝ) ^ (2 / 3 : ℝ) = (Q : ℝ) ^ (4 / 3 : ℝ) := by
    have hN_eq : (N : ℝ) = (Q : ℝ) ^ (2 : ℝ) := by
      dsimp [N]; push_cast; rw [Real.rpow_two]
    rw [hN_eq, ← Real.rpow_mul hQ_pos.le]
    norm_num
  have hQ_le_rpow : (Q : ℝ) ≤ (Q : ℝ) ^ (4 / 3 : ℝ) := by
    calc (Q : ℝ) = (Q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (Q : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hS_lb : 90 * (Q : ℝ) ^ (4 / 3 : ℝ) ≤ (S.card : ℝ) := by
    have hcast : ((A ∩ Icc 1 N).ncard : ℝ) ≤ (S.card : ℝ) + (Q : ℝ) := by exact_mod_cast hS_card_ge
    rw [hN_rpow] at hcount_N
    linarith
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have h1 : (0 : ℝ) < (Q : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hQ_pos _
    linarith
  -- Cancel S.card from hsieve: 𝒬.card * S.card ≤ Q^2 + 4π Q^2
  have hcancel : (𝒬.card : ℝ) * (S.card : ℝ) ≤ (Q : ℝ) ^ 2 + 4 * Real.pi * (N : ℝ) := by
    nlinarith
  -- Compare LHS ≥ 8100 * Q^2 vs RHS ≤ 15 * Q^2
  have hprod_lb : 8100 * (Q : ℝ) ^ 2 ≤ (𝒬.card : ℝ) * (S.card : ℝ) := by
    have hrpow_mul : (Q : ℝ) ^ (2 / 3 : ℝ) * (Q : ℝ) ^ (4 / 3 : ℝ) = (Q : ℝ) ^ 2 := by
      rw [← Real.rpow_add hQ_pos]
      norm_num
    have h1 : (90 * (Q : ℝ) ^ (2 / 3 : ℝ)) * (90 * (Q : ℝ) ^ (4 / 3 : ℝ)) ≤
        (𝒬.card : ℝ) * (S.card : ℝ) :=
      mul_le_mul h𝒬_lb hS_lb (by positivity) (by positivity)
    linarith
  have hN_cast : (N : ℝ) = (Q : ℝ) ^ 2 := by dsimp [N]; push_cast; ring
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  rw [hN_cast] at hcancel
  nlinarith [sq_pos_of_pos hQ_pos]

end Erdos12
