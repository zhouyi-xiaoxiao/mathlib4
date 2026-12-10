/-
Copyright (c) 2026 Xiaoxiao Zhouyi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiaoxiao Zhouyi
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Parseval identity for the real sine system

This file derives the real sine-series Parseval identity from Parseval's identity for Fourier
coefficients on an additive circle (`AddCircle.hasSum_sq_fourierCoeffOn`). For a positive length
`L > 0` and a real-valued function `F ∈ L²(Ioc 0 L)`, the unnormalized sine coefficients
`Real.Sine.sineCoeff F L ν = ∫ x in 0..L, F x * Real.sin (ν * π * x / L)` satisfy
`∑' n : ℕ, 2 / L * sineCoeff F L ((n : ℝ) + 1) ^ 2 = ∫ x in 0..L, F x ^ 2`.
Values at the endpoints `0` and `L` do not affect either the `L²` hypothesis or the integrals.
-/

@[expose] public section

namespace Real.Sine

open MeasureTheory Set Real intervalIntegral

noncomputable section

/-- Unnormalized sine coefficient of `F` with frequency `ν : ℝ` on `(0, L)`:
`∫ x in 0..L, F x * Real.sin (ν * π * x / L)`. -/
def sineCoeff (F : ℝ → ℝ) (L ν : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, F x * Real.sin (ν * π * x / L)

/-- Negating the frequency negates `sineCoeff`. -/
lemma sineCoeff_neg (F : ℝ → ℝ) (L ν : ℝ) : sineCoeff F L (-ν) = -sineCoeff F L ν := by
  unfold sineCoeff
  rw [← intervalIntegral.integral_neg]
  congr 1
  funext x
  rw [show -ν * π * x / L = -(ν * π * x / L) by ring, Real.sin_neg]
  ring

/-- The zero-frequency sine coefficient vanishes. -/
lemma sineCoeff_zero (F : ℝ → ℝ) (L : ℝ) : sineCoeff F L 0 = 0 := by
  simp [sineCoeff]

/-- Complex-valued odd extension of `F` (taking `-F 0` at `0`; endpoint values are immaterial
a.e.). -/
private def oddExtension (F : ℝ → ℝ) (x : ℝ) : ℂ :=
  if 0 < x then (F x : ℂ) else -(F (-x) : ℂ)

private def fourierKernel (L ν x : ℝ) : ℂ :=
  (Real.cos (ν * π * x / L) : ℂ) - (Real.sin (ν * π * x / L) : ℂ) * Complex.I

private lemma oddExtension_norm_sq (F : ℝ → ℝ) (x : ℝ) :
    ‖oddExtension F x‖ ^ 2 = F |x| ^ 2 := by
  unfold oddExtension
  split_ifs with h
  · rw [abs_of_pos h, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [abs_of_nonpos (not_lt.mp h), norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma oddExtension_memLp {L : ℝ} {p : ENNReal} {F : ℝ → ℝ}
    (hF : MemLp F p (volume.restrict (Ioc 0 L))) :
    MemLp (oddExtension F) p (volume.restrict (Ioc (-L) L)) := by
  have hneg : MemLp (fun x ↦ F (-x)) p (volume.restrict (Ioc (-L) 0)) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (measurableSet_Ioc (a := (0 : ℝ)) (b := L))
    have hset : Neg.neg ⁻¹' Ioc (0 : ℝ) L = Ico (-L) 0 := by
      ext x
      simp only [mem_preimage, mem_Ioc, mem_Ico]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simpa only [Function.comp_def, hset, restrict_Ico_eq_restrict_Ioc] using
      hF.comp_measurePreserving hmp
  have h1 : MemLp (fun x ↦ (F x : ℂ)) p ((volume.restrict (Ioc (-L) L)).restrict (Ioi 0)) := by
    rw [Measure.restrict_restrict measurableSet_Ioi]
    exact hF.ofReal.mono_measure <|
      Measure.restrict_mono (by intro x hx; exact ⟨hx.1, hx.2.2⟩) le_rfl
  have h2 : MemLp (fun x ↦ -(F (-x) : ℂ)) p
      ((volume.restrict (Ioc (-L) L)).restrict (Ioi 0)ᶜ) := by
    rw [compl_Ioi, Measure.restrict_restrict measurableSet_Iic]
    exact hneg.ofReal.neg.mono_measure <|
      Measure.restrict_mono (by intro x hx; exact ⟨hx.2.1, hx.1⟩) le_rfl
  exact (h1.piecewise measurableSet_Ioi.nullMeasurableSet h2).ae_eq (.of_forall fun x ↦ by
    by_cases h : 0 < x <;> simp [Set.piecewise, oddExtension, h])

private lemma fourierKernel_continuous (L ν : ℝ) : Continuous (fourierKernel L ν) := by
  unfold fourierKernel
  fun_prop

private lemma fourier_eq_fourierKernel {L : ℝ} (hL : 0 < L) (n : ℤ) (x : ℝ) :
    AddCircle.fourier (-n) (x : AddCircle (L - -L)) = fourierKernel L n x := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  rw [AddCircle.fourier_coe_apply]
  have h2 : fourierKernel L n x =
      Complex.exp (((-((n : ℝ) * π * x / L) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    unfold fourierKernel
    push_cast
    ring
  rw [h2]
  congr 1
  rw [show ((L - -L : ℝ) : ℂ) = 2 * (L : ℂ) by push_cast; ring]
  push_cast
  field_simp

private lemma integral_neg_zero_fourierKernel {L : ℝ} (hL : 0 < L) (F : ℝ → ℝ) (n : ℤ) :
    ∫ x in (-L)..0, fourierKernel L n x * oddExtension F x =
      ∫ x in (0 : ℝ)..L, fourierKernel L n (-x) * (-(F x : ℂ)) := by
  have hcongr : ∫ x in (-L)..0, fourierKernel L n x * oddExtension F x =
      ∫ x in (-L)..0, fourierKernel L n x * (-(F (-x) : ℂ)) := by
    refine integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [oddExtension, ite_eq_right (not_lt.mpr hx.2)]
  rw [hcongr]
  have := intervalIntegral.integral_comp_neg (a := 0) (b := L)
    fun x ↦ fourierKernel L n x * (-(F (-x) : ℂ))
  simpa using this.symm

private lemma integral_zero_L_fourierKernel {L : ℝ} (hL : 0 < L) (F : ℝ → ℝ) (n : ℤ) :
    ∫ x in (0 : ℝ)..L, fourierKernel L n x * oddExtension F x =
      ∫ x in (0 : ℝ)..L, fourierKernel L n x * (F x : ℂ) := by
  refine intervalIntegral.integral_congr_ae (.of_forall fun x hx ↦ ?_)
  rw [uIoc_of_le hL.le] at hx
  simp only [oddExtension, ite_eq_left hx.1]

private lemma fourierCoeffOn_oddExtension {L : ℝ} (hL : 0 < L) {F : ℝ → ℝ}
    (hG : MemLp (oddExtension F) 2 (volume.restrict (Ioc (-L) L)))
    (hF1 : IntervalIntegrable F volume 0 L) (n : ℤ) :
    AddCircle.fourierCoeffOn (by linarith : -L < L) (oddExtension F) n =
      ((sineCoeff F L n / L : ℝ) : ℂ) * (-Complex.I) := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hEc := fourierKernel_continuous L n
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp_rw [fourier_eq_fourierKernel hL, smul_eq_mul]
  have hGi : IntervalIntegrable (oddExtension F) volume (-L) L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (hG.integrable one_le_two)
  have hI1 : IntervalIntegrable (fun x ↦ fourierKernel L n x * oddExtension F x) volume (-L) 0 :=
    (hGi.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
                      exact Icc_subset_Icc le_rfl hL.le)).continuousOn_mul hEc.continuousOn
  have hI2 : IntervalIntegrable (fun x ↦ fourierKernel L n x * oddExtension F x) volume 0 L :=
    (hGi.mono_set (by rw [uIcc_of_le (by linarith : -L ≤ L), uIcc_of_le hL.le]
                      exact Icc_subset_Icc (by linarith) le_rfl)).continuousOn_mul hEc.continuousOn
  rw [← integral_add_adjacent_intervals hI1 hI2, integral_neg_zero_fourierKernel hL,
    integral_zero_L_fourierKernel hL]
  have hFc : IntervalIntegrable (fun x ↦ (F x : ℂ)) volume 0 L := ⟨hF1.1.ofReal, hF1.2.ofReal⟩
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ fourierKernel L n (-x) * (-(F x : ℂ))) volume 0 L :=
    hFc.neg.continuousOn_mul (hEc.comp continuous_neg).continuousOn
  have hi4 : IntervalIntegrable (fun x : ℝ ↦ fourierKernel L n x * (F x : ℂ)) volume 0 L :=
    hFc.continuousOn_mul hEc.continuousOn
  rw [← integral_add hi3 hi4]
  have hpt (x : ℝ) : fourierKernel L n (-x) * (-(F x : ℂ)) + fourierKernel L n x * (F x : ℂ) =
      (-2 * Complex.I) * ((F x * Real.sin ((n : ℝ) * π * x / L) : ℝ) : ℂ) := by
    unfold fourierKernel
    rw [show (n : ℝ) * π * -x / L = -((n : ℝ) * π * x / L) by ring, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  unfold sineCoeff
  rw [Complex.real_smul]
  push_cast
  field_simp
  ring

private lemma integral_oddExtension_sq {L : ℝ} (hL : 0 < L) {F : ℝ → ℝ}
    (hF2 : IntervalIntegrable (fun x ↦ F x ^ 2) volume 0 L) :
    ∫ x in (-L)..L, ‖oddExtension F x‖ ^ 2 = 2 * ∫ x in (0 : ℝ)..L, F x ^ 2 := by
  simp_rw [oddExtension_norm_sq]
  have hc2 : IntervalIntegrable (fun x ↦ F |x| ^ 2) volume 0 L :=
    hF2.congr fun x hx ↦ by rw [uIoc_of_le hL.le] at hx; simp only [abs_of_pos hx.1]
  have hc1 : IntervalIntegrable (fun x ↦ F |x| ^ 2) volume (-L) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (f := fun x ↦ F |x| ^ 2) (a := 0) (b := L)).mp hc2
    simpa using this.symm
  rw [← integral_add_adjacent_intervals hc1 hc2]
  have h1 : ∫ x in (-L)..0, F |x| ^ 2 = ∫ x in (0 : ℝ)..L, F |x| ^ 2 := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := L) (fun x ↦ F |x| ^ 2)
    simpa using this.symm
  have h2 : ∫ x in (0 : ℝ)..L, F |x| ^ 2 = ∫ x in (0 : ℝ)..L, F x ^ 2 :=
    integral_congr fun x hx ↦ by rw [uIcc_of_le hL.le] at hx; simp only [abs_of_nonneg hx.1]
  rw [h1, h2]
  ring

/-- **Parseval's identity for the real sine system** on `(0, L)`:
for `0 < L` and `F ∈ L²(Ioc 0 L)`, the series `∑ n : ℕ, 2 / L * sineCoeff F L (n + 1) ^ 2`
sums to `∫ x in 0..L, F x ^ 2`. -/
theorem hasSum_sq_sineCoeff {L : ℝ} (hL : 0 < L) {F : ℝ → ℝ}
    (hF : MemLp F 2 (volume.restrict (Ioc 0 L))) :
    HasSum (fun n : ℕ ↦ 2 / L * sineCoeff F L ((n : ℝ) + 1) ^ 2)
      (∫ x in (0 : ℝ)..L, F x ^ 2) := by
  have hG : MemLp (oddExtension F) 2 (volume.restrict (Ioc (-L) L)) := oddExtension_memLp hF
  have hF1 : IntervalIntegrable F volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr (hF.integrable one_le_two)
  have hF2 : IntervalIntegrable (fun x ↦ F x ^ 2) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr hF.integrable_sq
  have P := AddCircle.hasSum_sq_fourierCoeffOn (by linarith : -L < L) hG
  have hterm (i : ℤ) : ‖AddCircle.fourierCoeffOn (by linarith : -L < L) (oddExtension F) i‖ ^ 2 =
      (sineCoeff F L i / L) ^ 2 := by
    rw [fourierCoeffOn_oddExtension hL hG hF1 i, norm_mul, norm_neg, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrhs : ((L - -L)⁻¹ • ∫ x in (-L)..L, ‖oddExtension F x‖ ^ 2) =
      (∫ x in (0 : ℝ)..L, F x ^ 2) / L := by
    rw [integral_oddExtension_sq hL hF2, smul_eq_mul]
    field_simp
    ring
  simp_rw [hterm] at P
  rw [hrhs] at P
  have P2 : HasSum (fun n : ℕ ↦ 2 / L * sineCoeff F L (n : ℝ) ^ 2)
      (L * ((∫ x in (0 : ℝ)..L, F x ^ 2) / L) + L * (sineCoeff F L ((0 : ℕ) : ℝ) / L) ^ 2) :=
    (P.mul_left L).nat_add_neg.congr_fun fun n ↦ by
      push_cast; rw [sineCoeff_neg]; field_simp; ring
  have P3 : HasSum (fun n : ℕ ↦ 2 / L * sineCoeff F L (n : ℝ) ^ 2)
      (∫ x in (0 : ℝ)..L, F x ^ 2) := by
    simpa [sineCoeff_zero, mul_div_cancel₀ _ hL.ne'] using P2
  simpa [sineCoeff_zero] using (hasSum_nat_add_iff' 1).mpr P3

end

end Real.Sine

end
