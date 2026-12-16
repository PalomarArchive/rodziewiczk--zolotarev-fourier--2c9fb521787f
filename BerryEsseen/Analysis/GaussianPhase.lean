module

public import BerryEsseen.Probability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Ring

/-!
# The actual Gaussian phase

The phase is the increment of the standard Gaussian closed CDF at a shifted
threshold, divided by a positive count weight. Its derivative and elementary
uniform bounds are proved from the Gaussian density and the fundamental
theorem of calculus. These formulas do not assume a CDF derivative oracle.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace BerryEsseen

/-- The project Gaussian CDF equals the integral of its actual density on the
closed half-line. The Gaussian measure has no atoms, but the definition here
is still the same closed-event CDF used by the main target. -/
theorem gaussianCDF_eq_integral (x : ℝ) :
    gaussianCDF x = ∫ y in Set.Iic x, gaussianPDFReal 0 1 y := by
  unfold gaussianCDF closedCDF
  rw [Measure.real, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun y => gaussianPDFReal_nonneg 0 1 y))

/-- Subtracting two Gaussian CDF values is an oriented density integral;
both orders of the endpoints are included. -/
theorem gaussianCDF_sub_eq_integral (a b : ℝ) :
    gaussianCDF b - gaussianCDF a = ∫ x in a..b, gaussianPDFReal 0 1 x := by
  rw [gaussianCDF_eq_integral, gaussianCDF_eq_integral]
  exact intervalIntegral.integral_Iic_sub_Iic
    (integrable_gaussianPDFReal 0 1).integrableOn
    (integrable_gaussianPDFReal 0 1).integrableOn

/-- The CDF derivative is derived from its probability-density integral. -/
theorem hasDerivAt_gaussianCDF (x : ℝ) :
    HasDerivAt gaussianCDF (gaussianPDFReal 0 1 x) x := by
  have hc : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right
    ((integrable_gaussianPDFReal 0 1).intervalIntegrable :
      IntervalIntegrable (gaussianPDFReal 0 1) volume 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : (fun u : ℝ => (∫ y in (0 : ℝ)..u, gaussianPDFReal 0 1 y) + gaussianCDF 0)
      = gaussianCDF := by
    funext u
    rw [← gaussianCDF_sub_eq_integral]
    ring
  rw [← he]
  exact hi.add_const _

/-- Phase coordinates: `delta` is the count displacement, `h` is the positive
Gaussian scaling denominator, and `weight` is the reference count mass. -/
def gaussianPhase (delta h weight u : ℝ) : ℝ :=
  (gaussianCDF ((delta + u) / h) - gaussianCDF (delta / h)) / weight

theorem gaussianPhase_zero (delta h weight : ℝ) :
    gaussianPhase delta h weight 0 = 0 := by
  simp [gaussianPhase]

/-- Chain rule with the two scaling factors retained exactly. -/
theorem hasDerivAt_gaussianPhase (delta h weight u : ℝ) :
    HasDerivAt (gaussianPhase delta h weight)
      (gaussianPDFReal 0 1 ((delta + u) / h) / (weight * h)) u := by
  have hi : HasDerivAt (fun v : ℝ => (delta + v) / h) (1 / h) u := by
    simpa using ((hasDerivAt_id u).const_add delta).div_const h
  have hg := ((hasDerivAt_gaussianCDF ((delta + u) / h)).comp u hi).sub_const
    (gaussianCDF (delta / h))
  change HasDerivAt (fun v : ℝ =>
    (gaussianCDF ((delta + v) / h) - gaussianCDF (delta / h)) / weight) _ u
  simpa only [Function.comp_def, div_eq_mul_inv, mul_inv_rev,
    mul_assoc, mul_comm, mul_left_comm, mul_one] using hg.div_const weight

theorem deriv_gaussianPhase (delta h weight u : ℝ) :
    deriv (gaussianPhase delta h weight) u =
      gaussianPDFReal 0 1 ((delta + u) / h) / (weight * h) :=
  (hasDerivAt_gaussianPhase delta h weight u).deriv

theorem differentiable_gaussianPhase (delta h weight : ℝ) :
    Differentiable ℝ (gaussianPhase delta h weight) :=
  fun u => (hasDerivAt_gaussianPhase delta h weight u).differentiableAt

theorem continuous_gaussianPhase (delta h weight : ℝ) :
    Continuous (gaussianPhase delta h weight) :=
  (differentiable_gaussianPhase delta h weight).continuous

theorem deriv_gaussianPhase_pos (delta h weight u : ℝ)
    (hh : 0 < h) (hw : 0 < weight) :
    0 < deriv (gaussianPhase delta h weight) u := by
  rw [deriv_gaussianPhase]
  exact div_pos (gaussianPDFReal_pos 0 1 _ (by norm_num)) (mul_pos hw hh)

/-- The standard Gaussian density decreases with absolute displacement.
This elementary bound supplies a positive lower derivative on a whole phase
interval, not just at sampled points. -/
theorem gaussianPDFReal_bounds_of_abs_le {x b : ℝ} (hxb : |x| ≤ b) :
    gaussianPDFReal 0 1 b ≤ gaussianPDFReal 0 1 x ∧
      gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 0 := by
  have hb : 0 ≤ b := (abs_nonneg x).trans hxb
  have hsq : x ^ 2 ≤ b ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hxb) (add_nonneg hb (abs_nonneg x)),
      sq_abs x]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg x]

/-- A conservative positive lower slope on the closed interval `[-r,r]`. -/
def gaussianPhaseLower (delta h weight r : ℝ) : ℝ :=
  gaussianPDFReal 0 1 ((|delta| + r) / h) / (weight * h)

/-- The Gaussian density is at most its value at zero. -/
def gaussianPhaseUpper (h weight : ℝ) : ℝ :=
  gaussianPDFReal 0 1 0 / (weight * h)

theorem gaussianPhaseLower_pos (delta h weight r : ℝ)
    (hh : 0 < h) (hw : 0 < weight) :
    0 < gaussianPhaseLower delta h weight r := by
  exact div_pos (gaussianPDFReal_pos 0 1 _ (by norm_num)) (mul_pos hw hh)

theorem gaussianPhaseUpper_pos (h weight : ℝ) (hh : 0 < h) (hw : 0 < weight) :
    0 < gaussianPhaseUpper h weight := by
  exact div_pos (gaussianPDFReal_pos 0 1 _ (by norm_num)) (mul_pos hw hh)

/-- Valid on every point of the closed interval, hence on either phase sign
and at its endpoints. No numerical certificate is needed for these coarse
bounds; sharper application-specific bounds may be supplied separately. -/
theorem deriv_gaussianPhase_bounds (delta h weight r u : ℝ)
    (hh : 0 < h) (hw : 0 < weight) (hu : u ∈ Set.Icc (-r) r) :
    gaussianPhaseLower delta h weight r ≤ deriv (gaussianPhase delta h weight) u ∧
      deriv (gaussianPhase delta h weight) u ≤ gaussianPhaseUpper h weight := by
  have hux : |u| ≤ r := abs_le.mpr hu
  have hx : |(delta + u) / h| ≤ (|delta| + r) / h := by
    rw [abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right
      ((abs_add_le delta u).trans (add_le_add le_rfl hux)) hh.le
  obtain ⟨hl, hu'⟩ := gaussianPDFReal_bounds_of_abs_le hx
  rw [deriv_gaussianPhase]
  exact ⟨div_le_div_of_nonneg_right hl (mul_pos hw hh).le,
    div_le_div_of_nonneg_right hu' (mul_pos hw hh).le⟩

end BerryEsseen
