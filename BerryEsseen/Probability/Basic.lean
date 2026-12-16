module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Probability model for the manuscript

These definitions use actual Borel probability measures on the real line. The
sample is the finite product of one common marginal, and the distribution of the
normalized sum is its measurable pushforward. The CDF uses the closed event
`Set.Iic x`, so atoms are included.

The statements in this file concern the model and elementary moment bounds.
They do not assert the sharp Berry--Esseen inequality.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BerryEsseen

/-- The proposed optimal iid Berry--Esseen constant. -/
def esseenConstant : ℝ := (3 + Real.sqrt 10) / (6 * Real.sqrt (2 * Real.pi))

/-- The third absolute moment of the common marginal. -/
def thirdAbsoluteMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x : ℝ, |x| ^ 3 ∂(P : Measure ℝ)

/-- Exactly the standardized-law assumptions of the manuscript.
Integrability of the first and second moments is proved below from the third. -/
structure StandardizedLaw (P : ProbabilityMeasure ℝ) : Prop where
  integrable_abs_cube : Integrable (fun x : ℝ => |x| ^ 3) (P : Measure ℝ)
  mean_zero : (∫ x : ℝ, x ∂(P : Measure ℝ)) = 0
  second_moment_one : (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) = 1

/-- A finite iid sample, standardized by the square root of its size.
The final claims always assume `0 < n`; the total Lean definition also has a
value at zero and that value is not used as a Berry--Esseen case. -/
def normalizedSum (n : ℕ) (sample : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, sample i) / Real.sqrt (n : ℝ)

@[fun_prop]
theorem measurable_normalizedSum (n : ℕ) : Measurable (normalizedSum n) := by
  unfold normalizedSum
  fun_prop

/-- The law of the normalized sum of `n` independent copies of `P`. -/
def normalizedSumLaw (P : ProbabilityMeasure ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => (P : Measure ℝ))).map (normalizedSum n)

instance normalizedSumLaw_isProbability (P : ProbabilityMeasure ℝ) (n : ℕ) :
    IsProbabilityMeasure (normalizedSumLaw P n) := by
  unfold normalizedSumLaw
  infer_instance

/-- The closed CDF, with its probability viewed as a real number. -/
def closedCDF (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Set.Iic x)

/-- The CDF of the standard normal probability distribution. -/
def gaussianCDF (x : ℝ) : ℝ := closedCDF (gaussianReal 0 1) x

/-- Absolute closed-CDF error at a standardized threshold. -/
def cdfError (P : ProbabilityMeasure ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  |closedCDF (normalizedSumLaw P n) x - gaussianCDF x|

/-- Kolmogorov distance to the standard normal. Its supremum is over a
nonempty bounded set; both facts are proved below before supremum lemmas are used. -/
def kolmogorovDistance (P : ProbabilityMeasure ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range (cdfError P n))

/-- The normalized score for one law. Standardization implies the denominator
is at least one, as proved below. -/
def normalizedScore (P : ProbabilityMeasure ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * kolmogorovDistance P n / thirdAbsoluteMoment P

/-- Scores of actual standardized laws, not an independent moment relaxation. -/
def scoreSet (n : ℕ) : Set ℝ :=
  {c | ∃ P : ProbabilityMeasure ℝ, StandardizedLaw P ∧ c = normalizedScore P n}

/-- The fixed-index optimal constant `C_n`.

`scoreSet_bddAbove` and `scoreSet_nonempty` prove that this is the supremum of a
nonempty bounded set. This definition alone does not establish any sharp bound
or attainment of the supremum. -/
def optimalConstant (n : ℕ) : ℝ := sSup (scoreSet n)

theorem esseenConstant_pos : 0 < esseenConstant := by
  unfold esseenConstant
  positivity

theorem StandardizedLaw.integrable_id {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : Integrable (fun x : ℝ => x) (P : Measure ℝ) := by
  have hm : AEStronglyMeasurable (fun x : ℝ => x) (P : Measure ℝ) :=
    measurable_id.aestronglyMeasurable
  have hc : Integrable (fun x : ℝ => ‖x‖ ^ 3) (P : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using hP.integrable_abs_cube
  have hnorm := integrable_norm_pow_of_le hm (by norm_num : 1 ≤ 3) hc
  apply (integrable_norm_iff hm).mp
  simpa only [pow_one] using hnorm

theorem StandardizedLaw.integrable_sq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : Integrable (fun x : ℝ => x ^ 2) (P : Measure ℝ) := by
  have hc : Integrable (fun x : ℝ => ‖x‖ ^ 3) (P : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using hP.integrable_abs_cube
  have hs := integrable_norm_pow_of_le
    (measurable_id.aestronglyMeasurable :
      AEStronglyMeasurable (fun x : ℝ => x) (P : Measure ℝ))
    (by norm_num : 2 ≤ 3) hc
  simpa only [Real.norm_eq_abs, sq_abs, id_eq] using hs

theorem thirdAbsoluteMoment_nonneg (P : ProbabilityMeasure ℝ) :
    0 ≤ thirdAbsoluteMoment P := by
  apply integral_nonneg
  intro x
  positivity

/-- The scalar inequality integrates to `rho ≥ 1` under unit second moment. -/
theorem square_le_abs_cube (x : ℝ) : 3 * x ^ 2 ≤ 2 * |x| ^ 3 + 1 := by
  have h := mul_nonneg (sq_nonneg (|x| - 1)) (show 0 ≤ 2 * |x| + 1 by positivity)
  nlinarith [sq_abs x]

theorem StandardizedLaw.thirdAbsoluteMoment_ge_one {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : 1 ≤ thirdAbsoluteMoment P := by
  have hm := integral_mono (hP.integrable_sq.const_mul 3)
    ((hP.integrable_abs_cube.const_mul 2).add (integrable_const 1))
    square_le_abs_cube
  change (∫ x : ℝ, 3 * x ^ 2 ∂(P : Measure ℝ)) ≤
    ∫ x : ℝ, 2 * |x| ^ 3 + 1 ∂(P : Measure ℝ) at hm
  simp only [integral_add (hP.integrable_abs_cube.const_mul 2) (integrable_const 1),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
    hP.second_moment_one, mul_one] at hm
  change 3 ≤ 2 * thirdAbsoluteMoment P + 1 at hm
  linarith

theorem StandardizedLaw.thirdAbsoluteMoment_pos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : 0 < thirdAbsoluteMoment P :=
  lt_of_lt_of_le (by norm_num) hP.thirdAbsoluteMoment_ge_one

/-- A concrete member of the class of laws in the supremum. -/
def standardGaussian : ProbabilityMeasure ℝ :=
  (gaussianReal 0 1).toProbabilityMeasure

theorem standardGaussian_standardized : StandardizedLaw standardGaussian := by
  constructor
  · change Integrable (fun x : ℝ => |x| ^ 3) (gaussianReal 0 1)
    have hp : MemLp (fun x : ℝ => x) (3 : ℝ≥0∞) (gaussianReal 0 1) :=
      memLp_id_gaussianReal' 3 (by norm_num)
    simpa only [Real.norm_eq_abs] using hp.integrable_norm_pow (by norm_num : (3 : ℕ) ≠ 0)
  · exact integral_id_gaussianReal
  · change (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (X := fun x : ℝ => x) (by fun_prop)] at hv
    simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hv

theorem normalizedSum_one (sample : Fin 1 → ℝ) : normalizedSum 1 sample = sample 0 := by
  simp [normalizedSum]

theorem normalizedSumLaw_one (P : ProbabilityMeasure ℝ) :
    normalizedSumLaw P 1 = (P : Measure ℝ) := by
  have h : normalizedSum 1 = Function.eval 0 := funext normalizedSum_one
  rw [normalizedSumLaw, h]
  exact (measurePreserving_eval (fun _ : Fin 1 => (P : Measure ℝ)) 0).map_eq

/-- The manuscript uses the raw threshold `H`, whereas our CDF uses the
standardized threshold `H / sqrt n`. This event equality includes atoms. -/
theorem normalizedSum_le_raw_iff (n : ℕ) (hn : 0 < n) (sample : Fin n → ℝ) (H : ℝ) :
    normalizedSum n sample ≤ H / Real.sqrt (n : ℝ) ↔ (∑ i : Fin n, sample i) ≤ H := by
  exact div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (by exact_mod_cast hn))

theorem closedCDF_normalizedSumLaw_raw (P : ProbabilityMeasure ℝ) (n : ℕ)
    (hn : 0 < n) (H : ℝ) :
    closedCDF (normalizedSumLaw P n) (H / Real.sqrt (n : ℝ)) =
      (Measure.pi (fun _ : Fin n => (P : Measure ℝ))).real
        {sample | (∑ i : Fin n, sample i) ≤ H} := by
  unfold closedCDF normalizedSumLaw Measure.real
  rw [Measure.map_apply (measurable_normalizedSum n) measurableSet_Iic]
  have he : normalizedSum n ⁻¹' Set.Iic (H / Real.sqrt (n : ℝ)) =
      {sample | (∑ i : Fin n, sample i) ≤ H} := by
    ext sample
    exact normalizedSum_le_raw_iff n hn sample H
  rw [he]

theorem cdfError_nonneg (P : ProbabilityMeasure ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ cdfError P n x := abs_nonneg _

theorem cdfError_le_one (P : ProbabilityMeasure ℝ) (n : ℕ) (x : ℝ) :
    cdfError P n x ≤ 1 := by
  have hF0 : 0 ≤ (normalizedSumLaw P n).real (Set.Iic x) := measureReal_nonneg
  have hF1 : (normalizedSumLaw P n).real (Set.Iic x) ≤ 1 := measureReal_le_one
  have hG0 : 0 ≤ (gaussianReal 0 1).real (Set.Iic x) := measureReal_nonneg
  have hG1 : (gaussianReal 0 1).real (Set.Iic x) ≤ 1 := measureReal_le_one
  change |(normalizedSumLaw P n).real (Set.Iic x) -
    (gaussianReal 0 1).real (Set.Iic x)| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cdfError_range_bddAbove (P : ProbabilityMeasure ℝ) (n : ℕ) :
    BddAbove (Set.range (cdfError P n)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact cdfError_le_one P n x

theorem cdfError_le_kolmogorovDistance (P : ProbabilityMeasure ℝ) (n : ℕ) (x : ℝ) :
    cdfError P n x ≤ kolmogorovDistance P n :=
  le_csSup (cdfError_range_bddAbove P n) (Set.mem_range_self x)

theorem kolmogorovDistance_le_one (P : ProbabilityMeasure ℝ) (n : ℕ) :
    kolmogorovDistance P n ≤ 1 := by
  apply csSup_le (Set.range_nonempty (cdfError P n))
  rintro _ ⟨x, rfl⟩
  exact cdfError_le_one P n x

theorem kolmogorovDistance_nonneg (P : ProbabilityMeasure ℝ) (n : ℕ) :
    0 ≤ kolmogorovDistance P n :=
  (cdfError_nonneg P n 0).trans (cdfError_le_kolmogorovDistance P n 0)

theorem normalizedScore_nonneg (P : ProbabilityMeasure ℝ) (n : ℕ) :
    0 ≤ normalizedScore P n :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (kolmogorovDistance_nonneg P n))
    (thirdAbsoluteMoment_nonneg P)

theorem StandardizedLaw.normalizedScore_le_sqrt {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) : normalizedScore P n ≤ Real.sqrt n := by
  rw [normalizedScore, div_le_iff₀ hP.thirdAbsoluteMoment_pos]
  calc
    Real.sqrt (n : ℝ) * kolmogorovDistance P n ≤ Real.sqrt n * 1 :=
      mul_le_mul_of_nonneg_left (kolmogorovDistance_le_one P n) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt n * thirdAbsoluteMoment P :=
      mul_le_mul_of_nonneg_left hP.thirdAbsoluteMoment_ge_one (Real.sqrt_nonneg _)

theorem scoreSet_bddAbove (n : ℕ) : BddAbove (scoreSet n) := by
  refine ⟨Real.sqrt n, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact hP.normalizedScore_le_sqrt n

theorem scoreSet_nonempty (n : ℕ) : (scoreSet n).Nonempty :=
  ⟨normalizedScore standardGaussian n, standardGaussian, standardGaussian_standardized, rfl⟩

theorem normalizedScore_le_optimalConstant {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) : normalizedScore P n ≤ optimalConstant n :=
  le_csSup (scoreSet_bddAbove n) ⟨P, hP, rfl⟩

theorem optimalConstant_nonneg (n : ℕ) : 0 ≤ optimalConstant n :=
  (normalizedScore_nonneg standardGaussian n).trans
    (normalizedScore_le_optimalConstant standardGaussian_standardized n)

theorem optimalConstant_le_sqrt (n : ℕ) : optimalConstant n ≤ Real.sqrt n := by
  apply csSup_le (scoreSet_nonempty n)
  rintro _ ⟨P, hP, rfl⟩
  exact hP.normalizedScore_le_sqrt n

end BerryEsseen
