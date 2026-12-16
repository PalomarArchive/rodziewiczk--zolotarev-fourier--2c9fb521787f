module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Zolotarev's conjecture for the i.i.d. Berry–Esseen constant

The optimal normalized error is strictly below Esseen's constant for
every positive sample size. These optimal constants converge to Esseen's
constant, which is therefore the least universal upper bound. The
distribution functions include atoms at the threshold.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace BerryEsseen

/-- Esseen's constant. -/
def esseenConstant : ℝ := (3 + Real.sqrt 10) / (6 * Real.sqrt (2 * Real.pi))

/-- Third absolute moment of a single summand. -/
def thirdAbsoluteMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x : ℝ, |x| ^ 3 ∂(P : Measure ℝ)

/-- Centered laws with unit variance and finite third absolute moment. -/
structure StandardizedLaw (P : ProbabilityMeasure ℝ) : Prop where
  integrable_abs_cube : Integrable (fun x : ℝ => |x| ^ 3) (P : Measure ℝ)
  mean_zero : (∫ x : ℝ, x ∂(P : Measure ℝ)) = 0
  second_moment_one : (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) = 1

/-- Sum of the observations divided by the square root of the sample size. -/
def normalizedSum (n : ℕ) (sample : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, sample i) / Real.sqrt (n : ℝ)

/-- Distribution under the product of n copies of the given law. -/
def normalizedSumLaw (P : ProbabilityMeasure ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => (P : Measure ℝ))).map (normalizedSum n)

/-- Probability of the closed half-line ending at x. -/
def closedCDF (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Set.Iic x)

/-- Standard normal distribution function. -/
def gaussianCDF (x : ℝ) : ℝ := closedCDF (gaussianReal 0 1) x

/-- Absolute discrepancy at a threshold. -/
def cdfError (P : ProbabilityMeasure ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  |closedCDF (normalizedSumLaw P n) x - gaussianCDF x|

/-- Kolmogorov distance from the standard normal law. -/
def kolmogorovDistance (P : ProbabilityMeasure ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range (cdfError P n))

/-- Distance multiplied by √n and divided by the third absolute moment. -/
def normalizedScore (P : ProbabilityMeasure ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) * kolmogorovDistance P n / thirdAbsoluteMoment P

/-- Scores over all admissible summand laws. -/
def scoreSet (n : ℕ) : Set ℝ :=
  {c | ∃ P : ProbabilityMeasure ℝ, StandardizedLaw P ∧ c = normalizedScore P n}

/-- Optimal constant at sample size n. -/
def optimalConstant (n : ℕ) : ℝ := sSup (scoreSet n)

end BerryEsseen

open BerryEsseen

/-- The sharp i.i.d. Berry–Esseen inequality, with strictness at every
positive sample size and sharpness in the limit. -/
theorem FourierIID.zolotarev :
    (∀ n : ℕ, 0 < n → ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
      kolmogorovDistance P n < esseenConstant * thirdAbsoluteMoment P / Real.sqrt (n : ℝ)) ∧
    (∀ n : ℕ, 0 < n → optimalConstant n < esseenConstant) ∧
    IsLUB {c : ℝ | ∃ n : ℕ, 0 < n ∧ c = optimalConstant n} esseenConstant ∧
    Tendsto optimalConstant atTop (𝓝 esseenConstant) := by
  sorry
