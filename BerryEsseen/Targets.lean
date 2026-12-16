module

public import BerryEsseen.Probability.Basic

/-!
# Open targets of the manuscript

These are proposition definitions, not proofs. They correspond to the upper
bound and optimality in Theorem `j:main`, together with the limiting optimal
constant following from the fixed Bernoulli lower limit `j:external:limit`
and the upper bound.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory

namespace BerryEsseen

/-- The upper bound at one positive sample size, for every standardized law
and every closed-CDF threshold. -/
def FixedIndexUpperBound (n : ℕ) (c : ℝ) : Prop :=
  ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P → ∀ x : ℝ,
    cdfError P n x ≤ c * thirdAbsoluteMoment P / Real.sqrt (n : ℝ)

/-- The sharp iid upper inequality for all positive sample sizes. -/
def SharpUpperBound : Prop :=
  ∀ n : ℕ, 0 < n → FixedIndexUpperBound n esseenConstant

/-- The equivalent upper inequality formulated using Kolmogorov distance. -/
def SharpDistanceBound : Prop :=
  ∀ n : ℕ, 0 < n → ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
    kolmogorovDistance P n ≤ esseenConstant * thirdAbsoluteMoment P / Real.sqrt (n : ℝ)

/-- Optimality of the constant over positive sample sizes. `IsLUB` records
both the upper-bound and least-upper-bound assertions without relying on an
unproved boundedness premise for a real-valued supremum. -/
def ConstantOptimality : Prop :=
  IsLUB {c : ℝ | ∃ n : ℕ, 0 < n ∧ c = optimalConstant n} esseenConstant

/-- Convergence of the fixed-index optimal constants to the sharp constant. -/
def OptimalConstantLimit : Prop :=
  Tendsto optimalConstant atTop (nhds esseenConstant)

/-- The full collection of manuscript conclusions selected for formalization.
No inhabitant of this proposition is asserted by the bootstrap project. -/
def FullManuscriptStatement : Prop :=
  SharpUpperBound ∧ ConstantOptimality ∧ OptimalConstantLimit

/-- The CDF and distance formulations agree, using the nonempty bounded
threshold range proved in `Probability.Basic`. -/
theorem sharpUpperBound_iff_distance : SharpUpperBound ↔ SharpDistanceBound := by
  constructor
  · intro h n hn P hP
    apply csSup_le (Set.range_nonempty (cdfError P n))
    rintro _ ⟨x, rfl⟩
    exact h n hn P hP x
  · intro h n hn P hP x
    exact (cdfError_le_kolmogorovDistance P n x).trans (h n hn P hP)

/-- For a positive sample size, the direct all-law statement is equivalent
to bounding the actual fixed-index supremum. Positivity of both denominators,
and nonemptiness and boundedness of both suprema, are supplied by proved lemmas. -/
theorem fixedIndexUpperBound_iff_optimalConstant_le (n : ℕ) (hn : 0 < n) (c : ℝ) :
    FixedIndexUpperBound n c ↔ optimalConstant n ≤ c := by
  have hn' : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  constructor
  · intro h
    apply csSup_le (scoreSet_nonempty n)
    rintro _ ⟨P, hP, rfl⟩
    have hd : kolmogorovDistance P n ≤ c * thirdAbsoluteMoment P / Real.sqrt (n : ℝ) := by
      apply csSup_le (Set.range_nonempty (cdfError P n))
      rintro _ ⟨x, rfl⟩
      exact h P hP x
    apply (div_le_iff₀ hP.thirdAbsoluteMoment_pos).mpr
    simpa only [mul_comm] using (le_div_iff₀ hn').mp hd
  · intro h P hP x
    have hs := (normalizedScore_le_optimalConstant hP n).trans h
    have hs' := (div_le_iff₀ hP.thirdAbsoluteMoment_pos).mp hs
    apply (cdfError_le_kolmogorovDistance P n x).trans
    apply (le_div_iff₀ hn').mpr
    simpa only [mul_comm] using hs'

end BerryEsseen
