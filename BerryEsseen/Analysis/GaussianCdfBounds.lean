module

public import BerryEsseen.Analysis.GaussianPhase
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Strict bounds for the actual Gaussian CDF

The density is positive at every finite real threshold. The previously proved
CDF derivative therefore gives strict monotonicity. Comparison with nearby
thresholds and the probability bounds yields `0 < Phi(x) < 1`, without a
numerical tail estimate or an atomlessness assumption on any competing law.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BerryEsseen

theorem gaussianCDF_strictMono : StrictMono gaussianCDF := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_gaussianCDF x).deriv]
  exact gaussianPDFReal_pos 0 1 x (by norm_num)

theorem gaussianCDF_pos (x : ℝ) : 0 < gaussianCDF x := by
  have h : gaussianCDF (x - 1) < gaussianCDF x :=
    gaussianCDF_strictMono (by linarith)
  exact lt_of_le_of_lt measureReal_nonneg h

theorem gaussianCDF_lt_one (x : ℝ) : gaussianCDF x < 1 := by
  have h : gaussianCDF x < gaussianCDF (x + 1) :=
    gaussianCDF_strictMono (by linarith)
  exact lt_of_lt_of_le h measureReal_le_one

end BerryEsseen
