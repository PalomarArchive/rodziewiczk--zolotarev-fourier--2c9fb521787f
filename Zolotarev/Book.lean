module
public import Zolotarev.Book.Sharpness
@[expose] public section

/-! Direct form of the result, with a strict bound on the actual supremum.
The limit uses the signed folded integral in LatticeDCT. -/
namespace Zolotarev.Book
open BerryEsseen Filter MeasureTheory

theorem zolotarev :
    (∀ n : ℕ, 0 < n → optimalConstant n < esseenConstant) ∧
    Tendsto optimalConstant atTop (nhds esseenConstant) :=
  ⟨zolotarev_strict,optimal_limit⟩

theorem strict_distance (n : ℕ) (hn : 0 < n)
    (P : ProbabilityMeasure ℝ) (hp : StandardizedLaw P) :
    kolmogorovDistance P n < esseenConstant * thirdAbsoluteMoment P / Real.sqrt (n : ℝ) := by
  have h := (normalizedScore_le_optimalConstant hp n).trans_lt (zolotarev_strict n hn)
  have he := (div_lt_iff₀ hp.thirdAbsoluteMoment_pos).mp h
  apply (lt_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact he

end Zolotarev.Book
