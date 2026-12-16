module

public import Zolotarev.Book

public section
open MeasureTheory ProbabilityTheory Filter BerryEsseen
open scoped Topology

/-- The sharp i.i.d. Berry–Esseen inequality, with strictness at every
positive sample size and sharpness in the limit. -/
theorem FourierIID.zolotarev :
    (∀ n : ℕ, 0 < n → ∀ P : ProbabilityMeasure ℝ, StandardizedLaw P →
      kolmogorovDistance P n < esseenConstant * thirdAbsoluteMoment P / Real.sqrt (n : ℝ)) ∧
    (∀ n : ℕ, 0 < n → optimalConstant n < esseenConstant) ∧
    IsLUB {c : ℝ | ∃ n : ℕ, 0 < n ∧ c = optimalConstant n} esseenConstant ∧
    Tendsto optimalConstant atTop (𝓝 esseenConstant) := by
  exact ⟨Zolotarev.Book.strict_distance, Zolotarev.Book.zolotarev.1,
    Zolotarev.Book.constant_optimal, Zolotarev.Book.zolotarev.2⟩
