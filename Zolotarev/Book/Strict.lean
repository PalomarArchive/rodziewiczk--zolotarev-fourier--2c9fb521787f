module
public import Zolotarev.Book.Raw
public import Zolotarev.Direct.Single
@[expose] public section

/-! Reflection gives both signs including when the threshold is an atom.
The reserve survives the supremum over all standardized laws. -/
noncomputable section
namespace Zolotarev.Book
open MeasureTheory ProbabilityTheory Match Phase Real Set BerryEsseen

variable {n : ℕ} {P : ProbabilityMeasure ℝ}

theorem signed_cdf (hP : StandardizedLaw P) (hn : 0 < n) (x : ℝ) :
    √(n:ℝ)*(closedCDF (normalizedSumLaw P n) x-gaussianCDF x) ≤
      ceiling n * thirdAbsoluteMoment P := by
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with h|h
  · subst n
    rw [normalizedSumLaw_one,Nat.cast_one,sqrt_one,one_mul]
    exact (Direct.Single.bound hP x).trans (mul_le_mul_of_nonneg_right
      (ceiling_ge 1) hP.thirdAbsoluteMoment_pos.le)
  let s : Law := ⟨P,inferInstance,Direct.Single.standard hP⟩
  have he := s.raw (by omega : 2 ≤ n) (x*√n)
  have hs : 0 < √(n:ℝ) := by positivity
  have hh := closedCDF_normalizedSumLaw_raw P n hn (x*√n)
  rw [mul_div_cancel_right₀ _ hs.ne'] at hh he
  rw [hh]
  exact he

theorem fixed_bound (hn : 0 < n) : FixedIndexUpperBound n (ceiling n) := by
  intro P hP x
  have ha := signed_cdf hP hn x
  have hb := signed_cdf hP.reflected hn (-x)
  rw [gaussianCDF_neg,thirdAbsoluteMoment_reflectedLaw] at hb
  have hs : 0 < √(n:ℝ) := by positivity
  have hc := mul_le_mul_of_nonneg_left (one_sub_closedCDF_le_reflectedSum_neg P n x) hs.le
  rw [cdfError,abs_le]
  exact ⟨by rw [neg_le,le_div_iff₀ hs]; linarith only [hb,hc],
    by rw [le_div_iff₀ hs]; linarith only [ha]⟩

theorem quantitative (hn : 0 < n) : optimalConstant n ≤ ceiling n :=
  (fixedIndexUpperBound_iff_optimalConstant_le n hn _).mp (fixed_bound hn)

/-- Zolotarev's bound is strict at every fixed positive sample size. -/
theorem zolotarev_strict (n : ℕ) (hn : 0 < n) : optimalConstant n < esseenConstant :=
  (quantitative hn).trans_lt (ceiling_lt n)

end Zolotarev.Book
