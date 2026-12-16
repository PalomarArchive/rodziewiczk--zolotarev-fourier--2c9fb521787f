module
public import Zolotarev.Book.SkewLaw
@[expose] public section

/-! Clip the signed third moment of the comparison coin. The width
is the Euclidean norm of (2,k), so it changes by at most the clipping distance. -/
noncomputable section
namespace Zolotarev.Book
open Set Real

def skewLimit : ℝ := √2/2
def clipSkew (k : ℝ) := max (-skewLimit) (min skewLimit k)
def clipWidth (k : ℝ) := spanOf (clipSkew k)
def clipBias (k : ℝ) := biasOf (clipSkew k)
def clipExtra (k : ℝ) := |k-clipSkew k| - (spanOf k-clipWidth k)

lemma limit_pos : 0 < skewLimit := by unfold skewLimit;positivity
lemma limit_sq : skewLimit^2 = 1/2 := by norm_num [skewLimit,div_pow]

lemma clip_cases (k : ℝ) :
    clipSkew k = k ∨ (|clipSkew k| = skewLimit ∧ |k-clipSkew k| = |k|-skewLimit) := by
  have hp := limit_pos
  rcases le_total skewLimit k with h|h
  · rw [clipSkew,min_eq_left h,max_eq_right (by linarith : -skewLimit ≤ skewLimit)]
    exact Or.inr ⟨abs_of_pos hp,by rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_pos (hp.trans_le h)]⟩
  rw [clipSkew,min_eq_right h]
  rcases le_total (-skewLimit) k with hu|hu
  · exact Or.inl (max_eq_right hu)
  rw [max_eq_left hu]
  refine Or.inr ⟨by rw [abs_neg,abs_of_pos hp],?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hu),abs_of_nonpos (by linarith : k ≤ 0)]
  ring

lemma clip_range (k : ℝ) : |clipSkew k| ≤ skewLimit := by
  apply abs_le.mpr
  unfold clipSkew
  exact ⟨le_max_left _ _,max_le (by linarith [limit_pos]) (min_le_left _ _)⟩

lemma clip_abs (k : ℝ) : |clipSkew k| ≤ |k| := by
  rcases clip_cases k with h|⟨he,h⟩
  · rw [h]
  rw [he,← sub_nonneg,← h]
  exact abs_nonneg _

lemma clip_short (k : ℝ) : clipWidth k ≤ spanOf k :=
  sqrt_le_sqrt (add_le_add_right (sq_le_sq.mpr (clip_abs k)) 4)

lemma clip_sq (k : ℝ) : clipWidth k^2 ≤ 9/2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (clip_range k) 2
  rw [sq_abs,limit_sq] at hh
  rw [clipWidth,span_square]
  linarith only [hh]

lemma clip_small (k : ℝ) : |clipBias k| ≤ 1/3 := by
  have hs := clip_sq k
  have hp := span_pos (clipSkew k)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs,clipBias,← sub_sub_cancel 1 (biasOf _^2),bias_norm]
  have hh : 8/9 ≤ 4/spanOf (clipSkew k)^2 := by
    rw [le_div_iff₀ (pow_pos hp 2)]
    unfold clipWidth at hs
    linarith
  linarith only [hh]

lemma width_lip (k y : ℝ) : spanOf k ≤ spanOf y + |k-y| := by
  have he : |y| ≤ spanOf y :=
    le_of_sq_le_sq (by rw [sq_abs,span_square];linarith) (span_pos y).le
  have ht := mul_le_mul_of_nonneg_left he (abs_nonneg (k-y))
  have hs := le_abs_self ((k-y)*y)
  rw [abs_mul] at hs
  apply le_of_sq_le_sq _ (add_nonneg (span_pos y).le (abs_nonneg _))
  rw [span_square,add_sq,span_square,sq_abs]
  linarith only [hs,ht]

lemma extra_nonneg (k : ℝ) : 0 ≤ clipExtra k := by
  rw [clipExtra,clipWidth]
  linarith only [width_lip k (clipSkew k)]

end Zolotarev.Book
