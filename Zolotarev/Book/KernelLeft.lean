module
public import Zolotarev.Book.KernelSize
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section

/-! The maximum of the quartic envelope occurs at s = 1/4. -/
noncomputable section
namespace Zolotarev.Book
open Real Direct Set

lemma upper_x {w : ℝ} (hw : w ∈ Ioc 0 (π/2)) :
    w^2 ≤ 3*freq w-freq w^2/2 := by
  have hh := freq_upper (Ioc_subset_Icc_self hw)
  norm_num [upperRate,ratio] at hh
  have hi := mul_le_mul_of_nonneg_right (freq_range (Ioc_subset_Icc_self hw)).2
    (sq_nonneg (freq w))
  linarith only [hh,hi,sq_nonneg (freq w)]

lemma bracket {s t x : ℝ} (hs : s ∈ Icc (0:ℝ) (1/2)) (ht : 0 ≤ t)
    (hu : t ≤ 4*s^2) (hx : x ≤ 3*t-t^2/2) :
    (1-s)*(x+t^2)-2*t ≤ x*(1/3-5*s/6) := by
  have hh : (2/3-11*s/12)*t ≤ s/2 := by
    have ha := mul_le_mul_of_nonneg_left hu (by linarith [hs.2] : 0 ≤ 2/3-11*s/12)
    linarith only [ha,mul_nonneg hs.1 (sq_nonneg (11*s-4)),hs.1]
  linarith only [mul_le_mul_of_nonneg_left hh ht,
    mul_le_mul_of_nonneg_left hx (by linarith [hs.2] : 0 ≤ 2/3-s/6)]

lemma quartic_max {s : ℝ} (hs : s ∈ Icc (0:ℝ) (1/2)) :
    s^2*(1-s)*(2-5*s) ≤ 9/256 := by
  have h : 0 ≤ 9+72*s-80*s^2 := by nlinarith only [hs.1,hs.2]
  linarith only [mul_nonneg (sq_nonneg (1-4*s)) h]

theorem left_weight {w : ℝ} (hw : w ∈ Ioc 0 (π/2)) :
    (w*(1-w/π))^2+(1-(1-w/π)*freq w)^2 ≤ (33/32:ℝ)^2 := by
  let s := w/π
  have hs : s ∈ Icc (0:ℝ) (1/2) :=
    ⟨div_nonneg hw.1.le pi_pos.le,(div_le_iff₀ pi_pos).mpr (by linarith [hw.2])⟩
  have hb := bracket hs (freq_pos hw).le (freq_pi hw) (upper_x hw)
  have he : w^2 = π^2*s^2 := by rw [← mul_pow,mul_div_cancel₀ _ pi_pos.ne']
  have hi := mul_le_mul_of_nonneg_left (quartic_max hs) (sq_nonneg π)
  rw [← mul_assoc,← mul_assoc,← he] at hi
  change (w*(1-s))^2+(1-(1-s)*freq w)^2 ≤ _
  have hp : π^2 ≤ 10 := by nlinarith only [pi_pos,pi_lt_d2]
  linarith only [hp,hi,mul_le_mul_of_nonneg_left hb
    (by linarith [hs.2] : 0 ≤ 1-s)]

end Zolotarev.Book
