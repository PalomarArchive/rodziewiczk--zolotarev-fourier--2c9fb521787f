module
public import Zolotarev.Book.Stretch
@[expose] public section

/-! A common polynomial weight for the dilation term and the reflected
characteristic function. The endpoint t(π/2) = 1 fixes the scale. -/
noncomputable section
namespace Zolotarev.Book
open Real Direct Set

def upperR (w : ℝ) := 1+2/3*(w/π)^2+14/45*(w/π)^4
def reflectWeight (s : ℝ) := s+3/4*s^3

lemma freq_rate {u w : ℝ} (hu : 0 < u) (huw : u ≤ w) (hw : w ≤ π/2) :
    freq u/u^2 ≤ freq w/w^2 := by
  apply onSegment (f := fun x => freq x/x^2) huw
  intro x hx
  have hc : x ∈ Ioc 0 (π/2) := ⟨hu.trans_le hx.1,hx.2.trans hw⟩
  have h := hc.1
  refine ⟨_,(dfreq hc).fun_div (hasDerivAt_pow 2 x) (pow_pos h 2).ne',?_⟩
  have he : 2*freq x+2*freq x^2/5 ≤ speed x :=
    (Band.mk 0 x ⟨by norm_num,by norm_num⟩ hc).speed_lo
  norm_num
  field_simp
  linarith only [he,sq_nonneg (freq x)]

lemma freq_pi {w : ℝ} (hw : w ∈ Ioc 0 (π/2)) : freq w ≤ 4*(w/π)^2 := by
  have hp := hw.1
  have hh := freq_rate hp hw.2 le_rfl
  rw [freq_end] at hh
  have := pi_pos
  field_simp at hh ⊢
  linarith only [hh]

lemma R_bounds {w : ℝ} (hw : w ∈ Ioc 0 (π/2)) : R w ∈ Icc (1:ℝ) (upperR w) := by
  refine ⟨(one_le_div hw.1).mpr (arm_ge w),?_⟩
  let a : Band := ⟨0,w,⟨by norm_num,by norm_num⟩,hw⟩
  apply a.R_le.trans
  have ht : a.p.t ≤ 4*(w/π)^2 := freq_pi hw
  change _ ≤ upperR w
  norm_num [Point.R,radius,ratio,upperR]
  have he := pow_le_pow_left₀ a.p.t0.le ht 2
  linarith only [ht,he]

lemma R_quadratic {w : ℝ} (hw : w ∈ Ioc 0 (π/2)) :
    R w ≤ 1+3/4*(w/π)^2 := by
  refine (R_bounds hw).2.trans ?_
  have hi : w/π ≤ 1/2 := (div_le_iff₀ pi_pos).mpr (by linarith [hw.2])
  have he := pow_le_pow_left₀ (div_nonneg hw.1.le pi_pos.le) hi 2
  unfold upperR
  nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (w/π)),sq_nonneg (w/π)]

lemma R_nonneg (w : ℝ) (hw : 0 ≤ w) : 0 ≤ R w :=
  div_nonneg (arm_nonneg _) hw

lemma R_upper {w : ℝ} (hw : w ∈ Ioc 0 (π/2)) : R w ≤ 19/16 := by
  refine (R_quadratic hw).trans ?_
  have hi : w/π ≤ 1/2 := (div_le_iff₀ pi_pos).mpr (by linarith [hw.2])
  nlinarith only [hi,div_nonneg hw.1.le pi_pos.le]

lemma reflected {w : ℝ} (hw : w ∈ Ioc 0 (π/2)) :
    w/π*R w ≤ reflectWeight (w/π) := by
  refine (mul_le_mul_of_nonneg_left (R_quadratic hw)
    (div_nonneg hw.1.le pi_pos.le)).trans_eq ?_
  unfold reflectWeight
  ring

end Zolotarev.Book
