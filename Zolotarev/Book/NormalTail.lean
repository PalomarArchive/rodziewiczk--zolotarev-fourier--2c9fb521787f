module
public import Zolotarev.Book.Total
public import Zolotarev.Direct.SingleGaussian
public import BerryEsseen.Analysis.GaussianCdfBounds
@[expose] public section

/-! The reserve in the Gaussian tail depends on n alone. -/
noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory BerryEsseen

lemma heat_tail_eq {T d : ℝ} (hT : 0 < T) (hd : 0 ≤ d) :
    heatTail T d = gaussianCDF (-(√(2*T)*d)) := by
  let a := √(2*T)
  have he (v : ℝ) : HasDerivAt (fun w => √(2*π)*gaussianCDF (a*w))
      (a*heat T v) v := by
    convert (Direct.Single.normal_deriv (a*v)).comp v
      ((hasDerivAt_id' v).const_mul a) using 1
    · rfl
    rw [mul_one,mul_comm,heat,mul_pow,show a^2 = 2*T from sq_sqrt (by positivity)]
    congr 2
    ring
  have hc : Continuous (fun w => a*heat T w) := continuous_const.mul (heat_cont T)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => he v) (hc.intervalIntegrable 0 d)
  rw [intervalIntegral.integral_of_le hd,integral_Ioc_eq_integral_Ioo,integral_const_mul,
    mul_zero,Direct.Single.at_zero] at hh
  have ha : √(2*π)*unitRate T = a := by
    rw [unitRate,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),show a = √2*√T from sqrt_mul (by norm_num) T]
    field_simp
  rw [heatTail,heatMass,gaussianCDF_neg]
  apply mul_left_cancel₀ (by positivity : √(2*π) ≠ 0)
  rw [mul_sub,← mul_assoc,ha]
  exact by change _ = √(2*π)*(1-gaussianCDF (a*d)); linarith only [hh]

def η (n : ℕ) := (1-2/π)*gaussianCDF (-(π*√(n:ℝ)/2))

lemma eta_pos (n : ℕ) : 0 < η n := by
  have h : (2:ℝ)/π < 1 := (div_lt_one pi_pos).mpr (by linarith only [pi_gt_three])
  exact mul_pos (sub_pos.mpr h) (gaussianCDF_pos _)

namespace Law
variable (s : Law) {n : ℕ}

lemma twoT (n : ℕ) : 2*s.T n = (n:ℝ)*s.ξ^2 := by rw [T,halfN]; ring

lemma eta_le (hn : 2 ≤ n) : η n ≤ (1-2/π)*heatTail (s.T n) (π/2) := by
  have h : (2:ℝ)/π < 1 := (div_lt_one pi_pos).mpr (by linarith only [pi_gt_three])
  rw [η,heat_tail_eq (s.Tpos hn) (by positivity),s.twoT]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h.le)
  refine measureReal_mono (Iic_subset_Iic.mpr ?_)
  rw [sqrt_mul (Nat.cast_nonneg _),sqrt_sq s.xi_range.1.le,neg_le_neg_iff]
  linarith only [mul_le_mul_of_nonneg_left s.xi_range.2
    (by positivity : 0 ≤ π*√(n:ℝ))]

end Law
end Zolotarev.Book
