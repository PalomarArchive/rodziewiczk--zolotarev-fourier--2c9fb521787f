module
public import Zolotarev.Book.Profiles
@[expose] public section

/-! The dilation cost from the Gaussian limit of the first row. -/
noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory

variable {z : ℝ}

theorem weight_one_le (hz : 0 < z) :
    unitRate z*(∫ v in Ioo (0:ℝ) 1, weightOne v*heat z v) ≤ 3/14 := by
  have h := standardProfile.gaussian hz
  rw [show (3:ℝ)/7/2 = 3/14 by norm_num] at h
  exact h

lemma rate_scaled (hz : 0 < z) {d : ℝ} (hd : 0 < d) :
    unitRate (z*d^2) = unitRate z * d := by
  rw [unitRate,unitRate,sqrt_mul hz.le,sqrt_sq hd.le]
  ring

lemma one_scaled (hz : 0 < z) :
    unitRate z*(∫ w in Ioo (0:ℝ) (π/2), weightOne (2*w/π)*heat z w) ≤ 3/14 := by
  have hd : 0 < π/2 := by positivity
  have hs := scale_Ioo (fun w => weightOne (2*w/π)*heat z w)
    (d:=1) zero_le_one hd.le
  rw [mul_one] at hs
  rw [← hs,← mul_assoc,← rate_scaled hz hd]
  have he (v : ℝ) : weightOne (2*(π/2*v)/π)*heat z (π/2*v) =
      weightOne v*heat (z*(π/2)^2) v := by
    rw [show 2*(π/2*v)/π = v by field_simp,heat,heat,mul_pow,← mul_assoc]
  simp_rw [he]
  exact weight_one_le (by positivity)

lemma radius_cost_le (hz : 0 < z) :
    unitRate z*(∫ w in Ioo (0:ℝ) (π/2), radiusCost w*heat z w) +
      (2/π)*heatTail z (π/2) ≤ 23/42 := by
  have hc : Continuous (fun w => weightOne (2*w/π)*heat z w) := by
    unfold weightOne heat
    fun_prop (disch := exact pi_pos.ne')
  have hi : IntegrableOn (fun w => weightOne (2*w/π)*heat z w) (Ioo 0 (π/2)) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  unfold radiusCost
  simp_rw [add_mul]
  rw [integral_add ((heat_finite z (π/2)).const_mul _) hi,integral_const_mul]
  have h2 : (2:ℝ)/π ≤ 2/3 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) pi_gt_three.le
  have ht := mul_le_mul_of_nonneg_right h2 (tail_nonneg hz (π/2))
  unfold heatTail heatMass at ht ⊢
  linarith only [ht,one_scaled hz]

theorem dilation_price {τ : ℝ} (ht : τ ∈ Ioc (0:ℝ) 1) (hz : 0 < z) :
    unitRate z*(radTotal 1 z-τ*radTotal τ z) +
      (1-τ)*(2/π)*heatTail z (π/2) ≤ (1-τ)*(23/42) := by
  have h₁ := mul_le_mul_of_nonneg_left (dilation_bound ht hz.le) (unit_pos hz).le
  have h₂ := mul_le_mul_of_nonneg_left (radius_cost_le hz) (sub_nonneg.mpr ht.2)
  linarith only [h₁,h₂]

end Zolotarev.Book
