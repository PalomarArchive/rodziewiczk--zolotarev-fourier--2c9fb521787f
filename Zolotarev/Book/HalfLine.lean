module
public import Zolotarev.Book.Dilation
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
@[expose] public section

/-! Gaussian mass and second moment on a finite interval. The discarded
endpoint in the second moment has the right sign. -/
noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory

def unitRate (T : ℝ) := √T/√π
def cubeRate (T : ℝ) := T * unitRate T
def heatMass (T d : ℝ) := ∫ w in Ioo (0:ℝ) d, heat T w
def heatTail (T d : ℝ) := 1/2 - unitRate T * heatMass T d
def heatSecond (T d : ℝ) := ∫ w in Ioo (0:ℝ) d, w^2*heat T w

variable {T d : ℝ}

lemma unit_pos (hT : 0 < T) : 0 < unitRate T := by unfold unitRate; positivity
lemma cube_pos (hT : 0 < T) : 0 < cubeRate T := mul_pos hT (unit_pos hT)

lemma heat_int (hT : 0 < T) : Integrable (heat T) := by
  have h := integrable_exp_neg_mul_sq hT
  simp only [neg_mul] at h
  exact h

lemma heat_half (hT : 0 < T) :
    unitRate T*(∫ w in Ioi (0:ℝ), heat T w) = 1/2 := by
  have he := integral_gaussian_Ioi T
  simp only [neg_mul] at he
  change (∫ w in Ioi (0:ℝ), heat T w) = _ at he
  rw [unitRate,he,sqrt_div pi_pos.le]
  field_simp

lemma heat_mass_le (hT : 0 < T) (d : ℝ) :
    unitRate T * heatMass T d ≤ 1/2 := by
  rw [← heat_half hT]
  apply mul_le_mul_of_nonneg_left _ (unit_pos hT).le
  apply setIntegral_mono_set (heat_int hT).integrableOn
  · exact Filter.Eventually.of_forall fun w => (heat_pos T w).le
  · exact Filter.Eventually.of_forall fun _ hw => hw.1

lemma tail_nonneg (hT : 0 < T) (d : ℝ) : 0 ≤ heatTail T d :=
  sub_nonneg.mpr (heat_mass_le hT d)

lemma second_finite (T d : ℝ) :
    IntegrableOn (fun w => w^2*heat T w) (Ioo 0 d) :=
  (((continuous_id'.pow 2).mul (heat_cont T)).continuousOn.integrableOn_Icc).mono_set
    Ioo_subset_Icc_self

lemma second_by_parts (T : ℝ) (hd : 0 ≤ d) :
    heatMass T d-2*T*heatSecond T d = d*heat T d := by
  have he (v : ℝ) : HasDerivAt (fun w => w*heat T w)
      (heat T v-2*T*(v^2*heat T v)) v := by
    convert (hasDerivAt_id' v).mul (heat_deriv T v) using 1
    ring
  have hc : Continuous (fun v => heat T v-2*T*(v^2*heat T v)) :=
    (heat_cont T).sub (continuous_const.mul ((continuous_id'.pow 2).mul (heat_cont T)))
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => he v) (hc.intervalIntegrable 0 d)
  rw [intervalIntegral.integral_of_le hd,integral_Ioc_eq_integral_Ioo,
    integral_sub (heat_finite T d) ((second_finite T d).const_mul _),
    integral_const_mul,zero_mul,sub_zero] at ht
  exact ht

theorem second_le (hT : 0 < T) (hd : 0 ≤ d) :
    cubeRate T * heatSecond T d ≤ 1/4 := by
  have he := mul_nonneg (unit_pos hT).le (mul_nonneg hd (heat_pos T d).le)
  rw [← second_by_parts T hd] at he
  unfold cubeRate
  linarith only [he,heat_mass_le hT d]

end Zolotarev.Book
