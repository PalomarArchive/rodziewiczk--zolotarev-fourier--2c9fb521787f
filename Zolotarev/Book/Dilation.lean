module
public import Zolotarev.Book.PrimitiveScale
public import Zolotarev.Book.KernelSize
@[expose] public section

/-! The integral of R(w) − τ R(τw) against a decreasing positive weight
is a positive functional of R. No quotient by 1−τ is used. -/
noncomputable section
namespace Zolotarev.Book
open Real Direct Set MeasureTheory

variable {T τ d : ℝ}

lemma scale_Ioo (f : ℝ → ℝ) (hd : 0 ≤ d) (ht : 0 ≤ τ) :
    τ*(∫ w in Ioo (0:ℝ) d, f (τ*w)) = ∫ w in Ioo (0:ℝ) (τ*d), f w := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := d) f τ
  rw [smul_eq_mul,mul_zero,intervalIntegral.integral_of_le hd,
    intervalIntegral.integral_of_le (mul_nonneg ht hd),
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at he
  exact he

lemma scale_mem (ht : τ ∈ Ioc (0:ℝ) 1) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) d) :
    τ*w ∈ Ioo (0:ℝ) d :=
  ⟨mul_pos ht.1 hw.1,(mul_le_of_le_one_left hw.1.le ht.2).trans_lt hw.2⟩

lemma dilate_pos {f : ℝ → ℝ} (ht : τ ∈ Ioc (0:ℝ) 1) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (hf : ∀ w ∈ Ioo (0:ℝ) d, 0 ≤ f w)
    (hi : ∀ v ∈ Ioc (0:ℝ) 1, ∀ U : ℝ,
      IntegrableOn (fun w => f (v*w)*heat U w) (Ioo 0 d)) :
    τ*(∫ w in Ioo (0:ℝ) d, f (τ*w)*heat T w) ≤ ∫ w in Ioo (0:ℝ) d, f w*heat T w := by
  have h₀ : IntegrableOn (fun w => f w*heat T w) (Ioo 0 d) := by
    simpa using hi 1 ⟨zero_lt_one,le_rfl⟩ T
  have h₁ : IntegrableOn (fun w => f (τ*w)*heat T (τ*w)) (Ioo 0 d) := by
    have hh : ∀ w, heat T (τ*w) = heat (T*τ^2) w := by
      intro w
      rw [heat,heat,mul_pow,← mul_assoc]
    simp_rw [hh]
    exact hi τ ht _
  calc
    _ ≤ τ*(∫ w in Ioo (0:ℝ) d, f (τ*w)*heat T (τ*w)) := by
      apply mul_le_mul_of_nonneg_left _ ht.1.le
      apply setIntegral_mono_on (hi τ ht T) h₁ measurableSet_Ioo
      intro w hw
      apply mul_le_mul_of_nonneg_left _ (hf _ (scale_mem ht hw))
      apply exp_le_exp.mpr
      exact neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg ht.1.le hw.1.le) (mul_le_of_le_one_left hw.1.le ht.2) _) hT)
    _ = ∫ w in Ioo (0:ℝ) (τ*d), f w*heat T w :=
      scale_Ioo (fun w => f w*heat T w) hd ht.1.le
    _ ≤ _ := by
      apply setIntegral_mono_set h₀
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
        exact mul_nonneg (hf _ hw) (heat_pos T w).le
      · exact Filter.Eventually.of_forall fun _ hw =>
          Ioo_subset_Ioo_right (mul_le_of_le_one_left hd ht.2) hw

lemma R_meas : Measurable R := by
  have hh : Measurable sinc := continuous_sinc.measurable
  unfold R arm freq
  fun_prop

lemma R_finite (ht : τ ∈ Ioc (0:ℝ) 1) (T : ℝ) :
    IntegrableOn (fun w => R (τ*w)*heat T w) (Ioo 0 (π/2)) := by
  have hc : Measurable (fun w => R (τ*w)*heat T w) :=
    (R_meas.comp (measurable_const.mul measurable_id)).mul (heat_cont T).measurable
  refine ((heat_finite T (π/2)).const_mul (19/16)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  have hy := scale_mem ht hw
  have hg := (heat_pos T w).le
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (R_nonneg _ hy.1.le) hg)]
  exact mul_le_mul_of_nonneg_right (R_upper ⟨hy.1,hy.2.le⟩) hg

end Zolotarev.Book
