module
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Zolotarev.Book.Mixture
public import Zolotarev.Book.HalfLine
@[expose] public section

/-! No beta or gamma constants are needed. Integrate the derivative
of v (1−v²)^((m+2)/2) before comparing with the Gaussian mass. -/

noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory

namespace Caps

lemma power_exp (m : ℕ) {u : ℝ} (hu : u ≤ 1) :
    K m u ≤ exp (-((m:ℝ)/2*u)) := by
  have hh : √(1-u) ≤ exp (-(u/2)) := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [sq_sqrt (sub_nonneg.mpr hu),sq,← exp_add,show -(u/2) + -(u/2) = -u by ring]
    linarith only [add_one_le_exp (-u)]
  have he := pow_le_pow_left₀ (sqrt_nonneg _) hh m
  rw [← exp_nat_mul,show (m:ℝ)*-(u/2) = -(m/2*u) by ring] at he
  exact he

lemma moment0 (m : ℕ) : moment 0 m ≤ heatMass (m/2) 1 := by
  apply setIntegral_mono_on (compact_int
    ((continuous_id'.pow 0).mul ((K_cont m).comp (continuous_id'.pow 2))) _)
    (heat_finite _ _) measurableSet_Ioo
  intro v hv
  change v^0*K m (v^2) ≤ _
  rw [pow_zero,one_mul]
  exact power_exp m (pow_le_one₀ hv.1.le hv.2.le)

lemma part_derivative (m : ℕ) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => x*K (m+2) (x^2))
      (K (m+2) (v^2) - (m+2:ℝ)*(v^2*K m (v^2))) v := by
  have he : 0 < 1-v^2 := by nlinarith [hv.1,hv.2]
  have hs := sqrt_pos.mpr he
  convert (hasDerivAt_id' v).mul ((((hasDerivAt_pow 2 v).const_sub 1).sqrt he.ne').pow (m+2)) using 1
  · rfl
  norm_num [K,pow_succ]
  field_simp
  ring

lemma parts (m : ℕ) : (m+2:ℝ)*moment 2 m = moment 0 (m+2) := by
  have hc : Continuous (fun v => K (m+2) (v^2)) := (K_cont _).comp (continuous_id'.pow _)
  have he : Continuous (fun v => v^2*K m (v^2)) :=
    (continuous_id'.pow _).mul ((K_cont _).comp (continuous_id'.pow _))
  have hd : Continuous (fun v => K (m+2) (v^2) - (m+2:ℝ)*(v^2*K m (v^2))) :=
    hc.sub (continuous_const.mul he)
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_id'.mul hc).continuousOn (fun _ hv => part_derivative m hv)
    (hd.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at ht
  change (∫ v in Ioo (0:ℝ) 1, K (m+2) (v^2) - (m+2:ℝ)*(v^2*K m (v^2))) =
    1*K (m+2) ((1:ℝ)^2)-0*K (m+2) ((0:ℝ)^2) at ht
  rw [integral_sub (compact_int hc _) ((compact_int he _).const_mul _),
    integral_const_mul,show K (m+2) ((1:ℝ)^2)=0 by simp [K],mul_zero,zero_mul,sub_zero] at ht
  simpa only [moment,pow_zero,one_mul] using (sub_eq_zero.mp ht).symm

lemma moment2 (m : ℕ) : cubeRate ((m+2)/2)*moment 2 m ≤ 1/4 := by
  have hm : 0 < (m+2:ℝ)/2 := by positivity
  have hh := (mul_le_mul_of_nonneg_left (moment0 (m+2)) (unit_pos (by positivity)).le)
  push_cast at hh
  have he := hh.trans (heat_mass_le hm 1)
  rw [← parts] at he
  unfold cubeRate
  linarith only [he]

end Caps
end Zolotarev.Book
