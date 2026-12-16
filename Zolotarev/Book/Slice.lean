module
public import Zolotarev.Book.Caps
@[expose] public section

/-! Quadratic substitution in the beta integral. Even a half-integer
exponent becomes a continuous mixture on a compact interval. -/

noncomputable section
namespace Zolotarev.Book
open Real Set MeasureTheory

namespace Caps

lemma moment_pos (d m : ℕ) : 0 < moment d m := by
  unfold moment
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_pos zero_lt_one
    (((continuous_id'.pow d).mul ((K_cont m).comp (continuous_id'.pow 2))).continuousOn)
    (fun x hx => mul_nonneg (pow_nonneg hx.1.le _) (K0 _ _)) ?_
  refine ⟨1/2,by norm_num,?_⟩
  have hh : 0 < (1:ℝ)-(1/2)^2 := by norm_num
  dsimp only [K]
  positivity

lemma scaled_cap {a : ℝ} (ha : 0 < a) (x : ℝ) :
    K 12 (1-a+x) = (√a)^12*K 12 (x/a) := by
  have he : 1-(1-a+x) = a*(1-x/a) := by field_simp;ring
  rw [K,K,he,sqrt_mul ha.le,mul_pow]

lemma slice (d : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (∫ t in Ioo (0:ℝ) 1, t^d*K 12 (y+t^2)) = K (d+13) y*moment d 12 := by
  rcases le_or_gt 1 y with h | h
  · have hh (t : ℝ) : K 12 (y+t^2) = 0 := K12_cut (by linarith [sq_nonneg t])
    simp_rw [hh]
    simp [K,Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h)]
  let a := 1-y
  have ha : 0 < a := sub_pos.mpr h
  let s := √a
  have hs : 0 < s := by unfold s;positivity
  have he : s^2 = a := sq_sqrt ha.le
  have hu : s ≤ 1 := sqrt_le_one.mpr (by unfold a;linarith)
  have ht := scale_Ioo (fun t => t^d*K 12 (y+t^2)) zero_le_one hs.le
  rw [mul_one] at ht
  rw [cutoff hu (by
    intro x h₁ _
    have hl := pow_le_pow_left₀ hs.le h₁ 2
    have hh : 1 ≤ y+x^2 := by rw [he] at hl; unfold a at hl;linarith
    rw [K12_cut hh,mul_zero]),← ht]
  have hw (v : ℝ) : (s*v)^d*K 12 (y+(s*v)^2) =
      (s^d*s^12)*(v^d*K 12 (v^2)) := by
    have hk : K 12 (y+(s*v)^2) = s^12*K 12 (v^2) := by
      have hh := scaled_cap ha ((s*v)^2)
      rw [show 1-a = y by unfold a;ring,show (s*v)^2/a = v^2 by
          rw [mul_pow,he,mul_div_cancel_left₀ _ ha.ne']] at hh
      exact hh
    rw [hk,mul_pow]; ring
  simp_rw [hw]
  rw [integral_const_mul]
  change s*(s^d*s^12*moment d 12) = s^(d+13)*moment d 12
  rw [pow_add]
  ring

lemma rectangle_int {h : ℝ} {f : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry f)) :
    Integrable (Function.uncurry f)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (volume.restrict (Ioo 0 h))) := by
  rw [Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

def blend (d : ℕ) (W q : ℝ → ℝ) (z t v : ℝ) :=
  t^d*(W v*K 12 (t^2+z*q v))

lemma blend_cont {W q : ℝ → ℝ} (hw : Continuous W) (hq : Continuous q) (d : ℕ) (z : ℝ) :
    Continuous (Function.uncurry (blend d W q z)) := by
  unfold Function.uncurry blend K
  fun_prop

theorem mixture {h z : ℝ} {W q : ℝ → ℝ}
    (hw : Continuous W) (hq : Continuous q) (h0 : ∀ v ∈ Icc 0 h, 0 ≤ q v)
    (hz : 0 < z) (d : ℕ) :
    (∫ t in Ioo (0:ℝ) 1, ∫ v in Ioo (0:ℝ) h, blend d W q z t v) =
      mass h W q (d+13) z * moment d 12 := by
  rw [integral_integral_swap (rectangle_int (blend_cont hw hq d z)),mass,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  dsimp only
  have h (t : ℝ) : blend d W q z t v = W v*(t^d*K 12 (z*q v+t^2)) := by
    rw [blend,add_comm (t^2)];ring
  simp_rw [h]
  rw [integral_const_mul,slice d (mul_nonneg hz.le (h0 v (Ioo_subset_Icc_self hv))),mul_assoc]

end Caps
end Zolotarev.Book
