module
public import Zolotarev.Truncated
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
@[expose] public section

/-!
Characteristic modulus on the low band. We also obtain the exact cosine
identity for an independent pair, used on the high band.
-/

noncomputable section
namespace Zolotarev.Frequency

open MeasureTheory Match Phase Truncation
open scoped Real ComplexConjugate

lemma wave_sub (t x y : ℝ) :
    wave t x * conj (wave t y) = wave t (x-y) := by
  unfold wave
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  ring

lemma wave_re (t x : ℝ) : (wave t x).re = Real.cos (t*x) := by
  simpa only [wave,Complex.ofReal_mul] using Complex.exp_ofReal_mul_I_re (t*x)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm : Standard μ)

theorem mean_cos (t : ℝ) :
    Eval (μ.prod μ) (fun z => Real.cos (t*(z.1-z.2))) (‖charFun μ t‖^2) := by
  have he (x : ℝ) : wave (-t) x = conj (wave t x) := by
    simpa [wave] using (wave_sub t 0 x).symm
  have hi := (wave_int (μ := μ) t).mul_prod (wave_int (μ := μ) (-t))
  have eh : (fun z : ℝ × ℝ => wave t z.1 * wave (-t) z.2) =
      fun z => wave t (z.1-z.2) := by funext z; rw [he,wave_sub]
  have hi' := hi
  rw [eh] at hi'
  have he' : (∫ z, wave t (z.1-z.2) ∂μ.prod μ) = (‖charFun μ t‖^2 : ℝ) := by
    rw [← eh,integral_prod_mul]
    have hc (u : ℝ) : (∫ x, wave u x ∂μ) = charFun μ u := (charFun_apply_real u).symm
    rw [hc,hc,charFun_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hr := integral_re hi'
  simp only [RCLike.re_to_complex,wave_re,he',Complex.ofReal_re] at hr
  refine ⟨?_,hr⟩
  simpa only [RCLike.re_to_complex,wave_re] using hi'.re

include hm in
theorem binary_square (t : ℝ) :
    ‖charFun (binary μ) t‖^2 = 1 - 2*r μ^2*(1 - Real.cos (t*period μ)) := by
  have ht : a μ - -b μ = period μ := by
    unfold a b period
    rw [sub_neg_eq_add,← add_div,add_comm,hm.p_add_q]
  have hw (x : ℝ) : Complex.normSq (wave t x) = 1 := by
    rw [Complex.normSq_eq_norm_sq,wave_norm,one_pow]
  have hc : charFun (binary μ) t = p μ • wave t (a μ) + q μ • wave t (-b μ) := by
    rw [charFun_apply_real]
    exact hm.binary_integral _
  have hx : ((p μ:ℂ)*wave t (a μ) * conj ((q μ:ℂ)*wave t (-b μ))).re =
      p μ * q μ * Real.cos (t*period μ) := by
    rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,
      wave_sub,ht]
    simp [wave_re]
  rw [hc, Complex.real_smul,Complex.real_smul,← Complex.normSq_eq_norm_sq,
    Complex.normSq_add,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,
    Complex.normSq_ofReal,hw,hw,hx,hm.r_sq]
  nlinarith only [congrArg (fun x : ℝ => x^2) hm.p_add_q]

lemma one_cos (x : ℝ) : 1 - Real.cos x = 2*Real.sin (x/2)^2 := by
  have hh := Real.cos_two_mul' (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  linarith [Real.sin_sq_add_cos_sq (x/2)]

lemma scaled_cos {x u : ℝ} (hx : 0 ≤ x) (hπ : x ≤ 2*π)
    (hu : 0 ≤ u) (hv : u ≤ 1) :
    u^2 * (1 - Real.cos x) ≤ 1 - Real.cos (u*x) := by
  have hs : x/2 ∈ Set.Icc (0:ℝ) π := ⟨by linarith, by linarith⟩
  have ho : (0:ℝ) ∈ Set.Icc (0:ℝ) π := ⟨le_rfl,Real.pi_pos.le⟩
  have h := strictConcaveOn_sin_Icc.concaveOn.2 hs ho hu
    (sub_nonneg.mpr hv) (show u+(1-u)=1 by ring)
  simp only [smul_eq_mul,Real.sin_zero,mul_zero,add_zero,← mul_div_assoc] at h
  have hn := mul_nonneg hu (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2)
  rw [one_cos,one_cos]
  nlinarith only [pow_le_pow_left₀ hn h 2]

include hm in
theorem low {t D : ℝ} (ht : 0 ≤ t) (hπ : t*D ≤ 2*π) (hD : period μ ≤ D) :
    ‖charFun μ t‖ ≤ Real.sqrt (1 - 2*(1 - Real.cos (t*D))/D^2) + excess μ*t^3/6 := by
  have hr := hm.r_pos
  have hp : 0 < period μ := one_div_pos.mpr hr
  have hd := hp.trans_le hD
  have hh := scaled_cos (mul_nonneg ht hd.le) hπ (div_nonneg hp.le hd.le)
    ((div_le_one hd).mpr hD)
  rw [show period μ / D * (t*D) = t*period μ by field_simp] at hh
  have he : ‖charFun (binary μ) t‖ ≤ Real.sqrt (1 - 2*(1 - Real.cos (t*D))/D^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [binary_square hm]
    unfold period at *
    field_simp at hh ⊢
    linarith
  have hs := hm.charFun_bound t
  rw [abs_of_nonneg ht] at hs
  have hb := norm_sub_norm_le (charFun μ t) (charFun (binary μ) t)
  linarith

end Zolotarev.Frequency
