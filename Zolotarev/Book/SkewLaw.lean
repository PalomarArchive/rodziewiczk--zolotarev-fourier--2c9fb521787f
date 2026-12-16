module
public import Zolotarev.Book.SkewBound
@[expose] public section

/-! The matching coin has signed skewness a−b, since its atoms are
a and −b with ab=1. The probability law may have either orientation. -/
noncomputable section
namespace Zolotarev.Book
open Set Real Direct MeasureTheory Match Phase
open Direct.Geometry (add_atoms mul_atoms period_mul)

def skewness (μ : Measure ℝ) := a μ-b μ

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma skew_span (h : Standard μ) : spanOf (skewness μ) = period μ := by
  apply (sq_eq_sq₀ (span_pos _).le (show 0 ≤ period μ by linarith [Joint.period_ge h])).mp
  rw [span_square,skewness,← add_atoms h]
  linarith only [mul_atoms h]

lemma skew_bias (h : Standard μ) : biasOf (skewness μ) = q μ-p μ := by
  rw [biasOf,skew_span h,skewness,a,b,period]
  have hp := h.r_pos
  field_simp

lemma skew_binary (h : Standard μ) (t : ℝ) :
    charFun (binary μ) t = skewCoin t (skewness μ) := by
  let k := skewness μ*(t/2)
  let w := spanOf (skewness μ)*(t/2)
  have hc : charFun (binary μ) t =
      p μ • Match.wave t (a μ) + q μ • Match.wave t (-b μ) := by
    rw [charFun_apply_real]
    exact h.binary_integral _
  have hw : w = (a μ+b μ)*(t/2) := by unfold w;rw [skew_span h,add_atoms h]
  have h₁ : t*a μ = k+w := by rw [hw];unfold k skewness;ring
  have h₂ : t*(-b μ) = k-w := by rw [hw];unfold k skewness;ring
  rw [hc,Complex.real_smul,Complex.real_smul]
  apply Complex.ext
  · rw [skew_re,skew_bias h]
    simp only [Complex.add_re,Complex.re_ofReal_mul,Frequency.wave_re,h₁,h₂,cos_add,cos_sub]
    change p μ*(cos k*cos w-sin k*sin w) + q μ*(cos k*cos w+sin k*sin w) =
      cos w*cos k+(q μ-p μ)*sin w*sin k
    linarith only [congrArg (fun z : ℝ => z*(cos k*cos w)) h.p_add_q]
  · have him (x y : ℝ) : (Match.wave x y).im = sin (x*y) := by
      simpa only [Match.wave,Complex.ofReal_mul] using Complex.exp_ofReal_mul_I_im (x*y)
    rw [skew_im,skew_bias h]
    simp only [Complex.add_im,Complex.im_ofReal_mul,him,h₁,h₂,sin_add,sin_sub]
    change p μ*(sin k*cos w+cos k*sin w) + q μ*(sin k*cos w-cos k*sin w) =
      cos w*sin k-(q μ-p μ)*sin w*cos k
    linarith only [congrArg (fun z : ℝ => z*(sin k*cos w)) h.p_add_q]

theorem skew_law (h : Standard μ) {t : ℝ} (ht : 0 ≤ t) (k : ℝ) :
    ‖charFun μ t-skewCoin t k‖ ≤ (excess μ + |skewness μ-k|)*t^3/6 := by
  have hh := h.charFun_bound t
  rw [skew_binary h,abs_of_nonneg ht] at hh
  refine (norm_sub_le_norm_sub_add_norm_sub _ (skewCoin t (skewness μ)) _).trans ?_
  linarith only [hh,skew_comparison ht k (skewness μ)]

end Zolotarev.Book
