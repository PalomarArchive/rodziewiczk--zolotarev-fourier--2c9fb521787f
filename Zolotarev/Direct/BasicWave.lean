module
public import Zolotarev.Direct.Frequency
public import Zolotarev.Direct.Power
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section

/-! Elementary facts about the two-point characteristic function and the
folded Fourier integrand. Shared by the two direct proofs. -/
noncomputable section
namespace Zolotarev.Direct
open Real Set

lemma onSegment {x y : ℝ} {f : ℝ → ℝ} (h : x ≤ y)
    (hd : ∀ t ∈ Icc x y, ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) : f x ≤ f y := by
  have hh (t : ℝ) (ht : t ∈ Icc x y) : HasDerivAt f (deriv f t) t ∧ 0 ≤ deriv f t := by
    obtain ⟨d,h₁,h₂⟩ := hd t ht
    rw [h₁.deriv]
    exact ⟨h₁,h₂⟩
  have hm : MonotoneOn f (Icc x y) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc _ _) (fun z hz => (hh _ hz).1.continuousAt.continuousWithinAt)
    (fun z hz => (hh _ (interior_subset hz)).1.hasDerivWithinAt)
    (fun z hz => (hh _ (interior_subset hz)).2)
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

def coin (b w : ℝ) : ℂ :=
  ⟨cos w*cos (b*w)+b*sin w*sin (b*w),cos w*sin (b*w)-b*sin w*cos (b*w)⟩

lemma sin_eq {w : ℝ} (hw : 0 < w) : sin w = w*sinc w := by
  rw [sinc_of_ne_zero hw.ne',mul_div_cancel₀ _ hw.ne']

lemma cos_eq {w : ℝ} (hw : w ∈ Icc 0 (π/2)) : cos w = (1-freq w)*sinc w := by
  rw [freq,sub_sub_cancel,div_mul_cancel₀ _ (sinc_positive hw).ne']

theorem coin_norm_sq (b w : ℝ) :
    ‖coin b w‖^2 = (cos w)^2+b^2*(sin w)^2 := by
  simp only [coin,Complex.sq_norm,Complex.normSq_apply]
  linear_combination ((cos w)^2+b^2*(sin w)^2) * sin_sq_add_cos_sq (b*w)

lemma sin_nat {x : ℝ} (hx : x ∈ Icc 0 (π/2)) : 0 ≤ sin x :=
  sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,pi_pos])

lemma cos_nat {x : ℝ} (hx : x ∈ Icc 0 (π/2)) : 0 ≤ cos x :=
  cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,pi_pos],hx.2⟩

lemma arg_mem {b w : ℝ} (hb : b ∈ Icc 0 1) (hw : w ∈ Icc 0 (π/2)) :
    b*w ∈ Icc 0 (π/2) :=
  ⟨mul_nonneg hb.1 hw.1,(mul_le_of_le_one_left hw.1 hb.2).trans hw.2⟩

lemma dcoin_im (b w : ℝ) :
    HasDerivAt (fun y => (coin b y).im) (-(1-b^2)*sin w*sin (b*w)) w := by
  have d := (hasDerivAt_id' w).const_mul b
  simp only [coin]
  convert ((hasDerivAt_cos w).mul d.sin).sub
    (((hasDerivAt_sin w).const_mul b).mul d.cos) using 1
  ring

def wave (w t a : ℝ) (Z : ℂ) : ℂ := (⟨w*a,1-a*t⟩ : ℂ)*Z-Complex.I
def side (w t a : ℝ) := (1-a)*√(w^2+t^2)
def loss (w t a : ℝ) (Z : ℂ) := ‖wave w t a Z‖+side w t a*‖Z‖

variable {a c v : ℝ} {z : ℂ}

theorem loss_anti (w t : ℝ) (h : a ≤ c) (Z : ℂ) : loss w t c Z ≤ loss w t a Z := by
  let d : ℂ := ⟨w,-t⟩
  have he : wave w t c Z = wave w t a Z + ((c-a : ℝ) : ℂ)*d*Z := by
    apply Complex.ext <;> simp [wave,d] <;> ring
  have hd : ‖d‖ = √(w^2+t^2) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg d)).mpr _ |>.symm
    simp [d,Complex.sq_norm,Complex.normSq_apply];ring
  have hl := norm_add_le (wave w t a Z) (((c-a : ℝ) : ℂ)*d*Z)
  rw [Complex.norm_mul,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h),hd] at hl
  rw [loss,loss,he,side,side]
  linarith only [hl]

def waveError (w a k : ℝ) (z : ℂ) := k*(1-z.re)-w*a*z.im

theorem wave_sq (w t a v : ℝ) (hz : ‖z‖ = 1) :
    ‖wave w t a (↑v*z)‖^2 = (w*a*v)^2+(1-(1-a*t)*v)^2+2*v*waveError w a (1-a*t) z := by
  simp only [wave,waveError,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  linear_combination ((w*a*v)^2+((1-a*t)*v)^2) * Power.circle hz

lemma loss_at (w t a : ℝ) (hv : 0 ≤ v) (hz : ‖z‖ = 1) :
    loss w t a (↑v*z) = ‖wave w t a (↑v*z)‖+side w t a*v := by
  rw [loss,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv,hz,mul_one]

end Zolotarev.Direct
