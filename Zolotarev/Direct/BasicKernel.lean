module
public import Zolotarev.Direct.BasicWave
public import Zolotarev.Support.ExtractedMajorant
@[expose] public section

/-! Identify the two moduli with the two halves of the Prawitz kernel. -/
noncomputable section
namespace Zolotarev.Direct
open Real Set BerryEsseen

def folded (s g : ℝ) (F : ℂ) :=
  ‖prawitzKernelK2 s*F-Complex.I*↑(g/(π*s))‖+‖prawitzKernelK2 (1-s)‖*‖F‖

lemma kernel_parts (s : ℝ) :
    (prawitzKernelK2 s).re = 1-s ∧ (prawitzKernelK2 s).im = prawitzCotReal s := by
  simp [prawitzKernelK2,prawitzKernelK]
  ring

lemma cot_freq {s : ℝ} (hs : 0 < s) : freq (π*s) = 1-π*s*(cos (π*s)/sin (π*s)) := by
  rw [freq,Real.sinc_of_ne_zero (mul_pos pi_pos hs).ne',div_div_eq_mul_div]
  ring

lemma kernel_left {s : ℝ} (hs : 0 < s) :
    (↑(π*s) : ℂ)*prawitzKernelK2 s = ⟨π*s*(1-s),1-(1-s)*freq (π*s)⟩ := by
  apply Complex.ext
  · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,(kernel_parts s).1]
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,(kernel_parts s).2,
    prawitzCotReal,cot_freq hs]
  change π*s*_ = 1-(1-s)*(1-π*s*(cos (π*s)/sin (π*s)))
  rw [mul_add,show π*s*(1/π) = s by field_simp]
  ring

lemma kernel_right {s : ℝ} (hs : 0 < s) :
    π*s*‖prawitzKernelK2 (1-s)‖ = side (π*s) (freq (π*s)) (1-s) := by
  have he : π*s*prawitzCotReal (1-s) = s*freq (π*s) := by
    rw [prawitzCotReal,show π*(1-s) = π-π*s by ring,Real.cos_pi_sub,Real.sin_pi_sub,
      cot_freq hs,mul_add,show π*s*(1/π) = s by field_simp]
    ring
  have h := mul_pos pi_pos hs
  have hp : 0 ≤ side (π*s) (freq (π*s)) (1-s) := by rw [side,sub_sub_cancel]; positivity
  apply (sq_eq_sq₀ (by positivity) hp).mp
  rw [side,sub_sub_cancel,mul_pow,Complex.sq_norm,Complex.normSq_apply,
    (kernel_parts _).1,(kernel_parts _).2,sub_sub_cancel,mul_pow s,Real.sq_sqrt (by positivity)]
  linarith only [congrArg (fun y : ℝ => y^2) he]

lemma folded_eq {s g : ℝ} (hs : 0 < s) (hg : 0 < g) {F Z : ℂ} (he : (g : ℂ)*Z = F) :
    π*s*folded s g F = g*loss (π*s) (freq (π*s)) (1-s) Z := by
  have hw := mul_pos pi_pos hs
  have hid : (↑(π*s) : ℂ)*(prawitzKernelK2 s*F-Complex.I*↑(g/(π*s))) =
      ↑g*wave (π*s) (freq (π*s)) (1-s) Z := by
    rw [wave,← kernel_left hs,← he,Complex.ofReal_div]
    have hh : (↑(π*s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
    field_simp
  have hnorm := congrArg (fun x : ℂ => ‖x‖) hid
  simp only [Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,abs_of_pos hg] at hnorm
  rw [loss,folded,mul_add,mul_add,hnorm,← mul_assoc, kernel_right hs,← he,Complex.norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
  ring

end Zolotarev.Direct
