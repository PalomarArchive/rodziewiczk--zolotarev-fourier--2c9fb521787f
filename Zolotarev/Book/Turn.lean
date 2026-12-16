module
public import Zolotarev.Book.Stretch
@[expose] public section

/-! Rotating the stretched vector. The whole cost comes from the positive
part of Re z − y. In this case the first modulus is at least y r/2. -/
noncomputable section
namespace Zolotarev.Book
open Real Direct Set

def distAt (y : ℝ) (z : ℂ) (w t : ℝ) := ‖wave w t (1/2) (↑y*z)‖

lemma distAt_nonneg (y : ℝ) (z : ℂ) (w t : ℝ) : 0 ≤ distAt y z w t := norm_nonneg _

lemma distAt_sq {z : ℂ} (hz : ‖z‖ = 1) (y w t : ℝ) :
    distAt y z w t ^2 =
      y^2*(w^2+t^2)/4+(1-y)^2+2*y*(1-z.re)+y*(t*(z.re-y)-w*z.im) := by
  rw [distAt,wave_sq _ _ _ _ hz,waveError]
  ring

lemma distAt_floor {z : ℂ} {w t y r : ℝ} (hz : ‖z‖ = 1) (hi : z.im ≤ 0)
    (hy : 0 ≤ y) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (he : w^2+t^2 = r^2) (hc : 0 ≤ z.re-y) :
    y*r/2 ≤ distAt y z w t := by
  have ha := sub_nonneg.mpr ((le_abs_self z.re).trans (Power.unit_re hz))
  have hs := sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hw hi).trans (mul_nonneg ht hc))
  apply le_of_sq_le_sq _ (distAt_nonneg _ _ _ _)
  rw [distAt_sq hz,he]
  linarith only [sq_nonneg (1-y),mul_nonneg hy ha,mul_nonneg hy hs]

lemma turn {z : ℂ} {w t v s y r δ : ℝ}
    (hz : ‖z‖ = 1) (hi : z.im ≤ 0) (hy : y ∈ Icc (0:ℝ) 1)
    (hv : 0 ≤ v) (hs : 0 ≤ s) (hw : w ≤ v) (ht : s ≤ t)
    (he : w^2+t^2 = r^2) (hf : v^2+s^2 = r^2)
    (hδ : 0 ≤ δ) (hg : t-s ≤ r*δ) :
    distAt y z w t ≤ distAt y z v s + (1-y)*δ := by
  have hd := mul_nonneg (sub_nonneg.mpr hy.2) hδ
  apply le_of_sq_le_sq _ (add_nonneg (distAt_nonneg _ _ _ _) hd)
  have heq : distAt y z w t ^2 - distAt y z v s ^2 =
      y*((t-s)*(z.re-y)+(v-w)*z.im) := by
    rw [distAt_sq hz,distAt_sq hz,he,hf]
    ring
  have h₀ := mul_nonpos_of_nonneg_of_nonpos hy.1
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw) hi)
  have h₁ := mul_nonneg (distAt_nonneg y z v s) hd
  rcases le_total (z.re-y) 0 with hc|hc
  · have hh := mul_nonpos_of_nonneg_of_nonpos hy.1
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) hc)
    linarith only [heq,h₀,h₁,hh,sq_nonneg ((1-y)*δ)]
  have hu : z.re-y ≤ 1-y := by linarith only [(le_abs_self z.re).trans (Power.unit_re hz)]
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul hg hu hc
    (by linarith only [hg,ht] : 0 ≤ r*δ)) hy.1
  have hl := distAt_floor hz hi hy.1 hv hs hf hc
  linarith only [heq,h₀,hh,mul_le_mul_of_nonneg_right hl hd,sq_nonneg ((1-y)*δ)]

end Zolotarev.Book
