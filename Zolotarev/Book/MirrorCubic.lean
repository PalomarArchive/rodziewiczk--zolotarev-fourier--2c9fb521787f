module
public import Zolotarev.Book.LocalSine
@[expose] public section

/-! The two reflected frequencies add to π. On the short interval
π/2 ≤ v ≤ 2 a cubic comparison only needs the signs at its ends. -/
noncomputable section
namespace Zolotarev.Book
open Set Real

def mirrorGap (d y : ℝ) :=
  bend (d+y)+(d-y)^3/45-1+11*y^2/12

lemma mirror_start {d : ℝ} (hd : d ∈ Icc (157/100:ℝ) (11/7)) :
    0 ≤ mirrorGap d 0 := by
  have hh := mul_le_mul (pow_le_pow_left₀ (by norm_num) hd.1 2)
    (show 1-17*(11/7)/45 ≤ 1-17*d/45 by linarith [hd.2])
    (by norm_num) (sq_nonneg d)
  unfold mirrorGap bend
  linarith only [hh]

lemma mirror_stop {d : ℝ} (hd : d ∈ Icc (157/100:ℝ) (11/7)) :
    0 ≤ mirrorGap d (2-d) := by
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2*(157/100)-2)
    (show 2*(157/100)-2 ≤ d-(2-d) by linarith [hd.1]) 3
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2-11/7)
    (show 2-11/7 ≤ 2-d by linarith [hd.2]) 2
  rw [mirrorGap,add_sub_cancel,bend]
  linarith only [h₁,h₂]

lemma mirrorGap_nonneg {d y : ℝ} (hd : d ∈ Icc (157/100:ℝ) (11/7)) (hy : y ∈ Icc 0 (2-d)) :
    0 ≤ mirrorGap d y := by
  let r := 2-d
  have hr : 0 < r := by unfold r;linarith [hd.2]
  have h₁ : 0 ≤ d*(2-19*d/15) :=
    mul_nonneg (by linarith [hd.1]) (by linarith [hd.2])
  have he : r^2*mirrorGap d y-y^2*mirrorGap d r =
      (r-y)*((r+y)*mirrorGap d 0+r*y*(d*(2-19*d/15))+19/45*r^2*y^2) := by
    unfold mirrorGap bend
    ring
  have hp := hy.1
  have h₀ := mirror_start hd
  have hs : 0 ≤ r-y := sub_nonneg.mpr hy.2
  apply nonneg_of_mul_nonneg_right _ (pow_pos hr 2)
  have hh : 0 ≤ r^2*mirrorGap d y-y^2*mirrorGap d r := by
    rw [he];positivity
  exact (mul_nonneg (sq_nonneg _) (mirror_stop hd)).trans (sub_nonneg.mp hh)

lemma reflected_bend {w v : ℝ} (hv : v ∈ Icc (π/2) 2) (hs : w+v = π) :
    bend w ≤ bend v := by
  have hw : w ≤ v := by linarith [hv.1]
  have hp : 2*(π-2) ≤ v*w := by
    have hh := mul_nonneg (sub_nonneg.mpr hv.2) (by linarith [hv.2] : 0 ≤ 2-w)
    linarith only [hh,hs]
  have he : 0 ≤ π-2/5*(π^2-v*w) := by
    linarith only [hp,pi_gt_d2,pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2]
  rw [← hs] at he
  unfold bend
  linarith only [mul_nonneg (sub_nonneg.mpr hw) he]

lemma cosine_drop {y : ℝ} (hy : y ∈ Icc (0:ℝ) (1/2)) :
    cos y^2 ≤ 1-11*y^2/12 := by
  have hh := pow_le_pow_left₀ hy.1 hy.2 2
  have hp : 0 ≤ y-y^3/6 := by
    linarith only [mul_le_mul_of_nonneg_right hh hy.1,hy.1]
  have hs := pow_le_pow_left₀ hp (sin_ge_sub_cube hy.1) 2
  linarith only [hs,mul_le_mul_of_nonneg_right hh (sq_nonneg y),
    pow_nonneg hy.1 6,sin_sq_add_cos_sq y]

lemma reflected_gap {w v : ℝ} (hv : v ∈ Icc (π/2) 2) (hs : w+v = π) :
    sin w^2-bend v ≤ w^3/45 := by
  let y := v-π/2
  have hy : y ∈ Icc 0 (2-π/2) := ⟨sub_nonneg.mpr hv.1,by unfold y;linarith [hv.2]⟩
  have hh : π/2 ∈ Icc (157/100:ℝ) (11/7) := by
    constructor <;> linarith only [pi_gt_d2,pi_lt_d4]
  have h := mirrorGap_nonneg hh hy
  have h₁ : π/2+y = v := by unfold y;ring
  have h₂ : π/2-y = w := by unfold y;linarith
  rw [mirrorGap,h₁,h₂] at h
  have he : sin w = cos y := by rw [← h₂,sin_sub,sin_pi_div_two,cos_pi_div_two];ring
  rw [he]
  linarith only [h,cosine_drop (show y ∈ Icc (0:ℝ) (1/2) from
    ⟨hy.1,by linarith [hy.2,pi_gt_three]⟩)]

theorem reflected_loss {w v τ z L : ℝ} (hw : w ∈ Ioo 0 (π/2)) (hs : w+v = π)
    (ht : τ ∈ Ioc (0:ℝ) 1) (hz : z ≤ τ^2) (hl : bend v ≤ L)
    (hh : sin v^2 ≤ L ∨ (τ ≤ 2/3 ∧ v ≤ 2)) :
    bend w ≤ L ∧ w^2*shape (τ*w)-L ≤ (1-τ)*w^3*(2/3*discount z) := by
  have hu : 0 ≤ (1-τ)*w^3 := mul_nonneg (sub_nonneg.mpr ht.2) (pow_nonneg hw.1.le _)
  have he := (sine_dilated ht hw).2
  have hh₁ := hz.trans (pow_le_one₀ ht.1.le ht.2)
  unfold discount
  rcases hh with h|⟨h,hv⟩
  · rw [show v = π-w by linarith,sin_pi_sub] at h
    exact ⟨(bend_sine hw.1.le).trans h,by linarith only [he,h,mul_le_mul_of_nonneg_left hh₁ hu]⟩
  have hp : v ∈ Icc (π/2) 2 := ⟨by linarith [hw.2],hv⟩
  refine ⟨(reflected_bend hp hs).trans hl,?_⟩
  have hh₂ : z ≤ 4/9 := by linarith only [hz,pow_le_pow_left₀ ht.1.le h 2]
  linarith only [he,hl,reflected_gap hp hs,mul_le_mul_of_nonneg_left hh₂ hu,
    mul_le_mul_of_nonneg_right h (pow_nonneg hw.1.le 3),pow_nonneg hw.1.le 3]

end Zolotarev.Book
