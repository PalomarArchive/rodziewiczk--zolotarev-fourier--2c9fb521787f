module
public import Zolotarev.Book.Band
@[expose] public section

/-! The sign of the polynomial residual controls the sign of W−V.
Damping by exp(−w²) gives a strict derivative wherever W < V. This
avoids any prior sign assumption on W, even at the last frequency. -/
noncomputable section
namespace Zolotarev.Book
open Real Set Direct

lemma deriv_quartic (z t : ℝ) :
    HasDerivAt (quartic ratio z) (quarticD ratio z t) t := by
  let c := coefficients ratio z
  have d := hasDerivAt_id' t
  have h := (d.mul (((d.mul (((d.mul (((d.mul_const c.2.2.2).const_add
    c.2.2.1))).const_add c.2.1))).const_add c.1))).const_add 1
  convert h using 1
  · rfl
  change c.1+t*(2*c.2.1+t*(3*c.2.2.1+t*(4*c.2.2.2))) = _
  simp only [Pi.mul_apply]
  ring

def density (α w : ℝ) := exp (α*w^2)*sinc w^2

lemma density_cont (α w : ℝ) : ContinuousAt (density α) w :=
  (continuous_exp.continuousAt.comp (continuousAt_const.mul (continuousAt_id.pow 2))).mul
    (continuous_sinc.continuousAt.pow 2)

lemma density_deriv (α : ℝ) {w : ℝ} (hw : w ∈ Ioc 0 (π/2)) :
    HasDerivAt (density α) (2*(α*w^2-freq w)*density α w/w) w := by
  have he := hw.1
  convert (((hasDerivAt_pow 2 w).const_mul α).exp).mul ((dsinc hw).pow 2) using 1
  · rfl
  norm_num [density]
  field_simp
  ring

lemma deriv_lower (z t : ℝ) :
    HasDerivAt (lowerW ratio z) (lowerWD ratio z t) t := by
  let c := coefficients5 ratio z
  have d := hasDerivAt_id' t
  have h := (d.mul ((d.mul ((d.mul ((d.mul ((d.mul_const c.2.2.2.2).const_add
    c.2.2.2.1)).const_add c.2.2.1)).const_add c.2.1)).const_add c.1)).const_add 1
  convert h using 1
  · rfl
  change c.1+t*(2*c.2.1+t*(3*c.2.2.1+t*(4*c.2.2.2.1+t*(5*c.2.2.2.2)))) = _
  simp only [Pi.mul_apply]
  ring

namespace Band
variable (a : Band)

lemma rate_comparison {r W d s : ℝ} (hr : 2 ≤ r)
    (hx : 0 ≤ s*(a.p.t*r-a.x))
    (h : 0 ≤ s*((r-a.p.L)*d-2*(a.p.α*r-1)*W))
    (hn : s*(W-a.V) < 0) :
    0 < s*(d*speed a.w - 2*(a.u-a.p.t)*a.V-2*a.x*(W-a.V)) := by
  have hr' : 0 < r-a.p.L := by unfold Point.L;linarith only [hr,a.p.t0]
  have hs : a.p.α*r-1 < r-a.p.L := by
    unfold Point.L
    linarith only [mul_le_of_le_one_left (by linarith : 0 ≤ r) a.p.α1,a.p.t0]
  have hg : 0 < (r-a.p.L)*a.x-(a.p.α*r-1)*speed a.w :=
    sub_pos.mpr ((mul_lt_mul_of_pos_right hs a.speed0).trans_le
      (mul_le_mul_of_nonneg_left a.speed_hi hr'.le))
  have hd : 0 ≤ s*((a.p.α*r-1)*speed a.w-(a.u-a.p.t)*(r-a.p.L))*a.V := by
    apply mul_nonneg _ a.V0.le
    rw [a.speed_eq,u]
    have hh : 0 ≤ 1-a.p.α*a.p.L := by
      have hl := mul_le_of_le_one_left a.p.L0 a.p.α1
      unfold Point.L at *
      linarith only [hl,a.p.t0]
    linarith only [mul_nonneg hh hx]
  apply pos_of_mul_pos_right _ hr'.le
  linarith only [mul_pos hg (neg_pos.mpr hn),mul_nonneg a.speed0.le h,hd]

end Band

/-! A signed integrating factor argument treats the two sides together. -/
theorem compare_density {b s : ℝ} (hb : b ∈ Icc (0:ℝ) (1/3)) {W D : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt W (D t) t) (hz : W 0 = 1)
    (hr : ∀ a : Band, a.b = b → ∃ r : ℝ, 2 ≤ r ∧ 0 ≤ s*(a.p.t*r-a.x) ∧
      0 ≤ s*((r-a.p.L)*D a.p.t-2*(a.p.α*r-1)*W a.p.t))
    {w : ℝ} (hw : w ∈ Icc 0 (π/2)) :
    0 ≤ s*(W (freq w)-density (1-b^2) w) := by
  apply nonneg_of_mul_nonneg_right _ (exp_pos (-(w^2)))
  apply barrier (g := fun w => exp (-(w^2))*(s*(W (freq w)-density (1-b^2) w))) _
    (by simp [hz,density]) _ hw
  · intro w hw
    exact (continuous_exp.continuousAt.comp (continuousAt_id.pow 2).neg).mul
      (continuousAt_const.mul (((hd _).continuousAt.comp (freq_cont hw)).sub (density_cont _ _)))
  · intro w hw hn
    let a : Band := ⟨b,w,hb,hw⟩
    obtain ⟨r,h1,h2,h3⟩ := hr a rfl
    have hw0 := hw.1
    have he := a.rate_comparison h1 h2 h3 (neg_of_mul_neg_right hn (exp_pos _).le)
    change 0 < s*(D (freq w)*speed w -
        2*((1-b^2)*w^2-freq w)*density (1-b^2) w -
        2*w^2*(W (freq w)-density (1-b^2) w)) at he
    refine ⟨_,((hasDerivAt_pow 2 w).neg.exp).mul
      ((((hd _).comp w (dfreq hw)).sub (density_deriv (1-b^2) hw)).const_mul s),?_⟩
    norm_num
    field_simp
    linarith only [mul_pos (exp_pos (-(w^2))) he,he]

theorem Band.V_le (a : Band) : a.V ≤ a.p.W := by
  apply sub_nonneg.mp
  rw [← one_mul (a.p.W-a.V)]
  apply compare_density (s:=1) a.hb (deriv_quartic (a.b^2)) (by simp [quartic]) _ a.wc
  intro d he
  refine ⟨d.p.rp,by linarith only [d.p.rle,d.p.rlo],?_,?_⟩
  · rw [one_mul];exact sub_nonneg.mpr d.xp
  · rw [one_mul,← he]; exact (quartic_bounds d.p.z_mem d.p.tc).1

theorem Band.V_ge (a : Band) : a.p.Wm ≤ a.V := by
  apply sub_nonneg.mp
  rw [show a.V-a.p.Wm = -1*(a.p.Wm-a.V) by ring]
  apply compare_density (s:=-1) a.hb (deriv_lower (a.b^2)) (by simp [lowerW]) _ a.wc
  intro d he
  refine ⟨d.p.r,by linarith only [d.p.rlo],?_,?_⟩
  · rw [neg_one_mul,neg_sub];exact sub_nonneg.mpr d.xm
  · rw [neg_one_mul,neg_sub,← he];exact (lower_bounds d.p.z_mem d.p.tc).1

lemma Band.W0 (a : Band) : 0 ≤ a.p.W := a.V0.le.trans a.V_le

theorem Band.Y_le (a : Band) : a.Y ≤ a.p.Y := by
  rw [Band.Y,a.p.Y_eq]
  exact mul_le_mul a.V_le (add_le_add_right
    (mul_le_mul_of_nonneg_left a.xp (sq_nonneg a.b)) _)
    (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) a.x0.le)) a.W0

theorem Band.Y_ge (a : Band) : a.p.Ym ≤ a.Y := by
  rw [Band.Y,a.p.Ym_eq]
  exact mul_le_mul a.V_ge (add_le_add_right
    (mul_le_mul_of_nonneg_left a.xm (sq_nonneg a.b)) _)
    (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) a.p.xm0.le)) a.V0.le

end Zolotarev.Book
