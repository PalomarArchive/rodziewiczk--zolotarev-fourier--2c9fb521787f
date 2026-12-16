module
public import Zolotarev.Book.LatticeSlope
public import Zolotarev.Book.LatticePower
@[expose] public section

/-! A fourth-order loss in the real part and a cubic phase. -/
noncomputable section
namespace Zolotarev.Book.Lattice
open Set Real Direct

variable {b w : ℝ}

lemma re_gap (hb : b ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc 0 (π/2)) :
    normal b w-(coin b w).re ≤ (1-b^2)*w^4/8 := by
  let f (x : ℝ) := (1-b^2)*x^4/8-normal b x+(coin b x).re
  have he : f 0 ≤ f w := by
    apply onSegment hw.1
    intro x hx
    refine ⟨_,((((hasDerivAt_pow 4 x).const_mul (1-b^2)).div_const 8).sub
      (dnormal b x)).add (dcoin_re b x),?_⟩
    norm_num
    have hh := hx.1
    have ha : 0 ≤ 1-b^2 := by linarith only [bias_ineq hb]
    have hg : 1-x^2/2 ≤ normal b x := by
      unfold normal
      linarith only [add_one_le_exp (-((1-b^2)*x^2)/2),
        mul_nonneg (sq_nonneg b) (sq_nonneg x)]
    have hs := (mul_le_of_le_one_right (sin_nat (show x ∈ Icc 0 (π/2) from
      ⟨hx.1,hx.2.trans hw.2⟩)) (cos_le_one (b*x))).trans (sin_le hh)
    linarith only [mul_le_mul_of_nonneg_left hs ha,
      mul_le_mul_of_nonneg_left hg (mul_nonneg ha hh)]
  rw [show f 0 = 0 by simp [f,normal,coin]] at he
  unfold f at he
  linarith

lemma im_gap (hb : b ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc 0 (π/2)) :
    -(coin b w).im ≤ (1-b^2)*b*w^3/3 := by
  let f (x : ℝ) := (1-b^2)*b*x^3/3+(coin b x).im
  have he : f 0 ≤ f w := by
    apply onSegment hw.1
    intro x hx
    refine ⟨_,(((hasDerivAt_pow 3 x).const_mul ((1-b^2)*b)).div_const 3).add
      (dcoin_im b x),?_⟩
    norm_num
    have hy : x ∈ Icc 0 (π/2) := ⟨hx.1,hx.2.trans hw.2⟩
    have h := arg_mem (show b ∈ Icc (0:ℝ) 1 from ⟨hb.1,by linarith [hb.2]⟩) hy
    have hs := mul_le_mul (sin_le hy.1) (sin_le h.1) (sin_nat h) hy.1
    have ha : 0 ≤ 1-b^2 := by linarith only [bias_ineq hb]
    linarith only [mul_le_mul_of_nonneg_left hs ha]
  rw [show f 0 = 0 by simp [f,coin]] at he
  unfold f at he
  linarith

def Z (b w : ℝ) := coin b w/(normal b w:ℂ)

lemma bounds (hb : b ∈ Icc (0:ℝ) (1/6)) (hw : w ∈ Ioc 0 (π/2)) :
    ‖Z b w‖ ≤ 1 ∧ 0 ≤ (Z b w).re ∧
    1-(Z b w).re ≤ (1-b^2)*w^4/2 ∧
    (1-b^2)*b*w^3/3 ≤ -(Z b w).im ∧ -(Z b w).im ≤ (1-b^2)*w^3/4 := by
  let a : Band := ⟨b,w,⟨hb.1,by linarith [hb.2]⟩,hw⟩
  have hg := normal_pos b w
  have hp := hw.1
  have ha : 0 < 1-b^2 := a.p.α0
  have hm := normal_floor b (Ioc_subset_Icc_self hw)
  have he : (normal b w:ℂ)*Z b w = coin b w :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hg.ne')
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  rw [Complex.re_ofReal_mul] at hr
  rw [Complex.im_ofReal_mul] at hi
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Z,Complex.norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hg]
    exact a.q_mem.2
  · exact nonneg_of_mul_nonneg_right (hr.symm ▸ (show 0 ≤ (coin b w).re from a.re0)) hg
  · apply le_of_mul_le_mul_left _ hg
    linarith only [hr,show normal b w-(coin b w).re ≤ (1-b^2)*w^4/8 from re_gap a.hb a.wc,
      mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (1-b^2)*w^4)]
  · apply le_of_mul_le_mul_left _ hg
    rw [mul_neg,hi,mul_comm (normal b w)]
    exact im_floor a.hb a.wc
  · apply le_of_mul_le_mul_left _ hg
    have hh : -(coin b w).im ≤ (1-b^2)*b*w^3/3 := im_gap a.hb a.wc
    linarith only [hi,hh,mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (1-b^2)*w^3),
      mul_le_mul_of_nonneg_right hb.2 (by positivity : 0 ≤ (1-b^2)*w^3),
      show 0 ≤ (1-b^2)*w^3 by positivity]

end Zolotarev.Book.Lattice
