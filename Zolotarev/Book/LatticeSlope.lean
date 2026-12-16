module
public import Zolotarev.Book.Move
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

/-! The matching first terms of the two coordinates follow from
M' = −α sin(w) exp(i b w). -/
noncomputable section
namespace Zolotarev.Book.Lattice
open Set Real Direct

variable {b w : ℝ}

lemma dcoin_re (b w : ℝ) :
    HasDerivAt (fun y => (coin b y).re) (-(1-b^2)*sin w*cos (b*w)) w := by
  have d := (hasDerivAt_id' w).const_mul b
  simp only [coin]
  convert ((hasDerivAt_cos w).mul d.cos).add
    (((hasDerivAt_sin w).const_mul b).mul d.sin) using 1
  ring

lemma dnormal (b w : ℝ) :
    HasDerivAt (normal b) (-(1-b^2)*w*normal b w) w := by
  convert ((((hasDerivAt_pow 2 w).const_mul (1-b^2)).neg.div_const 2).exp) using 1
  · rfl
  norm_num [normal]
  ring

lemma square_le (hw : w ∈ Icc 0 (π/2)) : w^2 ≤ 5/2 :=
  (pow_le_pow_left₀ hw.1 (hw.2.trans (by linarith only [pi_lt_d4] : π/2 ≤ 11/7)) 2).trans
    (by norm_num)

lemma normal_floor (b : ℝ) (hw : w ∈ Icc 0 (π/2)) : 1/4 ≤ normal b w := by
  have he : exp ((1-b^2)*w^2/2) ≤ 4 := by
    have hu := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 4
    apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) (by norm_num)
    rw [← exp_nat_mul]
    rw [← exp_nat_mul] at hu
    push_cast at hu ⊢
    refine le_trans (exp_le_exp.mpr ?_) (hu.trans (by norm_num))
    linarith only [square_le hw,mul_nonneg (sq_nonneg b) (sq_nonneg w)]
  rw [normal,neg_div,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) he

lemma bias_ineq (hb : b ∈ Icc (0:ℝ) (1/3)) : b^2 ≤ 1/3 :=
  (pow_le_pow_left₀ hb.1 hb.2 2).trans (by norm_num)

lemma sine_product (hb : b ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc 0 (π/2)) :
    b*w^2*(1-(1-b^2)*w^2/3)*normal b w ≤ sin w*sin (b*w) := by
  have hh := hb.1
  have hi := hw.1
  have ha := bias_ineq hb
  have h₀ : 0 ≤ 1-b^2 := by linarith only [ha]
  have h₁ : 0 ≤ 1-(1-b^2)*w^2/3 := by
    linarith only [square_le hw,mul_nonneg (sq_nonneg b) (sq_nonneg w)]
  have he : normal b w ≤ 1 := exp_le_one_iff.mpr (by rw [neg_div];exact neg_nonpos.mpr (by positivity))
  refine (mul_le_of_le_one_right (by positivity) he).trans ?_
  have h₂ : 0 ≤ w-w^3/6 := by linarith only [hi,mul_le_mul_of_nonneg_left (square_le hw) hi]
  have h₃ := mul_le_mul_of_nonneg_right (Frequency.sin_lower w hi)
    (sin_nat (arg_mem (show b ∈ Icc (0:ℝ) 1 from ⟨hb.1,by linarith [hb.2]⟩) hw))
  have h₄ := mul_le_mul_of_nonneg_left (Frequency.sin_lower (b*w) (by positivity)) h₂
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ b*w^4),
    show 0 ≤ b^3*w^6 by positivity]

lemma im_floor (hb : b ∈ Icc (0:ℝ) (1/3)) (hw : w ∈ Icc 0 (π/2)) :
    (1-b^2)*b*w^3/3*normal b w ≤ -(coin b w).im := by
  let f (x : ℝ) := -(coin b x).im - ((1-b^2)*b*x^3/3)*normal b x
  have he : f 0 ≤ f w := by
    apply onSegment hw.1
    intro x hx
    refine ⟨_,(dcoin_im b x).neg.sub
      ((((hasDerivAt_pow 3 x).const_mul ((1-b^2)*b)).div_const 3).mul (dnormal b x)),?_⟩
    norm_num
    have ha : 0 ≤ 1-b^2 := by linarith only [bias_ineq hb]
    linarith only [mul_le_mul_of_nonneg_left (sine_product hb ⟨hx.1,hx.2.trans hw.2⟩) ha]
  rw [show f 0 = 0 by simp [f,coin]] at he
  exact sub_nonneg.mp he

end Zolotarev.Book.Lattice
