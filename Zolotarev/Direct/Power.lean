module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

/-! Pairing the errors in modulus and phase. A step by two avoids arguments,
trigonometric functions and a split at nθ = π. -/
namespace Zolotarev.Direct.Power
variable {z w : ℂ} {a h : ℝ}

lemma unit_re (hz : ‖z‖ = 1) : |z.re| ≤ 1 :=
  (Complex.abs_re_le_norm z).trans hz.le

lemma unit_mul (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    |(z*w).im| ≤ |z.im|+|w.im| := by
  rw [Complex.mul_im]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,add_comm]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (unit_re hw))
    (mul_le_of_le_one_left (abs_nonneg _) (unit_re hz))

lemma pow_unit (hz : ‖z‖ = 1) (n : ℕ) : ‖z^n‖ = 1 := by rw [Complex.norm_pow,hz,one_pow]

lemma im_pow (hz : ‖z‖ = 1) (n : ℕ) : |(z^n).im| ≤ n*|z.im| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (unit_mul (pow_unit hz n) hz).trans (add_le_add_left ih _)

lemma circle (hz : ‖z‖ = 1) : z.re^2+z.im^2 = 1 := by
  have he := Complex.sq_norm_sub_sq_re z
  rw [hz] at he
  linarith

lemma re_two (hz : ‖z‖ = 1) : (z^2).re = 1-2*z.im^2 := by
  rw [sq,Complex.mul_re]
  linarith only [circle hz]

lemma im_two (hc : 0 ≤ z.re) : |(z^2).im| = 2*|z.im| * z.re := by
  have hh : (z^2).im = 2*z.im*z.re := by rw [sq,Complex.mul_im]; ring
  rw [hh,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_pos (by norm_num : (0:ℝ) < 2)]

lemma three (hz : ‖z‖ = 1) (hc : 0 ≤ z.re) (ha : 0 ≤ a) (hh : 0 ≤ h) (hw : a ≤ 2*h) :
    a*|(z^3).im|+h*(1-(z^3).re) ≤
      a*3*|z.im| * z.re+h*3^2*z.im^2/2 := by
  have hu := (le_abs_self z.re).trans (unit_re hz)
  have he : (z^3).im = z.im*(4*z.re^2-1) := by
    simp only [pow_succ, pow_zero,one_mul,Complex.mul_im,Complex.mul_re]
    linarith only [congrArg (fun x : ℝ => z.im*x) (circle hz)]
  have he' : (z^3).re = 4*z.re^3-3*z.re := by
    simp only [pow_succ, pow_zero,one_mul,Complex.mul_im,Complex.mul_re]
    linarith only [congrArg (fun x : ℝ => z.re*x) (circle hz)]
  have hi : |4*z.re^2-1| ≤ 3*z.re+(1-z.re)^2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hm : a*|z.im| ≤ 2*h := (mul_le_of_le_one_right ha
    ((Complex.abs_im_le_norm z).trans hz.le)).trans hw
  have hr : h*(1-(z^3).re)+2*h*(1-z.re)^2 ≤ h*3^2*z.im^2/2 := by
    rw [he']
    linarith only [congrArg (fun x : ℝ => h*x) (circle hz),
      show 0 ≤ h*(1-z.re)^2*(3+8*z.re) by positivity]
  rw [he,abs_mul]
  linarith only [hr,mul_le_mul_of_nonneg_left hi (mul_nonneg ha (abs_nonneg z.im)),
    mul_le_mul_of_nonneg_right hm (sq_nonneg (1-z.re))]

lemma re_step (hz : ‖z‖ = 1) (hc : 0 ≤ z.re) (n : ℕ) :
    1-(z^(n+2)).re ≤ 1-(z^n).re + (2*n+2)*z.im^2 := by
  have hu := unit_re (pow_unit hz n)
  have hh : |(z^2).im| ≤ 2*|z.im| := by
    rw [im_two hc]
    exact mul_le_of_le_one_right (by positivity) ((le_abs_self _).trans (unit_re hz))
  have hi := (le_abs_self ((z^n).im*(z^2).im)).trans
    ((abs_mul _ _).le.trans (mul_le_mul (im_pow hz n) hh (abs_nonneg _) (by positivity)))
  rw [pow_add,Complex.mul_re,re_two hz]
  have he : (n:ℝ)*|z.im| * (2*|z.im|) = 2*n*z.im^2 := by
    rw [← sq_abs z.im]
    ring
  rw [he] at hi
  linarith only [hi,mul_le_mul_of_nonneg_right ((le_abs_self _).trans hu) (sq_nonneg z.im)]

theorem pair (hz : ‖z‖ = 1) (hc : 0 ≤ z.re) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hw : a ≤ 2*h) (n : ℕ) (hn : 2 ≤ n) :
    a*|(z^n).im|+h*(1-(z^n).re) ≤
      a*n*|z.im| * z.re+h*(n:ℝ)^2*z.im^2/2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h₂ : n = 2
    · subst n
      rw [im_two hc,re_two hz]
      push_cast
      exact le_of_eq (by ring)
    by_cases h₃ : n = 3
    · subst n
      simpa using three hz hc ha hh hw
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = m+2 := ⟨n-2,by omega⟩
    have hu := ih m (by omega) (by omega)
    have hi := unit_mul (pow_unit hz m) (pow_unit hz 2)
    rw [← pow_add,im_two hc] at hi
    push_cast
    linarith only [hu,mul_le_mul_of_nonneg_left hi ha,mul_le_mul_of_nonneg_left (re_step hz hc m) hh]

end Zolotarev.Direct.Power
