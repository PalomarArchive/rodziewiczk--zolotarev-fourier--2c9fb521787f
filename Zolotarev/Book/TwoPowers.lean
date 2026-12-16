module
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

/-! The symmetric telescoping bound controls both powers on the low
band and the difference of radial powers on the reflected band. -/
namespace Zolotarev.Book

lemma mixed_powers (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)*(x^n+y^n) ≤ 2*(x^(n+1)+y^(n+1)) := by
  rw [pow_succ,pow_succ]
  rcases le_total x y with h|h
  · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hx h n))]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hy h n))]

lemma split_power (x y : ℂ) (n : ℕ) :
    2*‖x^(n+1)-y^(n+1)‖ ≤
      (‖x‖+‖y‖)*‖x^n-y^n‖+‖x-y‖*(‖x‖^n+‖y‖^n) := by
  have he : (2:ℂ)*(x^(n+1)-y^(n+1)) =
      (x+y)*(x^n-y^n)+(x-y)*(x^n+y^n) := by rw [pow_succ,pow_succ];ring
  have hh := norm_add_le ((x+y)*(x^n-y^n)) ((x-y)*(x^n+y^n))
  rw [← he,Complex.norm_mul,Complex.norm_ofNat,Complex.norm_mul,Complex.norm_mul] at hh
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
  simpa only [Complex.norm_pow] using norm_add_le (x^n) (y^n)

lemma symmetric_succ (x y : ℂ) (m : ℕ) :
    2*‖x^(m+1)-y^(m+1)‖ ≤ (m+1:ℝ)*‖x-y‖*(‖x‖^m+‖y‖^m) := by
  induction m with
  | zero => norm_num;linarith
  | succ m ih =>
    have hp := mul_le_mul_of_nonneg_left ih (add_nonneg (norm_nonneg x) (norm_nonneg y))
    have hm := mul_le_mul_of_nonneg_left (mixed_powers m (norm_nonneg x) (norm_nonneg y))
      (show 0 ≤ (m+1:ℝ)*‖x-y‖ by positivity)
    rw [Nat.cast_succ]
    linarith only [hp,hm,split_power x y (m+1)]

theorem symmetric_power {n : ℕ} (hn : 0 < n) (x y : ℂ) :
    ‖x^n-y^n‖ ≤ n/2*‖x-y‖*(‖x‖^(n-1)+‖y‖^(n-1)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one,Nat.cast_succ]
  linarith only [symmetric_succ x y m]

lemma radial_power {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hy : 0 ≤ y) (hx : y ≤ x) :
    x^n-y^n ≤ n/2*(x^2-y^2)*x^(n-2) := by
  have he := symmetric_power (show 0 < n by omega) (x:ℂ) (y:ℂ)
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy hx n)),
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hy.trans hx),
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy] at he
  rw [show n-1 = n-2+1 by omega,pow_succ,pow_succ] at he
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hx (n-2))
    (show 0 ≤ n/2*(x-y)*y by have := sub_nonneg.mpr hx;positivity)
  linarith only [he,hm]

end Zolotarev.Book
