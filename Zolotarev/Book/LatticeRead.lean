module
public import Zolotarev.Book.LatticePoint
public import Zolotarev.Book.HalfLine
@[expose] public section

/-! Uniform integrability and the pointwise upper limit for the signed
lattice integrand. The imaginary component of one factor is cubic. -/

noncomputable section
namespace Zolotarev.Book.Lattice
open Set Real Direct MeasureTheory Filter Topology

variable {b w m : ℝ} {n : ℕ}

lemma imag_pow {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    |(z^n).im| ≤ n*|z.im| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Complex.mul_im,Nat.cast_succ,add_mul,one_mul]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,add_comm]
    have hr := (Complex.abs_re_le_norm z).trans hz
    have hu : |(z^n).re| ≤ 1 := (Complex.abs_re_le_norm (z^n)).trans
      (by rw [Complex.norm_pow];exact pow_le_one₀ (norm_nonneg _) hz)
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hr).trans ih)
      (mul_le_of_le_one_left (abs_nonneg _) hu)

lemma read_abs (hb : b ∈ Icc (0:ℝ) (1/6)) (hw : w ∈ Ioc 0 (π/2))
    (h : |(Z b w).im| ≤ m) (n : ℕ) :
    |latticeValue w (Z b w^n)| ≤ 1 + (n:ℝ)*m/w := by
  have hz := (bounds hb hw).1
  have ht := freq_range (Ioc_subset_Icc_self hw)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (Complex.abs_re_le_norm _).trans (by
      rw [Complex.norm_pow];exact pow_le_one₀ (norm_nonneg _) hz)
  rw [abs_mul,abs_of_nonneg (div_nonneg (sub_nonneg.mpr ht.2) hw.1.le),div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hw.1.le
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht.1)).trans
    ((imag_pow hz n).trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))

lemma signed_bounds (hb : b ∈ Icc (0:ℝ) (1/6)) (hw : w ∈ Ioc 0 (π/2))
    (he : m = n*(1-b^2)) :
    |latticeValue w (Z b w^n)| ≤ 1 + m*w^2/4 ∧
    latticeValue w (Z b w^n) ≤ 1 + b*(m*w^2)/(3*normal b w) := by
  have hg := normal_pos b w
  have h := hw.1
  obtain ⟨_,_,_,hl,hu⟩ := bounds hb hw
  have hb' : b ∈ Icc (0:ℝ) (1/3) := ⟨hb.1,by linarith [hb.2]⟩
  have heq : |(Z b w).im| = -(Z b w).im := by
    have := hb.1
    have hα : 0 < 1-b^2 := by linarith only [bias_ineq hb']
    exact abs_of_nonpos (neg_nonneg.mp ((by positivity : 0 ≤ (1-b^2)*b*w^3/3).trans hl))
  have hi : |(Z b w).im| ≤ (1-b^2)*b*w^3/(3*normal b w) := by
    rw [heq,← div_div,le_div_iff₀ hg,neg_mul,mul_comm (Z b w).im,
      ← Complex.im_ofReal_mul,Z,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hg.ne')]
    exact im_gap hb' (Ioc_subset_Icc_self hw)
  rw [← heq] at hu
  constructor
  · refine (read_abs hb hw hu n).trans_eq ?_
    rw [he];field_simp
  · refine ((le_abs_self _).trans (read_abs hb hw hi n)).trans_eq ?_
    rw [he];field_simp

def response (b : ℝ) (n : ℕ) (w : ℝ) := latticeValue w (coin b w^n)

lemma response_eq (b : ℝ) (n : ℕ) (w : ℝ) :
    response b n w = heat (n*(1-b^2)/2) w * latticeValue w (Z b w^n) := by
  have hx : (↑(heat (n*(1-b^2)/2) w):ℂ)*Z b w^n = coin b w^n := by
    have hg : heat (n*(1-b^2)/2) w = normal b w ^ n := by
      rw [heat,normal,← exp_nat_mul]
      congr 1
      ring
    rw [hg,Z,Complex.ofReal_pow,← mul_pow,mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (normal_pos _ _).ne')]
  rw [response,← hx,latticeValue,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  unfold latticeValue
  ring

end Zolotarev.Book.Lattice
