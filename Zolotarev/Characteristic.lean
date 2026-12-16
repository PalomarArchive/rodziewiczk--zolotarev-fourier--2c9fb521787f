module
public import Zolotarev.Ideal
public import Zolotarev.Binary
public import Mathlib.Probability.Independence.CharacteristicFunction
@[expose] public section

/-!
Sharp characteristic function comparison. Take real projections of
complex exponentials and then use the conjugate of the discrepancy.
-/

noncomputable section
namespace Zolotarev.Match

open MeasureTheory
open scoped ComplexConjugate

def wave (t x : ℝ) : ℂ := Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
def test (t : ℝ) (c : ℂ) (x : ℝ) := (wave t x * c).re
def shift (t : ℝ) (c : ℂ) := (t : ℂ) * Complex.I * c

lemma wave_norm (t x : ℝ) : ‖wave t x‖ = 1 := by
  simpa [wave] using Complex.norm_exp_ofReal_mul_I (t*x)

lemma test_bound (t : ℝ) (c : ℂ) (x : ℝ) : |test t c x| ≤ ‖c‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul, wave_norm, one_mul]

lemma shift_norm (t : ℝ) (c : ℂ) : ‖shift t c‖ = |t| * ‖c‖ := by
  simp [shift, Real.norm_eq_abs]

lemma test_deriv (t : ℝ) (c : ℂ) (x : ℝ) :
    HasDerivAt (test t c) (test t (shift t c) x) x := by
  have hd := (((((hasDerivAt_id' (x : ℂ)).const_mul (t : ℂ)).mul_const
    Complex.I).cexp).mul_const c).real_of_complex
  unfold test
  simpa [wave,shift,mul_assoc] using! hd

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma wave_int (t : ℝ) : Integrable (wave t) μ := by
  have hm : Continuous (wave t) := by unfold wave; fun_prop
  exact (integrable_const 1).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (wave_norm t x).le)

lemma test_int (t : ℝ) (c : ℂ) : Integrable (test t c) μ :=
  ((wave_int t).mul_const c).re

lemma test_integral (t : ℝ) (c : ℂ) :
    (∫ x, test t c x ∂μ) = (charFun μ t * c).re := by
  have he : (∫ x, wave t x ∂μ) = charFun μ t := (charFun_apply_real t).symm
  have hi := integral_re (((wave_int t (μ := μ)).mul_const c))
  rw [integral_mul_const, he] at hi
  exact hi

theorem Standard.projected (h : Standard μ) (t : ℝ) (c : ℂ) :
    ((charFun μ t - charFun (binary μ) t) * c).re ≤
      |t|^3 * ‖c‖ / 6 * excess μ := by
  let _ : IsProbabilityMeasure (binary μ) := h.binary_prob
  have hb (x : ℝ) : |test t (shift t (shift t (shift t c))) x| ≤ |t| ^ 3 * ‖c‖ := by
    apply (test_bound _ _ x).trans
    simp only [shift_norm]
    exact le_of_eq (by ring)
  rw [sub_mul, Complex.sub_re, ← test_integral, ← test_integral,
    h.binary_integral, smul_eq_mul, smul_eq_mul]
  exact h.ideal (test_deriv t c) (test_deriv t _) (test_deriv t _) hb (test_int t c)

/-- The absolute characteristic function error is at most
the excess third absolute moment times the cubic frequency factor. -/
theorem Standard.charFun_bound (h : Standard μ) (t : ℝ) :
    ‖charFun μ t - charFun (binary μ) t‖ ≤ excess μ * |t|^3 / 6 := by
  let z := charFun μ t - charFun (binary μ) t
  change ‖z‖ ≤ _
  by_cases hz : z = 0
  · rw [hz,norm_zero]
    exact div_nonneg (mul_nonneg h.excess_nonneg (by positivity)) (by norm_num)
  have he : (z * conj z).re ≤ |t|^3 * ‖conj z‖ / 6 * excess μ := h.projected t (conj z)
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.norm_conj] at he
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  linear_combination he

theorem Standard.charFun_thirdMoment (h : Standard μ) (t : ℝ) :
    ‖charFun μ t - charFun (binary μ) t‖ ≤ (ρ μ - ρ (binary μ)) * |t|^3 / 6 := by
  rw [h.binary_ρ]
  exact h.charFun_bound t

end Zolotarev.Match
