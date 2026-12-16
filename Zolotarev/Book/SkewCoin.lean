module
public import Zolotarev.Direct.BasicWave
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section

/-! A coin parametrized by its signed third moment k. Its span is
√(4+k²). In the derivative with respect to k the longitudinal terms cancel. -/
noncomputable section
namespace Zolotarev.Book
open Set Real Direct

def spanOf (k : ℝ) := √(4+k^2)
def biasOf (k : ℝ) := k/spanOf k
def skewCoin (t k : ℝ) := coin (biasOf k) (spanOf k*(t/2))
def sincDrop (x : ℝ) := sin x-x*cos x
def skewSpeed (t k : ℝ) := 4/spanOf k^3*sincDrop (spanOf k*(t/2))
def skewVector (t k : ℝ) : ℂ :=
  ⟨skewSpeed t k*sin (k*(t/2)),-skewSpeed t k*cos (k*(t/2))⟩

lemma span_pos (k : ℝ) : 0 < spanOf k := by unfold spanOf;positivity
lemma span_square (k : ℝ) : spanOf k^2 = 4+k^2 := sq_sqrt (by positivity)
lemma span_min (k : ℝ) : 2 ≤ spanOf k := by
  nlinarith only [span_pos k,span_square k,sq_nonneg k]

lemma bias_span (k : ℝ) : biasOf k*spanOf k = k :=
  div_mul_cancel₀ _ (span_pos k).ne'

lemma bias_norm (k : ℝ) : 1-biasOf k^2 = 4/spanOf k^2 := by
  have hp := span_pos k
  rw [biasOf,div_pow]
  field_simp
  linarith only [span_square k]

lemma span_deriv (k : ℝ) : HasDerivAt spanOf (biasOf k) k := by
  convert ((hasDerivAt_pow 2 k).const_add 4).sqrt (by positivity) using 1
  · rfl
  norm_num [biasOf,spanOf]
  ring

lemma bias_deriv (k : ℝ) : HasDerivAt biasOf (4/spanOf k^3) k := by
  have hp := span_pos k
  convert (hasDerivAt_id' k).fun_div (span_deriv k) hp.ne' using 1
  · rfl
  unfold biasOf
  field_simp
  linarith only [span_square k]

lemma skew_re (t k : ℝ) :
    (skewCoin t k).re = cos (spanOf k*(t/2))*cos (k*(t/2)) +
      biasOf k*sin (spanOf k*(t/2))*sin (k*(t/2)) := by
  rw [skewCoin,coin,← mul_assoc (biasOf k) (spanOf k),bias_span]

lemma skew_im (t k : ℝ) :
    (skewCoin t k).im = cos (spanOf k*(t/2))*sin (k*(t/2)) -
      biasOf k*sin (spanOf k*(t/2))*cos (k*(t/2)) := by
  rw [skewCoin,coin,← mul_assoc (biasOf k) (spanOf k),bias_span]

lemma speed_component (t k : ℝ) :
    skewSpeed t k = 4/spanOf k^3*sin (spanOf k*(t/2)) -
      (1-biasOf k^2)*(t/2)*cos (spanOf k*(t/2)) := by
  have hp := span_pos k
  rw [skewSpeed,sincDrop,bias_norm]
  field_simp

lemma skew_re_deriv (t k : ℝ) :
    HasDerivAt (fun x => (skewCoin t x).re) (skewVector t k).re k := by
  have du := (span_deriv k).mul_const (t/2)
  have dv := (hasDerivAt_id' k).mul_const (t/2)
  simp only [skew_re,skewVector,speed_component]
  convert (du.cos.mul dv.cos).add (((bias_deriv k).mul du.sin).mul dv.sin) using 1
  simp only [Pi.mul_apply]
  ring

lemma skew_im_deriv (t k : ℝ) :
    HasDerivAt (fun x => (skewCoin t x).im) (skewVector t k).im k := by
  have du := (span_deriv k).mul_const (t/2)
  have dv := (hasDerivAt_id' k).mul_const (t/2)
  simp only [skew_im,skewVector,speed_component]
  convert (du.cos.mul dv.sin).sub (((bias_deriv k).mul du.sin).mul dv.cos) using 1
  simp only [Pi.mul_apply]
  ring

theorem skew_deriv (t k : ℝ) :
    HasDerivAt (skewCoin t) (skewVector t k) k := by
  have hh := (skew_re_deriv t k).ofReal_comp.add
    ((skew_im_deriv t k).ofReal_comp.mul_const Complex.I)
  simpa only [Pi.add_def,Complex.re_add_im] using hh

end Zolotarev.Book
