module
public import Zolotarev.Book.KernelHalf
@[expose] public section

/-! Each error has the same density with a different angular weight. -/
noncomputable section
namespace Zolotarev.Book
open Set Real Direct MeasureTheory BerryEsseen

def costDensity (T : ℝ) (W f : ℝ → ℝ) (w : ℝ) := T/3*(w^2*W w*f w)

variable {T w : ℝ} {W f : ℝ → ℝ}

lemma costDensity_int (T : ℝ) (hW : Continuous W) (hf : Continuous f) :
    IntegrableOn (costDensity T W f) (Ioo 0 (π/2)) :=
  (weight_int hW hf _).const_mul _

lemma costDensity_cost (hT : 0 < T) (hW : Continuous W) (hf : Continuous f)
    (hw : ∀ w, 0 ≤ w → 0 ≤ W w) (hg : ∀ w, 0 ≤ f w) :
    unitRate T*(∫ w in Ioo (0:ℝ) (π/2), costDensity T W f w) ≤ price T W f := by
  unfold costDensity price cubeRate
  rw [integral_const_mul]
  have hi := setIntegral_mono_set (weight_int hW hf d₀)
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun w h =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (hw w h.1.le)) (hg w)))
    (Filter.Eventually.of_forall (fun _ h => Ioo_subset_Ioo le_rfl half_pi_le h))
  linarith only [mul_le_mul_of_nonneg_left hi (mul_pos hT (unit_pos hT)).le]

lemma coinCurve_pos (n : ℕ) (z w : ℝ) : 0 ≤ coinCurve n z w := by
  unfold coinCurve
  exact (heat_pos _ _).le

lemma bend_continuous : Continuous bend := by unfold bend; fun_prop

namespace Law
variable (s : Law) {n : ℕ}

def lowBill (n : ℕ) (w : ℝ) := s.cost*(
  costDensity (s.T n) lowWeight (curve bend (s.ξ^2) (n-1)) w +
  costDensity (s.T n) lowWeight (coinCurve n (s.ξ^2)) w)
def highBill (n : ℕ) (w : ℝ) :=
  ((s.D-s.ell)*discount (s.ξ^2))*costDensity (s.T n) highWeight (curve bend (s.ξ^2) (n-2)) w
def modelBill (n : ℕ) (w : ℝ) :=
  s.ell*(charge |s.bias| n (s.τ*w)*heat (s.T n) w) +
    s.D*(R (1*w)*heat (s.T n) w - s.τ*(R (s.τ*w)*heat (s.T n) w))

def bill (n : ℕ) (w : ℝ) := s.modelBill n w+s.lowBill n w+s.highBill n w

lemma low_int (n : ℕ) : IntegrableOn (s.lowBill n) (Ioo (0:ℝ) (π/2)) :=
  ((costDensity_int _ (W:=lowWeight) continuous_const (curve_cont bend_continuous _ _)).add
    (costDensity_int _ (W:=lowWeight) continuous_const (coinCurve_cont _ _))).const_mul _

lemma high_int (n : ℕ) : IntegrableOn (s.highBill n) (Ioo (0:ℝ) (π/2)) :=
  (costDensity_int _ high_cont (curve_cont bend_continuous _ _)).const_mul _

lemma tau_band : s.τ*(π/2) ≤ π/2 := mul_le_of_le_one_left (by positivity) s.tau_range.2

lemma model_int (n : ℕ) : IntegrableOn (s.modelBill n) (Ioo (0:ℝ) (π/2)) :=
  ((charge_finite _ _ _ s.tau_range.1 s.tau_band).const_mul _).add
    (((R_finite (τ:=1) ⟨zero_lt_one,le_rfl⟩ _).sub
      ((R_finite s.tau_range _).const_mul _)).const_mul _)

lemma bill_int (n : ℕ) : IntegrableOn (s.bill n) (Ioo (0:ℝ) (π/2)) :=
  ((s.model_int n).add (s.low_int n)).add (s.high_int n)

end Law
end Zolotarev.Book
