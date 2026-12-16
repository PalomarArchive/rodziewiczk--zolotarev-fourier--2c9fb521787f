module
public import Zolotarev.Book.Envelope
public import Zolotarev.Book.Step
@[expose] public section

/-! The two bounds on the length of the folded kernel follow from the
same lower cubic and the threshold for the primitive. -/
noncomputable section
namespace Zolotarev.Book
open Real Direct

def arm (w : ℝ) := √(w^2+freq w^2)
def R (w : ℝ) := arm w/w

lemma arm_nonneg (w : ℝ) : 0 ≤ arm w := sqrt_nonneg _
lemma arm_sq (w : ℝ) : arm w^2 = w^2+freq w^2 :=
  sq_sqrt (by positivity)

lemma Point.radius_sq (p : Point) : p.t ≤ p.r*(p.R^2-1) := by
  have he : p.r*(p.R^2-1)-p.t =
      p.t^3*(49*p.t^3+399*p.t^2+3285*p.t+3240)/1944000 := by
    norm_num [Point.r,Point.R,radius,lowerRate,ratio]
    ring
  rw [← sub_nonneg,he]
  have := p.t0
  positivity

namespace Band
variable (a : Band)

lemma arm_eq : arm a.w = a.w*R a.w := (mul_div_cancel₀ _ a.w0.ne').symm
lemma R0 : 0 ≤ R a.w := div_nonneg (arm_nonneg _) a.w0.le

lemma R_sq : R a.w^2*a.x = a.x+a.p.t^2 := by
  rw [R,x,div_pow,div_mul_cancel₀ _ (pow_pos a.w0 2).ne',arm_sq]
  rfl

lemma R_le : R a.w ≤ a.p.R := by
  apply le_of_sq_le_sq _ a.p.R_pos.le
  apply le_of_mul_le_mul_right _ a.x0
  have hl : 0 ≤ a.p.R^2-1 := by nlinarith only [a.p.R1]
  have hu := mul_le_mul_of_nonneg_right a.xm hl
  unfold Point.xm at hu
  linarith only [hu,a.R_sq,mul_le_mul_of_nonneg_left a.p.radius_sq a.p.t0.le]

lemma R_T : R a.w/2 ≤ a.p.T :=
  (div_le_div_of_nonneg_right a.R_le (by norm_num : (0:ℝ) ≤ 2)).trans a.p.half_R

def step : Step a.p :=
  ⟨a.x,a.Y,a.W0,a.xm,a.xp,a.Y_ge,a.Y_le⟩

end Band
end Zolotarev.Book
