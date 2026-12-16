module
public import Zolotarev.Tail
@[expose] public section

/-!
The half-line majorant in its two half-axis tail formulas. This file
checks the pointwise slack, measurability and integrability. Identification
with a Fourier integral is a separate step.
-/

noncomputable section
namespace Zolotarev.Phase

open MeasureTheory
open scoped Real

def sineWeight (x : ℝ) : ℝ := (Real.sin (π*x) / π)^2

def gap (x : ℝ) : ℝ :=
  if 0 < x then sineWeight x * (1/x - tail x)
  else if x < 0 then sineWeight (-x) * (1/(-x)^2 - 1/(-x) + tail (-x))
  else 0

def closed (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

def majorant (x : ℝ) : ℝ := closed x + gap x

def energy (x : ℝ) : ℝ := x^2 + max x 0 / 2

def rot (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)

@[fun_prop] lemma measurable_gap : Measurable gap := by
  unfold gap sineWeight
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ measurable_const)
  all_goals fun_prop

@[fun_prop] lemma measurable_closed : Measurable closed :=
  Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

@[fun_prop] lemma measurable_majorant : Measurable majorant := measurable_closed.add measurable_gap

@[fun_prop] lemma continuous_rot : Continuous rot := by unfold rot; fun_prop

lemma rot_norm (x : ℝ) : ‖rot x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma rot_difference_sq (x : ℝ) :
    ‖1 - rot x‖ ^ 2 = 4 * Real.sin (π*x)^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,
    Complex.normSq_eq_norm_sq,rot_norm,one_mul,Complex.conj_re]
  unfold rot
  rw [Complex.exp_ofReal_mul_I_re,mul_assoc,Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq (π*x)]

lemma rot_difference (x : ℝ) : ‖1 - rot x‖ = 2 * |Real.sin (π*x)| := by
  have he : ‖1 - rot x‖ ^ 2 = (2 * |Real.sin (π*x)|)^2 := by
    rw [rot_difference_sq,mul_pow,sq_abs]
    ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp he

lemma weight_nonneg (x : ℝ) : 0 ≤ sineWeight x := sq_nonneg _

lemma weight_sq (x : ℝ) : sineWeight x ≤ x^2 := by
  unfold sineWeight
  rw [div_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm,← mul_pow]
  exact sq_le_sq.mpr Real.abs_sin_le_abs

lemma weight_one (x : ℝ) : sineWeight x ≤ 1 := by
  unfold sineWeight
  rw [div_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  have hp := Real.abs_sin_le_abs (x := π/2)
  rw [Real.sin_pi_div_two,abs_one,abs_of_pos (by positivity : 0 < π/2)] at hp
  nlinarith [Real.sin_sq_le_one (π*x)]

lemma weight_pos_axis {x : ℝ} (hx : 0 < x) : sineWeight x ≤ x := by
  rcases le_total x 1 with h|h
  · exact (weight_sq x).trans (by nlinarith)
  · exact (weight_one x).trans h

lemma gap_bounds (x : ℝ) : 0 ≤ gap x ∧ gap x ≤ 1 := by
  rcases lt_trichotomy 0 x with hx|hx|hx
  · rw [gap,ite_eq_left hx]
    have ht : tail x ≤ 1/x := (tail_upper hx).trans
      (one_div_le_one_div_of_le hx (by linarith))
    have ht' : 0 ≤ tail x := tsum_nonneg (fun _ => by unfold term; positivity)
    refine ⟨mul_nonneg (weight_nonneg _) (sub_nonneg.mpr ht),?_⟩
    calc
      _ ≤ sineWeight x * (1/x) := mul_le_mul_of_nonneg_left (sub_le_self _ ht') (weight_nonneg _)
      _ ≤ _ := by
        rw [← mul_div_assoc,mul_one]
        exact (div_le_iff₀ hx).mpr (by simpa using weight_pos_axis hx)
  · simp [← hx,gap]
  · have hx' := hx.ne
    rw [gap,ite_eq_right (not_lt.mpr hx.le),ite_eq_left hx]
    have hy := neg_pos.mpr hx
    have hu : tail (-x) ≤ 1/(-x) := (tail_upper hy).trans
      (one_div_le_one_div_of_le hy (by linarith))
    have hl := tail_lower hy
    have hp : 0 ≤ 1/(2*(-x)^2) := by positivity
    have he : 1/(-x)^2 = 2*(1/(2*(-x)^2)) := by field_simp
    refine ⟨mul_nonneg (weight_nonneg _) (by linarith),?_⟩
    calc
      _ ≤ sineWeight (-x) * (1/(-x)^2) :=
        mul_le_mul_of_nonneg_left (by linarith) (weight_nonneg _)
      _ ≤ _ := by
        rw [← mul_div_assoc,mul_one]
        exact (div_le_iff₀ (by positivity)).mpr (by simpa using weight_sq (-x))

lemma energy_nonneg (x : ℝ) : 0 ≤ energy x :=
  add_nonneg (sq_nonneg _) (div_nonneg (le_max_right _ _) (by norm_num))

lemma slack (x : ℝ) : ‖1 - rot x‖ ^ 2 ≤ 8*π^2 * gap x * energy x := by
  rw [rot_difference_sq]
  have hw (y : ℝ) : 4 * Real.sin (π*y)^2 = 4*π^2*sineWeight y := by
    unfold sineWeight
    field_simp
  rcases lt_trichotomy 0 x with hx|hx|hx
  · rw [hw,gap,ite_eq_left hx,energy,max_eq_left hx.le]
    have hm : 1/2 ≤ (1/x-tail x)*(x^2 + x/2) := by
      calc
        _ = (1/x-1/(x+1/2))*(x^2+x/2) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left (tail_upper hx) _) (by positivity)
    have ht := mul_le_mul_of_nonneg_left hm (show 0 ≤ 8*π^2*sineWeight x from
      mul_nonneg (by positivity) (weight_nonneg _))
    linarith
  · simp [← hx,gap]
  · have hx' := hx.ne
    rw [gap,ite_eq_right (not_lt.mpr hx.le),ite_eq_left hx,energy,max_eq_right hx.le]
    have hy := neg_pos.mpr hx
    have hm : 1/2 ≤ (1/(-x)^2 - 1/(-x) + tail (-x))*x^2 := by
      calc
        _ = (1/(-x)^2 - 1/(-x) + (1/(-x)-1/(2*(-x)^2)))*x^2 := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_right (tail_lower hy) _) (sq_nonneg x)
    have ht := mul_le_mul_of_nonneg_left hm (show 0 ≤ 8*π^2*sineWeight (-x) from
      mul_nonneg (by positivity) (weight_nonneg _))
    have he := hw (-x)
    rw [mul_neg,Real.sin_neg,neg_sq] at he
    linarith

end Zolotarev.Phase
