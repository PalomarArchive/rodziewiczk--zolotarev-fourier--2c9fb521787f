module
public import Zolotarev.Book.Peak
public import Zolotarev.Book.ThroughOne
public import Zolotarev.Book.Scale
@[expose] public section

/-! Local comparison needed by the two replacement terms. -/
noncomputable section
namespace Zolotarev.Book
open Set Real Direct

variable {u v w : ℝ}

lemma shape_anti (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ π) :
    shape v ≤ shape u := by
  apply interior_ge huv shape_cont.continuousOn
  intro w hw
  have hh : w ∈ Ioo 0 π := ⟨hu.trans_lt hw.1,hw.2.trans_le hv⟩
  exact ⟨_,shape_deriv hh,neg_nonpos.mpr (fall_pos hh).le⟩

lemma shape_lipschitz (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ π) :
    shape u-shape v ≤ 13/24*(v-u) := by
  let f (x : ℝ) := shape x+13/24*x
  have hc : Continuous f := shape_cont.add (continuous_const.mul continuous_id')
  have he : f u ≤ f v := by
    apply interior_le huv hc.continuousOn
    intro w hw
    have hh : w ∈ Ioo 0 π := ⟨hu.trans_lt hw.1,hw.2.trans_le hv⟩
    exact ⟨_,(shape_deriv hh).add ((hasDerivAt_id' w).const_mul (13/24)),
      by linarith only [fall_bound hh]⟩
  unfold f at he
  linarith only [he]

lemma sine_shape (w : ℝ) : sin w^2 = w^2*shape w := by
  by_cases hw : w = 0
  · simp [hw]
  rw [shape,sinc_of_ne_zero hw,div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 hw)]

lemma bend_sine (hw : 0 ≤ w) : bend w ≤ sin w^2 := by
  rw [sine_shape,bend]
  exact mul_le_mul_of_nonneg_left (shape_line hw) (sq_nonneg _)

lemma sine_dilated {τ : ℝ} (ht : τ ∈ Ioc (0:ℝ) 1) (hw : w ∈ Ioo 0 (π/2)) :
    sin w^2 ≤ w^2*shape (τ*w) ∧
    w^2*shape (τ*w)-sin w^2 ≤ (1-τ)*w^3*(13/24) := by
  have hp := mul_nonneg ht.1.le hw.1.le
  have hv := hw.2.le.trans middle_mem.2.le
  have hh := mul_le_of_le_one_left hw.1.le ht.2
  rw [sine_shape]
  constructor
  · exact mul_le_mul_of_nonneg_left (shape_anti hp hh hv) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (shape_lipschitz hp hh hv) (sq_nonneg w)]

end Zolotarev.Book
